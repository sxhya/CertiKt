package certikotlin.auto;

import org.arend.ext.ArendPrelude;
import org.arend.ext.concrete.ConcreteFactory;
import org.arend.ext.concrete.ConcreteSourceNode;
import org.arend.ext.concrete.expr.ConcreteArgument;
import org.arend.ext.concrete.expr.ConcreteExpression;
import org.arend.ext.core.context.CoreBinding;
import org.arend.ext.core.context.CoreEvaluatingBinding;
import org.arend.ext.core.context.CoreParameter;
import org.arend.ext.core.definition.CoreDefinition;
import org.arend.ext.core.body.CoreBody;
import org.arend.ext.core.definition.CoreFunctionDefinition;
import org.arend.ext.core.expr.*;
import org.arend.ext.core.ops.CMP;
import org.arend.ext.core.level.LevelSubstitution;
import org.arend.ext.core.ops.NormalizationMode;
import org.arend.ext.core.ops.SubstitutionPair;
import org.arend.ext.error.ErrorReporter;
import org.arend.ext.error.GeneralError;
import org.arend.ext.error.TypecheckingError;
import org.arend.ext.prettyprinting.PrettyPrinterConfig;
import org.arend.ext.prettyprinting.doc.Doc;
import org.arend.ext.prettyprinting.doc.DocFactory;
import org.arend.ext.reference.ArendRef;
import org.arend.ext.typechecking.ExpressionTypechecker;
import org.arend.ext.typechecking.TypedExpression;

import java.math.BigInteger;
import java.util.*;
import java.util.function.Supplier;

/**
 * One call of a tactic. It reads the hypotheses into facts, adds what the rules give until nothing new comes, and proves
 * the goal from that. All it returns is Arend terms, which Arend checks: a mistake here can only make a goal fail.
 *
 * <p>Terms are never normalised as a whole: Arend would unfold comparisons and sums with large literals
 * (kotlin-shared README, "Evaluation"). [strip] uncovers the head of a term instead, and stops at the functions of the tables.
 */
final class Prover {
  private static final BigInteger HALF = BigInteger.TWO.pow(31);
  private static final Set<String> BINARY = Set.of("natMax", "natMin", "natSub");
  private static final int ROUNDS = 40;
  private static final boolean DEBUG = System.getenv("KT_AUTO_DEBUG") != null;

  private record Fact(Lin left, Lin right, ConcreteExpression proof) {}
  private record Test(CoreExpression expr, boolean value, ConcreteExpression proof) {}
  private record Known(CoreExpression type, ConcreteExpression proof) {}
  private record Cases(CoreExpression left, CoreExpression right, ConcreteExpression proof, CoreExpression type) {}
  /** An `Int`, [value], that is `pos nat`, by [proof]. */
  private record Pos(CoreExpression value, CoreExpression nat, ConcreteExpression proof) {}
  private static final class Failed extends RuntimeException {
    Failed() { super(null, null, false, false); }
  }

  private final ExpressionTypechecker tc;
  private final ConcreteSourceNode marker;
  private final ConcreteFactory f;
  private final ArendPrelude prelude;
  private final KtAutoMeta meta;
  private final List<? extends ConcreteExpression> hints;
  private final Map<ArendRef, String> names = new HashMap<>();

  private final List<CoreExpression> atoms = new ArrayList<>();
  private final List<Fact> facts = new ArrayList<>();
  private final Set<Map<Integer, BigInteger>> rows = new HashSet<>();
  private final List<Test> tests = new ArrayList<>();
  /** Tests that a rule may still turn into something known. */
  private final List<Test> waiting = new ArrayList<>();
  private final List<Known> known = new ArrayList<>();
  private final List<Known> quantified = new ArrayList<>();
  private final List<Cases> cases = new ArrayList<>();
  private final List<CoreExpression> indices = new ArrayList<>();
  /** Hypotheses `b = b'` between unknown booleans. */
  private final List<Known> equations = new ArrayList<>();
  private final List<CoreExpression> premises = new ArrayList<>();
  private final Map<Integer, BigInteger> productBounds = new HashMap<>();
  private final Set<String> applied = new HashSet<>();
  /** A proof of `Empty`, once the facts contradict each other. */
  private ConcreteExpression absurdity;
  private boolean searchWitnesses;
  /** The variables in the goal. */
  private Set<CoreBinding> ofGoal = Set.of();

  Prover(ExpressionTypechecker tc, ConcreteSourceNode marker, KtAutoMeta meta, List<? extends ConcreteExpression> hints) {
    this.tc = tc;
    this.marker = marker;
    this.f = tc.getFactory().withData(marker);
    this.prelude = tc.getPrelude();
    this.meta = meta;
    this.hints = hints;
    meta.refs.forEach((name, ref) -> names.put(ref, name));
    names.put(prelude.getModRef(), "%");
    names.put(prelude.getDivRef(), "/");
  }

  // Building terms

  private ConcreteExpression ref(String name) {
    return f.ref(Objects.requireNonNull(meta.refs.get(name), name));
  }

  private ConcreteExpression app(String name, ConcreteExpression... args) {
    return args.length == 0 ? ref(name) : f.app(ref(name), true, args);
  }

  /** `name {a} {b} args`. */
  private ConcreteExpression app2(String name, CoreExpression a, CoreExpression b, ConcreteExpression... args) {
    List<ConcreteArgument> list = new ArrayList<>(List.of(f.arg(core(a), false), f.arg(core(b), false)));
    for (ConcreteExpression arg : args) list.add(f.arg(arg, true));
    return f.app(ref(name), list);
  }

  /** `name {x} {y} {a} {b} p q args`, for a lemma about `x = pos a` and `y = pos b`. Arend would unfold `a` and `b` to infer them. */
  private ConcreteExpression app(String name, Pos a, Pos b, ConcreteExpression... args) {
    List<ConcreteArgument> list = new ArrayList<>();
    for (CoreExpression e : List.of(a.value, b.value, a.nat, b.nat)) list.add(f.arg(core(e), false));
    list.add(f.arg(a.proof, true));
    list.add(f.arg(b.proof, true));
    for (ConcreteExpression arg : args) list.add(f.arg(arg, true));
    return f.app(ref(name), list);
  }

  private ConcreteExpression core(CoreExpression e) {
    return f.core(e.computeTyped());
  }

  /** Typechecks [e], or gives null and leaves no trace. */
  private TypedExpression typed(ConcreteExpression e, CoreExpression type) {
    if (DEBUG) System.err.println("  ? " + e);
    return attempt(() -> tc.typecheck(e, type));
  }

  private <T> T attempt(Supplier<T> action) {
    return tc.withCurrentState(tc -> {
      boolean allowed = tc.deferredMetasAllowed();
      ErrorReporter reporter = tc.getErrorReporter();
      try {
        tc.allowDeferredMetas(false);
        return tc.withErrorReporter(error -> {
          if (DEBUG) System.err.println("  ! " + error.getDoc(PrettyPrinterConfig.DEFAULT));
          if (error.level == GeneralError.Level.ERROR) throw new Failed();
          reporter.report(error);
        }, t -> action.get());
      } catch (Failed e) {
        tc.loadSavedState();
        return null;
      } finally {
        tc.allowDeferredMetas(allowed);
      }
    });
  }

  // Looking at terms

  private String name(CoreExpression e) {
    return e instanceof CoreDefCallExpression call ? names.get(call.getDefinition().getRef()) : null;
  }

  private static List<CoreExpression> explicitArguments(CoreDefCallExpression call) {
    List<CoreExpression> result = new ArrayList<>();
    CoreParameter p = call.getDefinition().getParameters();
    for (CoreExpression arg : call.getDefCallArguments()) {
      if (!p.hasNext()) break;
      if (p.isExplicit()) result.add(arg);
      p = p.getNext();
    }
    return result;
  }

  private Boolean bool(CoreExpression e) {
    String n = name(e);
    return "Bool.true".equals(n) ? Boolean.TRUE : "Bool.false".equals(n) ? Boolean.FALSE : null;
  }

  /** The same term with something else than an abbreviation at its head. */
  private CoreExpression strip(CoreExpression e) {
    for (int steps = 0; steps < 200; steps++) {
      e = e.getUnderlyingExpression();
      CoreExpression next = step(e);
      if (next == null || next == e) return e;
      e = next;
    }
    return e;
  }

  private CoreExpression step(CoreExpression e) {
    if (e instanceof CoreReferenceExpression ref) {
      return ref.getBinding() instanceof CoreEvaluatingBinding b ? b.getExpression() : null;
    }
    if (e instanceof CoreProjExpression proj) {
      CoreExpression tuple = strip(proj.getExpression());
      return tuple instanceof CoreTupleExpression t ? t.getFields().get(proj.getField()) : null;
    }
    if (e instanceof CoreAppExpression app) {
      if (!(strip(app.getFunction()) instanceof CoreLamExpression lam)) return null;
      CoreParameter p = lam.getParameters();
      CoreExpression body = p.getNext().hasNext() ? lam.dropParameters(1) : lam.getBody();
      return substitute(body, Map.of(p.getBinding(), app.getArgument()));
    }
    if (e instanceof CoreLetExpression || e instanceof CoreFieldCallExpression || e instanceof CoreAtExpression) {
      CoreExpression n = e.normalize(NormalizationMode.WHNF);
      return n.getClass() == e.getClass() ? null : n;
    }
    if (e instanceof CoreFunCallExpression call) {
      CoreDefinition def = call.getDefinition();
      if (def == prelude.getPlus() || def == prelude.getMul() || def == prelude.getMinus()) return literalOrNull(e);
      if (e.findFreeBindings().isEmpty()) {
        CoreExpression n = e.normalize(NormalizationMode.WHNF);
        if (n instanceof CoreIntegerExpression || n instanceof CoreConCallExpression) return n;
      }
      if (names.containsKey(def.getRef()) && !"nth".equals(names.get(def.getRef()))) return null;
      if (!(def instanceof CoreFunctionDefinition fun) || fun.getKind() == CoreFunctionDefinition.Kind.LEMMA || fun.getKind() == CoreFunctionDefinition.Kind.SFUNC) return null;
      CoreBody body = fun.getBody();
      if (body instanceof CoreExpression b) {
        if (b.getUnderlyingExpression() instanceof CoreCaseExpression || !def.getRecursiveDefinitions().isEmpty()) return null;
        CoreExpression n = e.unfold(Set.of(def), null, false, false);
        return n == e || n instanceof CoreFunCallExpression c && c.getDefinition() == def ? null : n;
      }
      CoreExpression n = e.normalize(NormalizationMode.WHNF).getUnderlyingExpression();
      if (n instanceof CoreFunCallExpression c && c.getDefinition() == def) return null;
      return n instanceof CoreCaseExpression ? null : n;
    }
    return null;
  }

  private CoreExpression substitute(CoreExpression e, Map<CoreBinding, CoreExpression> values) {
    List<SubstitutionPair> pairs = new ArrayList<>();
    values.forEach((b, v) -> pairs.add(new SubstitutionPair(b, core(v))));
    return tc.substitute(e, LevelSubstitution.EMPTY, pairs);
  }

  private CoreExpression literalOrNull(CoreExpression e) {
    if (!e.findFreeBindings().isEmpty()) return null;
    CoreExpression n = e.normalize(NormalizationMode.WHNF);
    return n instanceof CoreIntegerExpression ? n : null;
  }

  /** Whether two terms are the same up to abbreviations. Never evaluates them. */
  private boolean same(CoreExpression a, CoreExpression b) {
    if (a == b) return true;
    a = strip(a);
    b = strip(b);
    if (a == b) return true;
    if (a instanceof CoreIntegerExpression m && b instanceof CoreIntegerExpression n) return m.getBigInteger().equals(n.getBigInteger());
    if (a instanceof CoreReferenceExpression m && b instanceof CoreReferenceExpression n) return m.getBinding() == n.getBinding();
    if (a instanceof CoreProjExpression m && b instanceof CoreProjExpression n) return m.getField() == n.getField() && same(m.getExpression(), n.getExpression());
    if (a instanceof CoreAppExpression m && b instanceof CoreAppExpression n) return same(m.getFunction(), n.getFunction()) && same(m.getArgument(), n.getArgument());
    if (a instanceof CoreTupleExpression m && b instanceof CoreTupleExpression n) return same(m.getFields(), n.getFields());
    if (a instanceof CoreDefCallExpression m && b instanceof CoreDefCallExpression n && !(a instanceof CoreClassCallExpression)) {
      return m.getDefinition() == n.getDefinition() && same(m.getDefCallArguments(), n.getDefCallArguments());
    }
    if (a.getClass() != b.getClass()) return false;
    return tc.compare(a, b, CMP.EQ, marker, false, false, false);
  }

  private boolean same(List<? extends CoreExpression> a, List<? extends CoreExpression> b) {
    if (a.size() != b.size()) return false;
    for (int i = 0; i < a.size(); i++) if (!same(a.get(i), b.get(i))) return false;
    return true;
  }

  private boolean sameType(CoreExpression a, CoreExpression b) {
    if (a instanceof CorePathTypeExpression p && b instanceof CorePathTypeExpression q) {
      return same(p.getLeftArgument(), q.getLeftArgument()) && same(p.getRightArgument(), q.getRightArgument());
    }
    return same(a, b);
  }

  private static CoreExpression head(CoreExpression type) {
    type = type.getUnderlyingExpression();
    return type instanceof CorePathTypeExpression || type instanceof CorePiExpression || type instanceof CoreSigmaExpression || type instanceof CoreDataCallExpression
      ? type : type.normalize(NormalizationMode.WHNF).getUnderlyingExpression();
  }

  private enum Kind { BOOL, NAT, FIN, INT, OTHER }

  private Kind kind(CorePathTypeExpression path) {
    CoreExpression type = path.getArgumentType().removeConstLam();
    type = type == null ? null : type.normalize(NormalizationMode.WHNF).getUnderlyingExpression();
    if (!(type instanceof CoreDataCallExpression data)) return Kind.OTHER;
    CoreDefinition def = data.getDefinition();
    return def == prelude.getNat() ? Kind.NAT : def == prelude.getFin() ? Kind.FIN : def == prelude.getInt() ? Kind.INT
      : "Bool".equals(names.get(def.getRef())) ? Kind.BOOL : Kind.OTHER;
  }

  // Linear arithmetic

  private Lin linear(CoreExpression e) {
    e = strip(e);
    if (e instanceof CoreIntegerExpression n) return new Lin.Num(n.getBigInteger());
    if (e instanceof CoreConCallExpression con) {
      if (con.getDefinition() == prelude.getZero()) return new Lin.Num(BigInteger.ZERO);
      if (con.getDefinition() == prelude.getSuc()) return new Lin.Succ(linear(con.getDefCallArguments().getFirst()));
    }
    if (e instanceof CoreFunCallExpression call) {
      List<? extends CoreExpression> args = call.getDefCallArguments();
      if (call.getDefinition() == prelude.getPlus()) return new Lin.Plus(linear(args.get(0)), linear(args.get(1)));
      if (call.getDefinition() == prelude.getMul()) {
        if (strip(args.get(0)) instanceof CoreIntegerExpression n) return new Lin.Times(n.getBigInteger(), linear(args.get(1)), true);
        if (strip(args.get(1)) instanceof CoreIntegerExpression n) return new Lin.Times(n.getBigInteger(), linear(args.get(0)), false);
      }
    }
    return new Lin.Var(atom(e));
  }

  private int atom(CoreExpression e) {
    for (int i = 0; i < atoms.size(); i++) if (same(atoms.get(i), e)) return i;
    int index = atoms.size();
    atoms.add(e);
    if (e.computeType().normalize(NormalizationMode.WHNF).getUnderlyingExpression() instanceof CoreDataCallExpression data && data.getDefinition() == prelude.getFin()
        && strip(data.getDefCallArguments().getFirst()) instanceof CoreIntegerExpression n) {
      facts.add(new Fact(new Lin.Succ(new Lin.Var(index)), new Lin.Num(n.getBigInteger()), app("fin-range", core(e))));
    }
    return index;
  }

  private void add(CoreExpression left, CoreExpression right, ConcreteExpression proof, boolean strict) {
    Lin l = linear(left), r = linear(right);
    if (strict) l = new Lin.Succ(l);
    Map<Integer, BigInteger> key = new TreeMap<>();
    l.addTo(key, BigInteger.ONE);
    r.addTo(key, BigInteger.ONE.negate());
    key.values().removeIf(v -> v.signum() == 0);
    // Known already, or true of all natural numbers.
    if (key.values().stream().allMatch(v -> v.signum() < 0) || !rows.add(key)) return;
    facts.add(new Fact(l, r, proof));
    if (DEBUG) System.err.println("  + " + facts.getLast());
  }

  private BigInteger[] coefficients(Lin left, Lin right) {
    Map<Integer, BigInteger> map = new HashMap<>();
    left.addTo(map, BigInteger.ONE);
    right.addTo(map, BigInteger.ONE.negate());
    BigInteger[] result = new BigInteger[atoms.size() + 1];
    for (int i = 0; i < atoms.size(); i++) result[i] = map.getOrDefault(i, BigInteger.ZERO);
    result[atoms.size()] = map.getOrDefault(-1, BigInteger.ZERO);
    return result;
  }

  /** A proof of `left <= right`, or of `Empty` if they are null. */
  private ConcreteExpression solve(Lin left, Lin right) {
    tc.checkCancelled();
    if (++meta.work[0] > KtAutoMeta.LIMIT) return null;
    List<BigInteger[]> rows = new ArrayList<>();
    if (left != null) rows.add(coefficients(new Lin.Succ(right), left));
    for (Fact fact : facts) rows.add(coefficients(fact.left, fact.right));
    BigInteger[] m = Simplex.refute(rows, atoms.size());
    if (m == null) return null;

    Map<Integer, Integer> index = new LinkedHashMap<>();
    java.util.function.Function<Integer, Integer> number = i -> index.computeIfAbsent(i, k -> index.size());
    ConcreteExpression l = left == null ? null : left.concrete(f, meta.refs::get, number);
    ConcreteExpression r = left == null ? null : right.concrete(f, meta.refs::get, number);
    ConcreteExpression list = ref("none");
    ConcreteExpression proofs = f.tuple();
    int offset = left == null ? 0 : 1;
    for (int i = facts.size() - 1; i >= 0; i--) {
      BigInteger k = m[i + offset];
      if (k.signum() == 0) continue;
      Fact fact = facts.get(i);
      list = app("fact", f.number(k), fact.left.concrete(f, meta.refs::get, number), fact.right.concrete(f, meta.refs::get, number), list);
      proofs = f.tuple(fact.proof, proofs);
    }
    ConcreteExpression row = ref("end");
    List<Integer> used = new ArrayList<>(index.keySet());
    for (int i = used.size() - 1; i >= 0; i--) row = app("cell", core(atoms.get(used.get(i))), row);
    ConcreteExpression idp = f.ref(prelude.getIdpRef());
    return left == null ? app("refute", row, list, proofs, idp) : app("prove-le", row, l, r, f.number(m[0]), list, proofs, idp);
  }

  private ConcreteExpression proveLe(CoreExpression left, CoreExpression right, boolean strict) {
    Lin l = linear(left);
    return solve(strict ? new Lin.Succ(l) : l, linear(right));
  }

  // Integers that are not negative

  private Pos pos(CoreExpression e) {
    e = strip(e);
    if (e instanceof CoreIntegerExpression) return null;
    if (e instanceof CoreConCallExpression con && con.getDefinition() == prelude.getPos()) {
      return new Pos(e, con.getDefCallArguments().getFirst(), f.app(f.ref(prelude.getIdpRef()), false, f.hole(), core(e)));
    }
    String n = name(e);
    if (n == null) return null;
    List<CoreExpression> args = explicitArguments((CoreDefCallExpression) e);
    if (n.equals("toZ")) {
      ConcreteExpression small = solve(new Lin.Succ(linear(args.getFirst())), new Lin.Num(HALF));
      return small == null ? null : pos(app("toZ-pos", core(args.getFirst()), small));
    }
    if (n.equals("maxZ") && "-Z".equals(name(strip(args.get(1))))) {
      List<CoreExpression> minus = explicitArguments((CoreDefCallExpression) strip(args.get(1)));
      Pos z = pos(args.getFirst()), a = pos(minus.get(0)), b = pos(minus.get(1));
      if (z != null && a != null && b != null && strip(z.nat) instanceof CoreIntegerExpression i && i.getBigInteger().signum() == 0) {
        return pos(f.app(ref("excessZ-pos"), List.of(f.arg(core(z.value), false), f.arg(core(a.value), false), f.arg(core(b.value), false),
          f.arg(core(a.nat), false), f.arg(core(b.nat), false), f.arg(z.proof, true), f.arg(a.proof, true), f.arg(b.proof, true))));
      }
    }
    String lemma = switch (n) { case "+Z" -> "plusZ-pos"; case "*Z" -> "mulZ-pos"; case "maxZ" -> "maxZ-pos'"; case "minZ" -> "minZ-pos'"; case "-Z" -> "subZ-pos"; default -> null; };
    if (lemma == null) return null;
    Pos a = pos(args.get(0)), b = a == null ? null : pos(args.get(1));
    if (b == null) return null;
    if (!n.equals("-Z")) return pos(app(lemma, a, b));
    ConcreteExpression le = proveLe(b.nat, a.nat, false);
    return le == null ? null : pos(app(lemma, a, b, le));
  }

  /** From a proof of `e = pos n`. */
  private Pos pos(ConcreteExpression proof) {
    TypedExpression t = typed(proof, null);
    if (t == null || !(head(t.getType()) instanceof CorePathTypeExpression path)) return null;
    return strip(path.getRightArgument()) instanceof CoreConCallExpression con && con.getDefinition() == prelude.getPos()
      ? new Pos(path.getLeftArgument(), con.getDefCallArguments().getFirst(), f.core(t)) : null;
  }

  // Hypotheses

  private void add(ConcreteExpression proof) {
    TypedExpression t = typed(proof, null);
    if (t != null) add(t);
  }

  private void add(TypedExpression t) {
    if (absurdity != null) return;
    ConcreteExpression proof = f.core(t);
    CoreExpression type = head(t.getType());
    if (type instanceof CorePathTypeExpression path) {
      if (path.isDirected()) return;
      CoreExpression left = path.getLeftArgument(), right = path.getRightArgument();
      known.add(new Known(path, proof));
      switch (kind(path)) {
        case BOOL -> {
          Boolean r = bool(strip(right)), l = r == null ? bool(strip(left)) : null;
          if (r != null) addTest(left, r, proof);
          else if (l != null) addTest(right, l, app("inv", proof));
          else equations.add(new Known(path, proof));
        }
        case NAT -> addEquation(left, right, proof);
        case FIN -> addEquation(left, right, app("fin-nat", proof));
        case INT -> {
          Pos a = pos(left), b = a == null ? null : pos(right);
          if (b != null) addEquation(a.nat, b.nat, app("pos-eq", a, b, proof));
        }
        case OTHER -> {}
      }
    } else if (type instanceof CoreSigmaExpression sigma) {
      int i = 0;
      for (CoreParameter p = sigma.getParameters(); p.hasNext(); p = p.getNext()) add(f.proj(proof, i++));
    } else if (type instanceof CorePiExpression) {
      quantified.add(new Known(type, proof));
      known.add(new Known(type, proof));
    } else if (type instanceof CoreDataCallExpression data) {
      String n = name(type);
      if ("Empty".equals(n)) absurdity = proof;
      else if ("Or".equals(n)) {
        cases.add(new Cases(data.getDefCallArguments().get(0), data.getDefCallArguments().get(1), proof, type));
        known.add(new Known(type, proof));
      } else if (data.getDefinition() != prelude.getNat() && data.getDefinition() != prelude.getFin() && data.getDefinition() != prelude.getInt()) {
        known.add(new Known(type, proof));
      }
    } else {
      known.add(new Known(type, proof));
    }
  }

  private void addEquation(CoreExpression left, CoreExpression right, ConcreteExpression proof) {
    TypedExpression le = typed(app2("eq-le", left, right, proof), null), ge = typed(app2("eq-ge", left, right, proof), null);
    if (le == null || ge == null) return;
    add(left, right, f.core(le), false);
    add(right, left, f.core(ge), false);
  }

  private void addTest(CoreExpression e, boolean value, ConcreteExpression proof) {
    CoreExpression b = strip(e);
    Boolean literal = bool(b);
    if (literal != null) {
      if (literal != value) absurdity = value ? app("clash", proof, f.ref(prelude.getIdpRef())) : app("clash", f.ref(prelude.getIdpRef()), proof);
      return;
    }
    for (Test t : tests) if (same(t.expr, b)) {
      if (t.value != value) absurdity = value ? app("clash", proof, t.proof) : app("clash", t.proof, proof);
      return;
    }
    tests.add(new Test(b, value, proof));
    String n = name(b);
    if (n == null) return;
    List<CoreExpression> args = explicitArguments((CoreDefCallExpression) b);
    switch (n) {
      case "not" -> {
        TypedExpression t = typed(f.app(ref(value ? "not-true" : "not-false"), List.of(f.arg(core(args.getFirst()), false), f.arg(proof, true))), null);
        if (t != null) addTest(args.getFirst(), !value, f.core(t));
      }
      case "and" -> add(app2(value ? "and-true" : "and-false-cases", args.get(0), args.get(1), proof));
      case "or" -> add(app2(value ? "or-true-cases" : "or-false-both'", args.get(0), args.get(1), proof));
      case "ltN", "leN" -> {
        boolean lt = n.equals("ltN");
        CoreExpression x = args.get(0), y = args.get(1);
        if (lt && value) add(x, y, app2("lt-le", x, y, proof), true);
        else if (lt) add(y, x, app2("not-lt-le", x, y, proof), false);
        else if (value) add(x, y, proof, false);
        else add(y, x, app2("not-le-le", x, y, proof), true);
      }
      case "eqN" -> {
        CoreExpression x = args.get(0), y = args.get(1);
        if (value) {
          // `eqN x y = true` as two inequalities: the difference of the other two cases is absurd.
          TypedExpression le = typed(app2("eqN-le", x, y, proof), null), ge = typed(app2("eqN-ge", x, y, proof), null);
          if (le != null && ge != null) {
            add(x, y, f.core(le), false);
            add(y, x, f.core(ge), false);
          }
        } else add(app2("eqN-cases", x, y, proof));
      }
      default -> { if (Names.TESTS.containsKey(n) || n.equals("<=Z")) waiting.add(new Test(b, value, proof)); }
    }
  }

  /** `e = e'` by a test rule whose side conditions hold. */
  private TypedExpression rewriteTest(CoreExpression e) {
    String n = name(e);
    if ("<=Z".equals(n)) {
      List<CoreExpression> args = explicitArguments((CoreDefCallExpression) e);
      Pos a = pos(args.get(0)), b = a == null ? null : pos(args.get(1));
      return b == null ? null : typed(app("leZ-test", a, b), null);
    }
    for (String rule : Names.TESTS.getOrDefault(n, List.of())) {
      TypedExpression t = apply(rule, (CoreDefCallExpression) e);
      if (t != null) return t;
    }
    return null;
  }

  // Rules

  /** [rule] at the arguments of [call], with its side conditions proved. */
  private TypedExpression apply(String rule, CoreDefCallExpression call) {
    List<ConcreteExpression> args = new ArrayList<>();
    for (CoreExpression arg : explicitArguments(call)) args.add(core(arg));
    if (rule.equals("iadd-minus")) {
      args.add(f.number(negated(call)));
      args.add(f.ref(prelude.getIdpRef()));
    }
    TypedExpression t = typed(f.app(ref(rule), true, args), null);
    while (t != null && head(t.getType()) instanceof CorePiExpression pi) {
      ConcreteExpression side = prove(pi.getParameters().getType());
      if (side == null) return null;
      t = typed(f.app(f.core(t), true, side), null);
    }
    return t;
  }

  /** `k` for a literal `-k` in `a + (-k)`, or null. */
  private BigInteger negated(CoreDefCallExpression call) {
    BigInteger b = linear(explicitArguments(call).get(1)).literal();
    return b == null || b.compareTo(HALF) < 0 ? null : BigInteger.TWO.pow(32).subtract(b);
  }

  private boolean applyRules() {
    boolean changed = false;
    for (int i = 0; i < atoms.size() && absurdity == null; i++) {
      CoreExpression e = atoms.get(i);
      String n = name(e);
      if (n == null) continue;
      for (String rule : Names.VALUES.getOrDefault(n, List.of())) {
        if (applied.contains(rule + i)) continue;
        if (n.equals("iadd") && rule.equals("iadd-minus") != (negated((CoreDefCallExpression) e) != null)) continue;
        TypedExpression t = apply(rule, (CoreDefCallExpression) e);
        if (t == null) continue;
        applied.add(rule + i);
        add(t);
        changed = true;
      }
    }
    for (Iterator<Test> it = new ArrayList<>(waiting).iterator(); it.hasNext() && absurdity == null; ) {
      Test w = it.next();
      if (w.value && "<=Z".equals(name(w.expr))) lowerBound(w);
      TypedExpression t = rewriteTest(w.expr);
      if (t == null || !(head(t.getType()) instanceof CorePathTypeExpression path)) continue;
      waiting.remove(w);
      TypedExpression p = typed(app("bool-to", f.core(t), w.proof), null);
      if (p == null) continue;
      addTest(path.getRightArgument(), w.value, f.core(p));
      changed = true;
    }
    changed |= relateTests();
    // Last, when bounds are as good as they get.
    if (!changed) for (int i = 0; i < atoms.size() && absurdity == null; i++) changed |= boundProduct(i);
    if (!changed && absurdity == null) changed = relateAtoms();
    return changed;
  }

  /** `0 <= toZ x`: then `x` is below 2^31, and `toZ x` is `x`. */
  private void lowerBound(Test w) {
    List<CoreExpression> args = explicitArguments((CoreDefCallExpression) w.expr);
    if (!"toZ".equals(name(strip(args.get(1))))) return;
    Pos a = pos(args.getFirst());
    if (a == null) return;
    TypedExpression t = typed(app("toZ-lower", a.proof, w.proof), null);
    if (t != null) add(t);
  }

  private boolean isProduct(int i) {
    return atoms.get(i) instanceof CoreFunCallExpression call && call.getDefinition() == prelude.getMul();
  }

  private CoreExpression factor(int i, int k) {
    return ((CoreFunCallExpression) atoms.get(i)).getDefCallArguments().get(k);
  }

  /** `a * b <= A * B` for the least bounds of `a` and `b` that are literals. Again when these become smaller. */
  private boolean boundProduct(int i) {
    if (!isProduct(i)) return false;
    CoreExpression x = factor(i, 0), y = factor(i, 1);
    BigInteger a = bound(linear(x)), b = a == null ? null : bound(linear(y));
    if (b == null) return false;
    BigInteger last = productBounds.get(i);
    if (last != null && last.compareTo(a.multiply(b)) <= 0) return false;
    ConcreteExpression p = solve(linear(x), new Lin.Num(a)), q = p == null ? null : solve(linear(y), new Lin.Num(b));
    TypedExpression t = q == null ? null : typed(app("mul-bound", core(x), core(y), f.number(a), f.number(b), p, q), null);
    if (t == null) return false;
    productBounds.put(i, a.multiply(b));
    add(t);
    return true;
  }

  /** Compares products factor by factor, and elements of an array by their indices. */
  private boolean relateAtoms() {
    boolean changed = false;
    List<Integer> products = new ArrayList<>(), elements = new ArrayList<>();
    for (int i = 0; i < atoms.size(); i++) {
      if (isProduct(i)) products.add(i);
      if ("nth".equals(name(atoms.get(i)))) elements.add(i);
    }
    if (products.size() <= 6) for (int i : products) for (int j : products) {
      if (i == j) continue;
      for (int swap = 0; swap < 2; swap++) {
        String key = "<=" + i + "," + j + "," + swap;
        if (applied.contains(key)) continue;
        CoreExpression a = factor(i, 0), b = factor(i, 1), c = factor(j, swap), d = factor(j, 1 - swap);
        ConcreteExpression p = proveLe(a, c, false), q = p == null ? null : proveLe(b, d, false);
        if (q == null) continue;
        applied.add(key);
        add(app("mul-bound", core(a), core(b), core(c), core(d), p, q));
        if (swap == 1) add(app("mul-swap", core(c), core(d)));
        changed = true;
      }
    }
    int size = atoms.size();
    for (int i = 0; i < size; i++) for (int j = i + 1; j < size; j++) {
      String n = name(atoms.get(i)), key = "><" + i + "," + j;
      if (n == null || !BINARY.contains(n) || !n.equals(name(atoms.get(j))) || applied.contains(key)) continue;
      List<CoreExpression> a = explicitArguments((CoreDefCallExpression) atoms.get(i)), b = explicitArguments((CoreDefCallExpression) atoms.get(j));
      if (!n.equals("natSub") && same(a.get(0), b.get(1)) && same(a.get(1), b.get(0))) {
        add(app(n + "-swap", core(a.get(0)), core(a.get(1))));
      } else {
        List<ConcreteExpression> args = new ArrayList<>(List.of(ref(n), core(a.get(0)), core(a.get(1)), core(b.get(0)), core(b.get(1))));
        for (int k = 0; k < 4 && args != null; k++) {
          CoreExpression x = a.get(k / 2), y = b.get(k / 2);
          ConcreteExpression p = k % 2 == 0 ? proveLe(x, y, false) : proveLe(y, x, false);
          if (p == null) args = null; else args.add(p);
        }
        if (args == null) continue;
        add(app("equal-arguments", args.toArray(ConcreteExpression[]::new)));
      }
      applied.add(key);
      changed = true;
    }
    if (elements.size() <= 10) for (int i : elements) for (int j : elements) {
      if (i >= j || applied.contains("[]" + i + "," + j)) continue;
      List<CoreExpression> a = explicitArguments((CoreDefCallExpression) atoms.get(i)), b = explicitArguments((CoreDefCallExpression) atoms.get(j));
      if (!same(a.get(0), b.get(0))) continue;
      ConcreteExpression p = proveLe(a.get(1), b.get(1), false), q = p == null ? null : proveLe(b.get(1), a.get(1), false);
      if (q == null) continue;
      applied.add("[]" + i + "," + j);
      add(app("nth-equal", core(a.get(0)), core(a.get(1)), core(b.get(1)), p, q));
      changed = true;
    }
    return changed;
  }

  /** From `b = b'`, what is known of one of them holds for the other. */
  private boolean relateTests() {
    boolean changed = false;
    for (Known h : new ArrayList<>(equations)) {
      CorePathTypeExpression path = (CorePathTypeExpression) h.type;
      for (Test t : new ArrayList<>(tests)) {
        boolean left = same(t.expr, path.getLeftArgument());
        if (!left && !same(t.expr, path.getRightArgument())) continue;
        equations.remove(h);
        TypedExpression p = typed(left ? app("bool-to", h.proof, t.proof) : app("bool-of", h.proof, t.proof), null);
        if (p != null) addTest(left ? path.getRightArgument() : path.getLeftArgument(), t.value, f.core(p));
        changed = true;
        break;
      }
      for (int side = 0; side < 4 && equations.contains(h); side++) {
        CoreExpression b = side < 2 ? path.getLeftArgument() : path.getRightArgument();
        ConcreteExpression p = proveTest(b, side % 2 == 0);
        TypedExpression t = p == null ? null : typed(app(side < 2 ? "bool-to" : "bool-of", h.proof, p), null);
        if (t == null) continue;
        equations.remove(h);
        addTest(side < 2 ? path.getRightArgument() : path.getLeftArgument(), side % 2 == 0, f.core(t));
        changed = true;
      }
    }
    return changed;
  }

  private BigInteger bound(Lin e) {
    BigInteger low = BigInteger.ONE.negate(), high = BigInteger.TWO.pow(32);
    if (!holds(e, high)) return null;
    while (high.subtract(low).compareTo(BigInteger.ONE) > 0) {
      BigInteger mid = low.add(high).shiftRight(1);
      if (holds(e, mid)) high = mid; else low = mid;
    }
    return high;
  }

  private boolean holds(Lin e, BigInteger bound) {
    List<BigInteger[]> rows = new ArrayList<>();
    rows.add(coefficients(new Lin.Num(bound.add(BigInteger.ONE)), e));
    for (Fact fact : facts) rows.add(coefficients(fact.left, fact.right));
    return Simplex.refute(rows, atoms.size()) != null;
  }

  // Hypotheses for all indices

  /** Notes the indices that [e] reads arrays at: quantified hypotheses are used at these. */
  private void noteIndices(CoreExpression e) {
    e.processSubexpression(s -> {
      if ("nth".equals(name(s))) noteIndex(explicitArguments((CoreDefCallExpression) s).get(1));
      return CoreExpression.FindAction.CONTINUE;
    });
  }

  private void noteIndex(CoreExpression i) {
    CoreExpression index = strip(i);
    // An index under a binder is none here.
    Set<CoreBinding> context = new HashSet<>(tc.getFreeBindingsList());
    for (CoreBinding b : index.findFreeBindings()) if (!context.contains(b)) return;
    for (CoreExpression other : indices) if (same(other, index)) return;
    indices.add(index);
  }

  private boolean instantiate() {
    for (CoreExpression a : new ArrayList<>(atoms)) noteIndices(a);
    for (Test t : tests) noteIndices(t.expr);
    boolean changed = false;
    for (int q = 0; q < quantified.size() && absurdity == null; q++) {
      Known h = quantified.get(q);
      changed |= instantiate(h.proof, h.type, "q" + q, 0);
    }
    return changed;
  }

  private boolean instantiate(ConcreteExpression proof, CoreExpression type, String key, int variables) {
    if (applied.contains(key) || absurdity != null) return false;
    if (!(type instanceof CorePiExpression pi)) {
      applied.add(key);
      TypedExpression t = typed(proof, null);
      if (t == null) return false;
      add(t);
      return true;
    }
    CoreParameter p = pi.getParameters();
    CoreExpression domain = p.getType().normalize(NormalizationMode.WHNF).getUnderlyingExpression();
    boolean number = domain instanceof CoreDataCallExpression data && (data.getDefinition() == prelude.getNat() || data.getDefinition() == prelude.getFin());
    boolean changed = false;
    if (number) {
      if (variables == 2) return false;
      for (int i = 0; i < indices.size() && i < 12; i++) {
        TypedExpression t = typed(f.app(proof, p.isExplicit(), core(indices.get(i))), null);
        if (t != null) changed |= instantiate(f.core(t), head(t.getType()), key + "," + i, variables + 1);
      }
      return changed;
    }
    if (variables == 0 && !isFact(domain)) return false;
    ConcreteExpression side = prove(p.getType());
    if (side == null) {
      notePremise(p.getType());
      return false;
    }
    TypedExpression t = typed(f.app(proof, p.isExplicit(), side), null);
    if (t == null || !instantiate(f.core(t), head(t.getType()), key + "!", variables)) return false;
    applied.add(key);
    return true;
  }

  /** A quantified hypothesis would apply if [type] held: whether it does is worth a case split. */
  private void notePremise(CoreExpression type) {
    type = head(type);
    if ("Or".equals(name(type))) {
      for (CoreExpression side : ((CoreDefCallExpression) type).getDefCallArguments()) notePremise(side);
    } else if (type instanceof CorePathTypeExpression path && kind(path) == Kind.BOOL && Boolean.TRUE.equals(bool(strip(path.getRightArgument())))) {
      CoreExpression b = path.getLeftArgument();
      if (premises.stream().noneMatch(q -> same(q, b))) premises.add(b);
    }
  }

  private static boolean isFact(CoreExpression type) {
    return type instanceof CorePathTypeExpression || type instanceof CoreSigmaExpression;
  }

  // Goals

  /** A proof of [type] from what is known, without splitting cases; or null. */
  private ConcreteExpression prove(CoreExpression type) {
    ConcreteExpression proof = proveDirectly(head(type));
    if (proof != null) return proof;
    if (absurdity == null) absurdity = solve(null, null);
    return absurdity == null ? null : app("absurd", absurdity);
  }

  private ConcreteExpression proveDirectly(CoreExpression type) {
    if (type instanceof CorePathTypeExpression path) {
      if (path.isDirected()) return null;
      CoreExpression left = path.getLeftArgument(), right = path.getRightArgument();
      Kind kind = kind(path);
      if (kind == Kind.BOOL) {
        Boolean r = bool(strip(right)), l = r == null ? bool(strip(left)) : null;
        if (r != null) return proveTest(left, r);
        if (l != null) {
          ConcreteExpression p = proveTest(right, l);
          return p == null ? null : app("inv", p);
        }
      }
      if (same(left, right)) return f.ref(prelude.getIdpRef());
      for (Known h : known) {
        if (h.type instanceof CorePathTypeExpression p && kind(p) == kind) {
          if (sameType(h.type, type)) return h.proof;
          if (same(left, p.getRightArgument()) && same(right, p.getLeftArgument())) return app("inv", h.proof);
        }
      }
      if (kind == Kind.NAT || kind == Kind.FIN) return proveEquation(left, right, kind == Kind.FIN);
      if (kind == Kind.INT) {
        Pos a = pos(left), b = a == null ? null : pos(right);
        ConcreteExpression e = b == null ? null : proveEquation(a.nat, b.nat, false);
        return e == null ? null : app("eq-pos", a, b, e);
      }
      return null;
    }
    for (Known h : known) if (h.type.getClass() == type.getClass() && sameType(h.type, type)) return h.proof;
    if (type instanceof CoreSigmaExpression sigma) {
      List<ConcreteExpression> fields = proveFields(sigma.getParameters(), Map.of(), 0);
      return fields == null ? null : f.tuple(fields);
    }
    if ("Or".equals(name(type))) {
      List<? extends CoreExpression> args = ((CoreDefCallExpression) type).getDefCallArguments();
      ConcreteExpression p = prove(args.get(0));
      if (p != null) return app("Or.inl", p);
      p = prove(args.get(1));
      return p == null ? null : app("Or.inr", p);
    }
    return null;
  }

  private ConcreteExpression proveEquation(CoreExpression left, CoreExpression right, boolean fin) {
    ConcreteExpression le = proveLe(left, right, false), ge = le == null ? null : proveLe(right, left, false);
    return ge == null ? null : fin ? app("le-fin", le, ge) : app2("leN-antisym", left, right, le, ge);
  }

  private ConcreteExpression proveTest(CoreExpression e, boolean value) {
    CoreExpression b = strip(e);
    Boolean literal = bool(b);
    if (literal != null) return literal == value ? f.ref(prelude.getIdpRef()) : null;
    for (Test t : tests) if (t.value == value && same(t.expr, b)) return t.proof;
    String n = name(b);
    if (n == null) return null;
    List<CoreExpression> args = explicitArguments((CoreDefCallExpression) b);
    CoreExpression x = args.isEmpty() ? null : args.get(0), y = args.size() < 2 ? null : args.get(1);
    switch (n) {
      case "not": {
        ConcreteExpression p = proveTest(x, !value);
        return p == null ? null : app(value ? "not-of-false" : "not-of-true", p);
      }
      case "and", "or": {
        boolean both = n.equals("and") == value;
        ConcreteExpression p = proveTest(x, value), q = p != null && !both ? null : p == null && both ? null : proveTest(y, value);
        if (both) return p == null || q == null ? null : app2(value ? "true-and" : "or-both-false", x, y, p, q);
        // One of two: which one may depend on whether the first holds.
        if (p == null && q == null && premises.stream().noneMatch(e2 -> same(e2, x))) premises.add(x);
        return p != null ? app2(value ? "or-true-l" : "and-false-l", x, y, p) : q == null ? null : app2(value ? "or-true-r" : "and-false-r", x, y, q);
      }
      case "ltN": {
        ConcreteExpression p = value ? proveLe(x, y, true) : proveLe(y, x, false);
        return p == null ? null : app2(value ? "le-lt" : "le-not-lt", x, y, p);
      }
      case "leN": {
        ConcreteExpression p = value ? proveLe(x, y, false) : proveLe(y, x, true);
        return p == null || value ? p : app2("lt-not-le", x, y, p);
      }
      case "eqN": {
        if (value) {
          ConcreteExpression p = proveLe(x, y, false), q = p == null ? null : proveLe(y, x, false);
          return q == null ? null : app2("le-eq", x, y, p, q);
        }
        ConcreteExpression p = proveLe(x, y, true);
        if (p != null) return app2("lt-neq", x, y, p);
        p = proveLe(y, x, true);
        return p == null ? null : app2("gt-neq", x, y, p);
      }
      default: {
        TypedExpression t = rewriteTest(b);
        if (t == null && n.equals("if") && premises.stream().noneMatch(q -> same(q, args.getFirst()))) premises.add(args.getFirst());
        if (t == null || !(head(t.getType()) instanceof CorePathTypeExpression path)) return null;
        ConcreteExpression p = proveTest(path.getRightArgument(), value);
        return p == null ? null : app("bool-of", f.core(t), p);
      }
    }
  }

  // The tactic

  TypedExpression run(CoreExpression goal) {
    if (DEBUG) System.err.println("work " + meta.work[0]);
    if (!hints.isEmpty()) {
      // `(\lam h_1 ... h_n => tactic) hint_1 ... hint_n`: as variables, the proofs that hints are cannot be evaluated.
      List<org.arend.ext.concrete.ConcreteParameter> params = new ArrayList<>();
      List<ConcreteExpression> args = new ArrayList<>();
      for (ConcreteExpression hint : hints) {
        TypedExpression t = tc.typecheck(hint, null);
        if (t == null) return null;
        params.add(f.param(true, List.of(f.local("h" + (args.size() + 1))), core(t.getType())));
        args.add(f.core(t));
      }
      return tc.typecheck(f.app(f.lam(params, f.typed(inner(meta.splits, meta.done), core(goal))), true, args), goal);
    }

    CoreExpression type = head(goal);
    if (type instanceof CorePiExpression pi && meta.auto) {
      List<org.arend.ext.concrete.ConcreteParameter> params = new ArrayList<>();
      for (CoreParameter p = pi.getParameters(); p.hasNext(); p = p.getNext()) {
        String name = p.getBinding().getName();
        params.add(f.param(p.isExplicit(), f.local(name == null ? "x" : name)));
      }
      return tc.typecheck(f.lam(params, inner(meta.splits, meta.done)), type);
    }

    for (CoreBinding b : tc.getFreeBindingsList()) add(f.ref(b));
    ofGoal = new HashSet<>(type.findFreeBindings());
    noteIndices(type);
    seed(type);
    ConcreteExpression proof = null;
    for (int round = 0; round < ROUNDS; round++) {
      proof = prove(type);
      if (proof != null) break;
      // Quantified hypotheses first: they have the bounds that the rules need.
      boolean changed = meta.auto && instantiate();
      changed |= applyRules();
      if (!changed) {
        searchWitnesses = meta.auto;
        int before = atoms.size();
        proof = prove(type);
        // A witness may make new terms, which the rules have not seen.
        if (proof != null || atoms.size() == before) break;
      }
    }
    if (proof != null) return tc.typecheck(proof, goal);

    if (meta.auto) {
      if (type instanceof CorePathTypeExpression path && kind(path) == Kind.BOOL && bool(strip(path.getRightArgument())) == null && bool(strip(path.getLeftArgument())) == null) {
        ConcreteExpression inner = inner(meta.splits, meta.done);
        return tc.typecheck(app2("bool-ext", path.getLeftArgument(), path.getRightArgument(),
          f.lam(List.of(f.param(true, f.local("p"))), inner), f.lam(List.of(f.param(true, f.local("p"))), inner)), type);
      }
      if (type instanceof CoreSigmaExpression sigma && !isExistential(type)) {
        List<ConcreteExpression> fields = new ArrayList<>();
        for (CoreParameter p = sigma.getParameters(); p.hasNext(); p = p.getNext()) fields.add(inner(meta.splits, meta.done));
        return tc.typecheck(f.tuple(fields), type);
      }
      if (meta.splits > 0) {
        Cases split = chooseCases();
        if (split != null) {
          List<CoreExpression> done = new ArrayList<>(meta.done);
          done.add(split.type);
          ArendRef p = f.local("p"), q = f.local("q");
          ConcreteExpression inner = inner(meta.splits - 1, done);
          ConcreteExpression cases = f.app(ref("or-split"), List.of(f.arg(f.hole(), false), f.arg(f.hole(), false), f.arg(core(type), false), f.arg(split.proof, true), f.arg(f.lam(List.of(f.param(true, p)), inner), true), f.arg(f.lam(List.of(f.param(true, q)), inner), true)));
          return tc.typecheck(cases, type);
        }
      }
    }
    fail(type);
    return null;
  }

  private ConcreteExpression inner(int splits, List<CoreExpression> done) {
    KtAutoMeta next = new KtAutoMeta(meta.refs, meta.auto, splits, done);
    next.work = meta.work;
    return f.meta(meta.auto ? "kt-auto" : "kt-linarith", next);
  }

  /** Makes the numbers in the goal known, so that rules apply to them. */
  private void seed(CoreExpression type) {
    type.processSubexpression(s -> {
      String n = name(s);
      if (n != null && Names.VALUES.containsKey(n) && !n.equals("if") && closedHere(s)) linear(s);
      return CoreExpression.FindAction.CONTINUE;
    });
  }

  private boolean closedHere(CoreExpression e) {
    Set<CoreBinding> context = new HashSet<>(tc.getFreeBindingsList());
    for (CoreBinding b : e.findFreeBindings()) if (!context.contains(b)) return false;
    return true;
  }

  /** The next case split: on alternatives between facts, premises of quantified hypotheses, rules, and then the rest. */
  private Cases chooseCases() {
    List<Supplier<List<Cases>>> stages = List.of(
      () -> cases.stream().filter(c -> isFact(head(c.left)) && isFact(head(c.right)) && !isExistential(c.left) && !isExistential(c.right)).toList(),
      () -> premises.stream().sorted(Comparator.comparing(b -> !ofGoal.containsAll(b.findFreeBindings()))).map(b -> cases(typed(app("bool-cases", core(b)), null))).filter(Objects::nonNull).toList(),
      () -> {
        List<Cases> result = new ArrayList<>();
        for (CoreExpression e : new ArrayList<>(atoms)) {
          String rule = Names.CASES.get(Objects.requireNonNullElse(name(e), ""));
          Cases c = rule == null ? null : cases(apply(rule, (CoreDefCallExpression) e));
          if (c != null) result.add(c);
        }
        return result;
      },
      () -> cases);
    for (Supplier<List<Cases>> stage : stages) {
      for (Cases c : stage.get()) {
        if (meta.done.stream().anyMatch(d -> sameType(d, c.type))) continue;
        if (prove(c.left) == null && prove(c.right) == null) return c;
      }
    }
    return null;
  }

  private Cases cases(TypedExpression t) {
    return t != null && head(t.getType()) instanceof CoreDataCallExpression data
      ? new Cases(data.getDefCallArguments().get(0), data.getDefCallArguments().get(1), f.core(t), data) : null;
  }

  /** `\Sigma (i : Nat) ...` */
  private boolean isExistential(CoreExpression type) {
    return head(type) instanceof CoreSigmaExpression sigma && sigma.getParameters().hasNext() && isNumber(sigma.getParameters().getType());
  }

  private boolean isNumber(CoreExpression type) {
    return type.normalize(NormalizationMode.WHNF).getUnderlyingExpression() instanceof CoreDataCallExpression data
      && (data.getDefinition() == prelude.getNat() || data.getDefinition() == prelude.getFin());
  }

  /** A `\Sigma` from the parameter [p] on, whose types mention the values in [values]. Tries the known indices as witnesses. */
  private List<ConcreteExpression> proveFields(CoreParameter p, Map<CoreBinding, CoreExpression> values, int witnesses) {
    if (!p.hasNext()) return new ArrayList<>();
    CoreExpression type = values.isEmpty() ? p.getType() : substitute(p.getType(), values);
    if (type == null) return null;
    if (isNumber(type)) {
      if (!searchWitnesses || witnesses == 2) return null;
      for (CoreExpression index : new ArrayList<>(indices)) {
        TypedExpression t = typed(core(index), type);
        if (t == null) continue;
        Map<CoreBinding, CoreExpression> next = new HashMap<>(values);
        next.put(p.getBinding(), t.getExpression());
        List<ConcreteExpression> rest = proveFields(p.getNext(), next, witnesses + 1);
        if (rest != null) {
          rest.addFirst(f.core(t));
          return rest;
        }
      }
      return null;
    }
    for (CoreParameter q = p.getNext(); q.hasNext(); q = q.getNext()) if (q.getType().findFreeBinding(p.getBinding())) return null;
    ConcreteExpression field = prove(type);
    List<ConcreteExpression> rest = field == null ? null : proveFields(p.getNext(), values, witnesses);
    if (rest != null) rest.addFirst(field);
    return rest;
  }

  private void fail(CoreExpression goal) {
    List<Doc> lines = new ArrayList<>();
    PrettyPrinterConfig config = PrettyPrinterConfig.DEFAULT;
    Map<Integer, String> shown = new HashMap<>();
    for (int i = 0; i < atoms.size(); i++) {
      StringBuilder b = new StringBuilder();
      atoms.get(i).prettyPrint(b, null, config);
      shown.put(i, b.toString().replaceAll("\\s+", " ").replaceAll("\\{Fin \\d+} ", ""));
    }
    Set<String> texts = new LinkedHashSet<>();
    for (Fact fact : facts) {
      // Not that an `Int32` is below 2^32, and that numbers are not negative.
      if (fact.right instanceof Lin.Num n && n.value().equals(BigInteger.TWO.pow(32)) || BigInteger.ZERO.equals(fact.left.literal())) continue;
      texts.add(show(fact.left, shown) + " <= " + show(fact.right, shown));
    }
    // Two opposite inequalities are an equation.
    for (String text : texts) {
      String[] sides = text.split(" <= ", 2);
      boolean opposite = texts.contains(sides[1] + " <= " + sides[0]);
      if (!opposite) lines.add(DocFactory.text(text));
      else if (sides[0].compareTo(sides[1]) <= 0) lines.add(DocFactory.text(sides[0] + " = " + sides[1]));
    }
    tc.getErrorReporter().report(new TypecheckingError((meta.auto ? "kt-auto" : "kt-linarith") + (meta.work[0] > KtAutoMeta.LIMIT ? " gave up on the goal: too many cases" : " cannot prove the goal"), marker) {
      @Override
      public Doc getBodyDoc(PrettyPrinterConfig ppConfig) {
        return DocFactory.vList(DocFactory.hang(DocFactory.text("Goal:"), goal.prettyPrint(ppConfig)),
          DocFactory.hang(DocFactory.text("Known:"), DocFactory.vList(lines)));
      }

      @Override
      public boolean hasExpressions() {
        return true;
      }
    });
  }

  private static String show(Lin e, Map<Integer, String> atoms) {
    return switch (e) {
      case Lin.Var v -> atoms.get(v.index());
      case Lin.Num n -> n.value().toString();
      case Lin.Succ s -> show(s.arg(), atoms) + " + 1";
      case Lin.Plus p -> show(p.left(), atoms) + " + " + show(p.right(), atoms);
      case Lin.Times t -> t.factor() + " * (" + show(t.arg(), atoms) + ")";
    };
  }
}
