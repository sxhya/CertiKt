package certikotlin.auto;

import org.arend.ext.ArendPrelude;
import org.arend.extImpl.UncheckedExpressionImpl;
import org.arend.ext.concrete.ConcreteFactory;
import org.arend.ext.concrete.ConcreteSourceNode;
import org.arend.ext.concrete.expr.ConcreteArgument;
import org.arend.ext.concrete.expr.ConcreteExpression;
import org.arend.ext.concrete.expr.ConcreteReferenceExpression;
import org.arend.ext.concrete.ConcreteClassElement;
import org.arend.ext.core.definition.CoreClassField;
import org.arend.ext.core.context.CoreBinding;
import org.arend.ext.core.context.CoreEvaluatingBinding;
import org.arend.ext.core.context.CoreParameter;
import org.arend.ext.core.definition.CoreDefinition;
import org.arend.ext.core.body.CoreBody;
import org.arend.ext.core.body.CoreElimBody;
import org.arend.ext.core.body.CoreElimClause;
import org.arend.ext.core.body.CorePattern;
import org.arend.ext.core.definition.CoreFunctionDefinition;
import org.arend.ext.core.expr.*;
import org.arend.ext.core.ops.CMP;
import org.arend.ext.core.ops.NormalizationMode;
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
  /** Functions that say nothing about what a lemma is about. */
  private static final Set<String> STRUCTURE = Set.of("and", "or", "not", "if", "ltN", "leN", "eqN", "<=Z", "+Z", "-Z", "*Z", "toZ", "ilt", "iadd", "isub", "natMax", "natMin", "natSub", "natPred", "imax", "imin", "aset", "nth", "alen", "aSize");
  /** Functions of the tables that compute on known arguments. */
  private static final Set<String> EVALUATED = Set.of("nth", "alen", "aset", "isNothing");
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
  private List<? extends ConcreteExpression> hints;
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
  /** What atoms are equal to by the rule for `iadd`: `i + 1` for `iadd i 1`, on which functions compute. */
  private final Map<Integer, Known> values = new HashMap<>();
  private final List<Lemma> lemmas = new ArrayList<>();
  private boolean asStated = true;
  /** Premises of lemmas that could not be proved. */
  private final List<CoreExpression> wanted = new ArrayList<>();
  private boolean newlyWanted;
  /** How often lemmas have been matched. */
  private int attempts;
  private final List<CoreExpression> premises = new ArrayList<>();
  private final Map<Integer, BigInteger> productBounds = new HashMap<>();
  private int binders;
  /** Bound variables that have been matched with others. */
  private final Map<CoreBinding, CoreBinding> renamed = new HashMap<>();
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

  private List<CoreBinding> context() {
    return tc.getFreeBindingsList().stream().filter(b -> !meta.hidden.contains(b)).toList();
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
    if (++meta.work[0] > KtAutoMeta.LIMIT) return null;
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

  /** Whether terms of [type] are proofs, or pairs with a proof in them: these are never looked into, since Arend would evaluate them. */
  private boolean isProof(CoreExpression type) {
    if (type == null) return true;
    type = type.getUnderlyingExpression();
    if (type instanceof CorePathTypeExpression) return true;
    if (type instanceof CorePiExpression pi) return isProof(pi.getCodomain());
    if (type instanceof CoreFunCallExpression || type instanceof CoreAppExpression) type = type.normalize(NormalizationMode.WHNF).getUnderlyingExpression();
    if (type instanceof CorePathTypeExpression) return true;
    if (type instanceof CoreSigmaExpression sigma) {
      for (CoreParameter p = sigma.getParameters(); p.hasNext(); p = p.getNext()) if (isProof(p.getType())) return true;
    }
    return false;
  }

  private CoreExpression step(CoreExpression e) {
    if (e instanceof CoreReferenceExpression ref) {
      return ref.getBinding() instanceof CoreEvaluatingBinding b && !isProof(b.getType()) ? b.getExpression() : null;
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
      if (names.containsKey(def.getRef()) && !EVALUATED.contains(names.get(def.getRef()))) return null;
      if (!(def instanceof CoreFunctionDefinition fun) || fun.getKind() == CoreFunctionDefinition.Kind.LEMMA || fun.getKind() == CoreFunctionDefinition.Kind.SFUNC) return null;
      if (isProof(fun.getResultType())) return null;
      CoreBody body = fun.getBody();
      if (body instanceof CoreExpression b) {
        if (b.getUnderlyingExpression() instanceof CoreCaseExpression || !def.getRecursiveDefinitions().isEmpty()) return null;
        CoreExpression n = e.unfold(Set.of(def), null, false, false);
        return n == e || n instanceof CoreFunCallExpression c && c.getDefinition() == def ? null : n;
      }
      // One step, by the clauses: evaluating to the end would also unfold comparisons in the result.
      if (body instanceof CoreElimBody elim) {
        CoreExpression r = evaluate(elim, call.getDefCallArguments());
        if (r != null) return r;
      }
      CoreExpression n = e.normalize(NormalizationMode.WHNF).getUnderlyingExpression();
      if (n instanceof CoreFunCallExpression c && c.getDefinition() == def) return null;
      return n instanceof CoreIntegerExpression || n instanceof CoreConCallExpression || n instanceof CoreReferenceExpression ? n : null;
    }
    return null;
  }

  /** The clause of [body] that [args] match, with their values; null if this cannot be told. */
  private CoreExpression evaluate(CoreElimBody body, List<? extends CoreExpression> args) {
    for (CoreElimClause clause : body.getClauses()) {
      Map<CoreBinding, CoreExpression> values = new HashMap<>();
      Boolean matches = clause.getPatterns().size() == args.size() ? match(clause.getPatterns(), args, values) : null;
      if (matches == null) return null;
      if (matches) return clause.getExpression() == null ? null : substitute(clause.getExpression(), values);
    }
    return null;
  }

  private Boolean match(List<? extends CorePattern> patterns, List<? extends CoreExpression> args, Map<CoreBinding, CoreExpression> values) {
    if (patterns.size() != args.size()) return null;
    boolean unknown = false;
    for (int i = 0; i < patterns.size(); i++) {
      CorePattern p = patterns.get(i);
      Boolean m;
      if (p.getBinding() != null) {
        values.put(p.getBinding(), args.get(i));
        m = true;
      } else {
        CoreExpression arg = strip(args.get(i));
        if (p.isAbsurd()) {
          m = null;
        } else if (p.getConstructor() == null) {
          m = arg instanceof CoreTupleExpression t ? match(p.getSubPatterns(), t.getFields(), values) : null;
        } else if (arg instanceof CoreConCallExpression con) {
          m = con.getDefinition() != p.getConstructor() ? Boolean.FALSE : match(p.getSubPatterns(), con.getDefCallArguments(), values);
        } else if (arg instanceof CoreIntegerExpression n && (p.getConstructor() == prelude.getZero() || p.getConstructor() == prelude.getSuc())) {
          boolean zero = n.getBigInteger().signum() == 0;
          if (zero || p.getConstructor() == prelude.getZero()) {
            m = zero == (p.getConstructor() == prelude.getZero());
          } else {
            TypedExpression pred = typed(f.number(n.getBigInteger().subtract(BigInteger.ONE)), null);
            m = pred == null ? null : match(p.getSubPatterns(), List.of(pred.getExpression()), values);
          }
        } else {
          m = null;
        }
      }
      if (Boolean.FALSE.equals(m)) return false;
      unknown |= m == null;
    }
    return unknown ? null : true;
  }

  /** Substitutes without typechecking, so also under binders. The API gives no way from an unchecked term to one to look at. */
  private static CoreExpression substitute(CoreExpression e, Map<CoreBinding, CoreExpression> values) {
    return (CoreExpression) UncheckedExpressionImpl.extract(e.substitute(values));
  }

  private CoreExpression literalOrNull(CoreExpression e) {
    if (!e.findFreeBindings().isEmpty()) return null;
    CoreExpression n = e.normalize(NormalizationMode.WHNF);
    return n instanceof CoreIntegerExpression ? n : null;
  }

  /** `f` for `\lam x => f x`. */
  private CoreExpression contract(CoreExpression e) {
    while (e instanceof CoreLamExpression lam && !lam.getParameters().getNext().hasNext() && lam.getBody().getUnderlyingExpression() instanceof CoreAppExpression app
      && app.getArgument().getUnderlyingExpression() instanceof CoreReferenceExpression x && x.getBinding() == lam.getParameters().getBinding()
      && !app.getFunction().findFreeBinding(x.getBinding())) e = strip(app.getFunction());
    return e;
  }

  /** Whether two terms are the same up to abbreviations. Never evaluates them. */
  private boolean same(CoreExpression a, CoreExpression b) {
    if (a == b) return true;
    // Under a binder nothing is uncovered: its variable is not in the context.
    a = binders > 0 ? a.getUnderlyingExpression() : contract(strip(a));
    b = binders > 0 ? b.getUnderlyingExpression() : contract(strip(b));
    if (a == b) return true;
    if (a instanceof CoreIntegerExpression m && b instanceof CoreIntegerExpression n) return m.getBigInteger().equals(n.getBigInteger());
    if (a instanceof CoreReferenceExpression m && b instanceof CoreReferenceExpression n) return m.getBinding() == n.getBinding() || renamed.get(m.getBinding()) == n.getBinding();
    if (a instanceof CoreProjExpression m && b instanceof CoreProjExpression n) return m.getField() == n.getField() && same(m.getExpression(), n.getExpression());
    if (a instanceof CoreAppExpression m && b instanceof CoreAppExpression n) return same(m.getFunction(), n.getFunction()) && same(m.getArgument(), n.getArgument());
    if (a instanceof CoreTupleExpression m && b instanceof CoreTupleExpression n) return same(m.getFields(), n.getFields());
    if (a instanceof CoreDefCallExpression m && b instanceof CoreDefCallExpression n && !(a instanceof CoreClassCallExpression)) {
      return m.getDefinition() == n.getDefinition() && same(m.getDefCallArguments(), n.getDefCallArguments());
    }
    if (a instanceof CorePathTypeExpression m && b instanceof CorePathTypeExpression n) return same(m.getLeftArgument(), n.getLeftArgument()) && same(m.getRightArgument(), n.getRightArgument());
    if (a instanceof CoreLamExpression m && b instanceof CoreLamExpression n) return sameParameters(m.getParameters(), n.getParameters(), false) && sameUnder(m.getBody(), n.getBody());
    if (a instanceof CorePiExpression m && b instanceof CorePiExpression n) return sameParameters(m.getParameters(), n.getParameters(), true) && sameUnder(m.getCodomain(), n.getCodomain());
    if (a instanceof CoreSigmaExpression m && b instanceof CoreSigmaExpression n) return sameParameters(m.getParameters(), n.getParameters(), true);
    if (a instanceof CoreCaseExpression m && b instanceof CoreCaseExpression n) return same(m.getArguments(), n.getArguments()) && a.toString().equals(b.toString());
    // Not `tc.compare` for anything that computes: it evaluates under binders, whatever it is told.
    return a.getClass() == b.getClass() && (a instanceof CoreClassCallExpression || a instanceof CoreUniverseExpression) && tc.compare(a, b, CMP.EQ, marker, false, false, false);
  }

  private boolean sameUnder(CoreExpression a, CoreExpression b) {
    binders++;
    try {
      return same(a, b);
    } finally {
      binders--;
    }
  }

  /** Whether two parameter lists are the same; what follows them can then be compared, with the second list renamed to the first. */
  private boolean sameParameters(CoreParameter a, CoreParameter b, boolean types) {
    for (; a.hasNext() && b.hasNext(); a = a.getNext(), b = b.getNext()) {
      if (types && !sameUnder(a.getType(), b.getType())) return false;
      renamed.put(a.getBinding(), b.getBinding());
    }
    return a.hasNext() == b.hasNext();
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

  /** A proof of `left <= right`, or of `suc left <= right` if [strict]. */
  private ConcreteExpression proveLe(CoreExpression left, CoreExpression right, boolean strict) {
    // Arend takes `suc` off both sides, and `0 <= n` and `0 < suc n` compute to `true`: then so must the proof's type.
    while (true) {
      CoreExpression r = strip(right), smaller = predecessor(r);
      if (smaller == null) break;
      if (strict) {
        strict = false;
        right = smaller;
        continue;
      }
      CoreExpression l = predecessor(strip(left));
      if (l == null || r instanceof CoreIntegerExpression && strip(left) instanceof CoreIntegerExpression) break;
      left = l;
      right = smaller;
    }
    if (!strict && strip(left) instanceof CoreIntegerExpression n && n.getBigInteger().signum() == 0) return f.app(ref("leN-0"), List.of(f.arg(core(right), false)));
    Lin l = linear(left);
    return solve(strict ? new Lin.Succ(l) : l, linear(right));
  }

  /** `n` for `suc n` or a small literal `n + 1`. */
  private CoreExpression predecessor(CoreExpression e) {
    if (e instanceof CoreConCallExpression con && con.getDefinition() == prelude.getSuc()) return con.getDefCallArguments().getFirst();
    if (!(e instanceof CoreIntegerExpression n) || n.getBigInteger().signum() <= 0 || n.getBigInteger().bitLength() > 10) return null;
    TypedExpression t = typed(f.number(n.getBigInteger().subtract(BigInteger.ONE)), null);
    return t == null ? null : t.getExpression();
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
        case OTHER -> {
          CoreExpression l = strip(left), r = strip(right);
          boolean lj = "Maybe.just".equals(name(l)), rj = "Maybe.just".equals(name(r)), ln = "Maybe.nothing".equals(name(l)), rn = "Maybe.nothing".equals(name(r));
          if (ln && rj) absurdity = app("nothing-just", proof);
          else if (lj && rn) absurdity = app("just-nothing", proof);
          else if (lj && rj) add(app("just-just", proof));
        }
      }
    } else if (type instanceof CoreSigmaExpression sigma) {
      known.add(new Known(type, proof));
      int i = 0;
      for (CoreParameter p = sigma.getParameters(); p.hasNext(); p = p.getNext()) add(f.proj(proof, i++));
    } else if (type instanceof CorePiExpression) {
      quantified.add(new Known(type, proof));
      if (meta.auto) addLemma(proof, new ArrayList<>(), type, false);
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
    if (n == null) {
      if (b instanceof CoreFunCallExpression) waiting.add(new Test(b, value, proof));
      return;
    }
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
      default -> { if (Names.TESTS.containsKey(n) || n.equals("<=Z") || n.equals("nth")) waiting.add(new Test(b, value, proof)); }
    }
  }

  /** `e = e'` by a test rule whose side conditions hold. */
  private TypedExpression rewriteTest(CoreExpression e) {
    String n = name(e);
    if (n == null) return rewriteArgument(e);
    if ("<=Z".equals(n)) {
      List<CoreExpression> args = explicitArguments((CoreDefCallExpression) e);
      Pos a = pos(args.get(0)), b = a == null ? null : pos(args.get(1));
      if (b != null) return typed(app("leZ-test", a, b), null);
      CoreExpression x = strip(args.get(0)), y = strip(args.get(1));
      return !"toZ".equals(name(x)) || !"toZ".equals(name(y)) ? null
        : typed(app("leZ-rank", core(explicitArguments((CoreDefCallExpression) x).getFirst()), core(explicitArguments((CoreDefCallExpression) y).getFirst())), null);
    }
    if ("nth".equals(n)) return write(e);
    for (String rule : Names.TESTS.getOrDefault(n, List.of())) {
      TypedExpression t = apply(rule, (CoreDefCallExpression) e);
      if (t != null) return t;
    }
    return rewriteArgument(e);
  }

  /** `F (iadd i 1) = F (i + 1)` for a function `F` that is not in the tables. */
  private TypedExpression rewriteArgument(CoreExpression e) {
    if (values.isEmpty() || name(e) != null || !(e instanceof CoreFunCallExpression call) || call.getDefinition() == prelude.getPlus() || call.getDefinition() == prelude.getMul()) return null;
    List<? extends CoreExpression> args = call.getDefCallArguments();
    for (int k = 0; k < args.size(); k++) {
      CoreExpression arg = strip(args.get(k));
      for (Map.Entry<Integer, Known> v : values.entrySet()) {
        if (!same(atoms.get(v.getKey()), arg)) continue;
        ArendRef z = f.local("z");
        List<ConcreteArgument> list = new ArrayList<>();
        CoreParameter p = call.getDefinition().getParameters();
        for (int i = 0; i < args.size(); i++) {
          list.add(f.arg(i == k ? f.ref(z) : core(args.get(i)), p.isExplicit()));
          p = p.getNext();
        }
        TypedExpression t = typed(app("pmap", f.lam(List.of(f.param(true, List.of(z), f.ref(prelude.getNatRef()))), f.app(f.ref(call.getDefinition().getRef()), list)), v.getValue().proof), null);
        if (t != null) return t;
      }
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

  /** What `alen` or `nth` of an array after a write is. */
  private TypedExpression write(CoreExpression e) {
    String n = name(e);
    if (!"nth".equals(n) && !"alen".equals(n)) return null;
    List<CoreExpression> args = explicitArguments((CoreDefCallExpression) e);
    CoreExpression array = strip(args.getFirst());
    if (!"aset".equals(name(array))) return null;
    List<CoreExpression> w = explicitArguments((CoreDefCallExpression) array);
    ConcreteExpression xs = core(w.get(0)), i = core(w.get(1)), v = core(w.get(2));
    if (n.equals("alen")) return typed(app("alen-write", xs, i, v), null);
    CoreExpression j = args.get(1);
    ConcreteExpression p = proveLe(j, w.get(1), true);
    if (p != null) return typed(app("nth-write-before", xs, i, v, core(j), p), null);
    p = proveLe(w.get(1), j, true);
    if (p != null) return typed(app("nth-write-after", xs, i, v, core(j), p), null);
    p = proveLe(w.get(1), j, false);
    ConcreteExpression q = p == null ? null : proveLe(j, w.get(1), false);
    if (q != null) return typed(app("nth-write-same", xs, i, v, core(j), p, q), null);
    TypedExpression test = typed(app("eqN", i, core(j)), null);
    if (test != null && premises.stream().noneMatch(b -> same(b, test.getExpression()))) premises.add(test.getExpression());
    return null;
  }

  /** `k` for a literal `-k` in `a + (-k)`, or null. */
  private BigInteger negated(CoreDefCallExpression call) {
    BigInteger b = linear(explicitArguments(call).get(1)).literal();
    return b == null || b.compareTo(HALF) < 0 ? null : BigInteger.TWO.pow(32).subtract(b);
  }

  private boolean applyRules() {
    boolean changed = false;
    for (int i = 0; i < atoms.size() && i < 150 && absurdity == null; i++) {
      CoreExpression e = atoms.get(i);
      String n = name(e);
      if (n == null) continue;
      if (!applied.contains("write" + i)) {
        TypedExpression t = write(e);
        if (t != null) {
          applied.add("write" + i);
          add(t);
          changed = true;
        }
      }
      for (String rule : Names.VALUES.getOrDefault(n, List.of())) {
        if (applied.contains(rule + i)) continue;
        if (rule.equals("div-mod")) {
          BigInteger m = linear(explicitArguments((CoreDefCallExpression) e).get(1)).literal();
          if (m != null && m.bitLength() > 20) continue;
        }
        if (n.equals("iadd") && rule.equals("iadd-minus") != (negated((CoreDefCallExpression) e) != null)) continue;
        TypedExpression t = apply(rule, (CoreDefCallExpression) e);
        if (t == null) continue;
        applied.add(rule + i);
        add(t);
        if (rule.equals("iadd-value") && head(t.getType()) instanceof CorePathTypeExpression path) values.put(i, new Known(path.getRightArgument(), f.core(t)));
        changed = true;
      }
    }
    for (int i = 0; i < atoms.size() && absurdity == null; i++) {
      TypedExpression t = applied.contains("arg" + i) ? null : rewriteArgument(atoms.get(i));
      if (t == null) continue;
      applied.add("arg" + i);
      add(t);
      changed = true;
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
      if (s instanceof CoreAppExpression app && isNumber(app.getArgument().computeType())) noteIndex(app.getArgument());
      if ("nth".equals(name(s)) || "aset".equals(name(s))) noteIndex(explicitArguments((CoreDefCallExpression) s).get(1));
      return CoreExpression.FindAction.CONTINUE;
    });
  }

  private void noteIndex(CoreExpression i) {
    CoreExpression index = strip(i);
    // An index under a binder is none here.
    Set<CoreBinding> context = new HashSet<>(context());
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

  // Lemmas

  /** `\Pi (params) -> conclusion`, proved by [proof]. Of [params], [premises] are to be proved, and the others to be found. */
  private record Lemma(ConcreteExpression proof, List<CoreParameter> params, Set<CoreBinding> variables, CoreExpression conclusion, CoreExpression stated, boolean recursive) {}

  private void addLemma(ArendRef ref) {
    if (!(tc.getCoreDefinition(ref) instanceof CoreFunctionDefinition def)) return;
    List<CoreParameter> params = new ArrayList<>();
    for (CoreParameter p = def.getParameters(); p.hasNext(); p = p.getNext()) params.add(p);
    addLemma(f.ref(ref), params, def.getResultType(), def.getActualBody() == null);
  }

  /** @param recursive whether this is the function that is being defined: then it does not prove the goal itself */
  private void addLemma(ConcreteExpression proof, List<CoreParameter> params, CoreExpression type, boolean recursive) {
    CoreExpression stated = type;
    type = head(type);
    while (type instanceof CorePiExpression pi) {
      for (CoreParameter p = pi.getParameters(); p.hasNext(); p = p.getNext()) params.add(p);
      stated = pi.getCodomain();
      type = head(stated);
    }
    Set<CoreBinding> variables = new HashSet<>();
    for (int i = 0; i < params.size(); i++) {
      CoreBinding b = params.get(i).getBinding();
      boolean used = type.findFreeBinding(b);
      for (int j = i + 1; j < params.size(); j++) used |= params.get(j).getType().findFreeBinding(b);
      if (used || !isPremise(params.get(i).getType())) variables.add(b);
    }
    // For numbers alone there is [instantiate], which knows where to use a hypothesis.
    boolean given = !(proof instanceof ConcreteReferenceExpression ref && tc.getFreeBinding(ref.getReferent()) == null && tc.getCoreDefinition(ref.getReferent()) != null);
    if (given && params.stream().filter(p -> variables.contains(p.getBinding())).allMatch(p -> isNumber(p.getType()))) return;
    lemmas.add(new Lemma(proof, params, variables, type, stated, recursive));
  }

  private boolean isPremise(CoreExpression type) {
    CoreExpression h = head(type);
    if (h instanceof CorePiExpression pi) return isPremise(pi.getCodomain());
    return isFact(h) || h instanceof CoreDataCallExpression data && data.getDefinition() != prelude.getNat() && data.getDefinition() != prelude.getFin()
      && data.getDefinition() != prelude.getInt() && !"Bool".equals(names.get(data.getDefinition().getRef()));
  }

  /** The calls of functions in [e] that a lemma about them can be recognised by. */
  private void calls(CoreExpression e, List<CoreExpression> result) {
    e = strip(e);
    if (e instanceof CorePathTypeExpression path) {
      calls(path.getLeftArgument(), result);
      calls(path.getRightArgument(), result);
    } else if (e instanceof CoreSigmaExpression sigma) {
      Set<CoreBinding> bound = new HashSet<>();
      for (CoreParameter p = sigma.getParameters(); p.hasNext(); p = p.getNext()) {
        if (p.getType().findFreeBindings(bound) == null) calls(p.getType(), result);
        bound.add(p.getBinding());
      }
    } else if (e instanceof CorePiExpression pi) {
      // Only what does not mention the parameters: a bound variable is not in the context.
      Set<CoreBinding> bound = new HashSet<>();
      for (CoreParameter p = pi.getParameters(); p.hasNext(); p = p.getNext()) {
        if (p.getType().findFreeBindings(bound) == null) calls(p.getType(), result);
        bound.add(p.getBinding());
      }
      if (pi.getCodomain().findFreeBindings(bound) == null) calls(pi.getCodomain(), result);
    } else if (e instanceof CoreAppExpression app) {
      calls(app.getFunction(), result);
      calls(app.getArgument(), result);
    } else if (e instanceof CoreDefCallExpression call && !(e instanceof CoreClassCallExpression)) {
      CoreDefinition def = call.getDefinition();
      if (e instanceof CoreFunCallExpression && !STRUCTURE.contains(Objects.requireNonNullElse(names.get(def.getRef()), "")) && def != prelude.getPlus() && def != prelude.getMul()
        && !call.getDefCallArguments().isEmpty()) result.add(e);
      for (CoreExpression arg : call.getDefCallArguments()) calls(arg, result);
    }
  }

  /** Uses the lemmas for the terms that occur: a call in the conclusion has to match one, and premises to match what is known. */
  private boolean applyLemmas(CoreExpression goal) {
    if (DEBUG) System.err.println("lemmas " + lemmas.size());
    if (lemmas.isEmpty() || absurdity != null) return false;
    List<CoreExpression> all = new ArrayList<>(), terms = new ArrayList<>();
    calls(goal, all);
    for (CoreExpression w : wanted) calls(head(w), all);
    newlyWanted = false;
    for (CoreExpression a : atoms) calls(a, all);
    for (Test t : tests) calls(t.expr, all);
    for (Known h : known) calls(h.type, all);
    Set<CoreBinding> context = new HashSet<>(context());
    for (CoreExpression e : all) {
      if (terms.size() < 80 && context.containsAll(e.findFreeBindings()) && terms.stream().noneMatch(t -> same(t, e))) terms.add(e);
    }
    boolean changed = false;
    if (DEBUG) System.err.println("terms " + terms);
    for (Lemma lemma : new ArrayList<>(lemmas)) {
      if (DEBUG) System.err.println("lemma " + lemma);
      // The function that is being defined must be used at a part of its argument: what evaluates is evaluated first.
      asStated = !lemma.recursive;
      List<CoreExpression> triggers = new ArrayList<>();
      calls(lemma.conclusion, triggers);
      triggers.removeIf(t -> t.findFreeBindings(lemma.variables) == null);
      int most = triggers.stream().mapToInt(t -> count(t, lemma)).max().orElse(0);
      triggers.removeIf(t -> count(t, lemma) < most);
      // From the goal as it is stated: unfolded, `Post x r` may not show what it is about.
      Map<CoreBinding, CoreExpression> fromGoal = new HashMap<>();
      if (!lemma.recursive && unify(lemma.stated, goal, lemma.variables, fromGoal)) changed |= complete(lemma, fromGoal);
      // From what is known, by the premises; and from what occurs, by the conclusion.
      changed |= complete(lemma, new HashMap<>());
      for (CoreExpression term : terms) {
        for (CoreExpression trigger : triggers) {
          Map<CoreBinding, CoreExpression> values = new HashMap<>();
          if (unify(trigger, term, lemma.variables, values)) changed |= complete(lemma, values);
          if (absurdity != null) return true;
        }
      }
    }
    return changed || newlyWanted;
  }

  private static int count(CoreExpression e, Lemma lemma) {
    int n = 0;
    for (CoreBinding b : e.findFreeBindings()) if (lemma.variables.contains(b)) n++;
    return n;
  }

  /** Finds the variables that are not in [values] by matching premises with what is known, and applies the lemma. */
  private boolean complete(Lemma lemma, Map<CoreBinding, CoreExpression> values) {
    if (++attempts > 2000) return false;
    CoreBinding missing = null;
    for (CoreParameter p : lemma.params) if (lemma.variables.contains(p.getBinding()) && !values.containsKey(p.getBinding())) { missing = p.getBinding(); break; }
    if (missing == null) return apply(lemma, values);
    for (CoreParameter p : lemma.params) {
      if (lemma.variables.contains(p.getBinding()) || !p.getType().findFreeBinding(missing)) continue;
      CoreExpression premise = head(p.getType());
      boolean changed = false;
      if (premise instanceof CorePathTypeExpression path && bool(strip(path.getRightArgument())) instanceof Boolean value) {
        for (Test t : new ArrayList<>(tests)) {
          if (t.value != value) continue;
          Map<CoreBinding, CoreExpression> next = new HashMap<>(values);
          if (unify(path.getLeftArgument(), t.expr, lemma.variables, next) && next.containsKey(missing)) changed |= complete(lemma, next);
        }
      }
      for (Known h : new ArrayList<>(known)) {
        if (h.type.getClass() != premise.getClass()) continue;
        Map<CoreBinding, CoreExpression> next = new HashMap<>(values);
        boolean fits = premise instanceof CorePathTypeExpression q && h.type instanceof CorePathTypeExpression k
          ? unify(q.getLeftArgument(), k.getLeftArgument(), lemma.variables, next) && unify(q.getRightArgument(), k.getRightArgument(), lemma.variables, next)
          : unify(premise, h.type, lemma.variables, next);
        if (fits && next.containsKey(missing)) changed |= complete(lemma, next);
      }
      if (changed) return true;
    }
    return false;
  }

  private boolean apply(Lemma lemma, Map<CoreBinding, CoreExpression> values) {
    StringBuilder key = new StringBuilder("lemma" + lemmas.indexOf(lemma));
    for (CoreParameter p : lemma.params) if (lemma.variables.contains(p.getBinding())) key.append(',').append(strip(values.get(p.getBinding())));
    if (applied.contains(key.toString())) return false;
    CoreExpression conclusion = substitute(lemma.conclusion, values);
    if (conclusion == null || isKnown(conclusion)) {
      applied.add(key.toString());
      return false;
    }
    if (DEBUG) System.err.println("try " + key);
    List<ConcreteArgument> args = new ArrayList<>();
    for (CoreParameter p : lemma.params) {
      if (lemma.variables.contains(p.getBinding())) {
        args.add(f.arg(core(values.get(p.getBinding())), p.isExplicit()));
        continue;
      }
      CoreExpression type = substitute(p.getType(), values);
      ConcreteExpression side = type == null ? null : prove(type);
      if (side == null && type != null && head(type) instanceof CorePiExpression && meta.splits > 0) {
        KtAutoMeta next = next(1, meta.done);
        next.lemmas = List.of();
        TypedExpression t = typed(f.meta("kt-auto", next), type);
        side = t == null ? null : f.core(t);
        // What it takes to find that out again is too much.
        if (side == null) applied.add(key.toString());
      }
      if (side == null) {
        // Another lemma may give it.
        if (type != null && wanted.size() < 12 && wanted.stream().noneMatch(w -> sameType(w, type))) {
          wanted.add(type);
          newlyWanted = true;
        }
        return false;
      }
      args.add(f.arg(side, p.isExplicit()));
    }
    TypedExpression t = typed(f.app(lemma.proof, args), null);
    applied.add(key.toString());
    if (t == null) return false;
    add(t);
    return true;
  }

  private boolean isKnown(CoreExpression type) {
    type = head(type);
    for (Known h : known) if (h.type.getClass() == type.getClass() && sameType(h.type, type)) return true;
    return type instanceof CorePathTypeExpression path && kind(path) == Kind.BOOL && bool(strip(path.getRightArgument())) instanceof Boolean v
      && tests.stream().anyMatch(t -> t.value == v && same(t.expr, path.getLeftArgument()));
  }

  /** Whether [pattern] is [e] for some values of the [variables]. Those found are added to [values]. */
  private boolean unify(CoreExpression pattern, CoreExpression e, Set<CoreBinding> variables, Map<CoreBinding, CoreExpression> values) {
    pattern = pattern.getUnderlyingExpression();
    if (pattern instanceof CoreReferenceExpression ref && variables.contains(ref.getBinding())) {
      // A value has to make sense outside of the binders that have been passed.
      if (binders > 0 && !context().containsAll(e.findFreeBindings())) return false;
      CoreExpression known = values.putIfAbsent(ref.getBinding(), e);
      return known == null || same(known, e);
    }
    if (pattern.findFreeBindings(variables) == null) return same(pattern, e);
    if (asStated && pattern instanceof CoreDefCallExpression a && e.getUnderlyingExpression() instanceof CoreDefCallExpression b && a.getDefinition() == b.getDefinition()) {
      Map<CoreBinding, CoreExpression> next = new HashMap<>(values);
      if (unify(a.getDefCallArguments(), b.getDefCallArguments(), variables, next)) {
        values.putAll(next);
        return true;
      }
    }
    CoreExpression p = binders > 0 ? pattern : contract(strip(pattern)), x = binders > 0 ? e.getUnderlyingExpression() : contract(strip(e));
    if (p instanceof CoreReferenceExpression ref && variables.contains(ref.getBinding())) return unify(p, x, variables, values);
    if (p instanceof CoreAppExpression a && x instanceof CoreAppExpression b) return unify(a.getFunction(), b.getFunction(), variables, values) && unify(a.getArgument(), b.getArgument(), variables, values);
    if (p instanceof CoreProjExpression a && x instanceof CoreProjExpression b) return a.getField() == b.getField() && unify(a.getExpression(), b.getExpression(), variables, values);
    if (p instanceof CoreLamExpression a && x instanceof CoreLamExpression b && sameParameters(a.getParameters(), b.getParameters(), false)) {
      binders++;
      try {
        return unify(a.getBody(), b.getBody(), variables, values);
      } finally {
        binders--;
      }
    }
    if (p instanceof CorePathTypeExpression a && x instanceof CorePathTypeExpression b) return unify(List.of(a.getLeftArgument(), a.getRightArgument()), List.of(b.getLeftArgument(), b.getRightArgument()), variables, values);
    return p instanceof CoreDefCallExpression a && x instanceof CoreDefCallExpression b && a.getDefinition() == b.getDefinition() && unify(a.getDefCallArguments(), b.getDefCallArguments(), variables, values);
  }

  private boolean unify(List<? extends CoreExpression> patterns, List<? extends CoreExpression> es, Set<CoreBinding> variables, Map<CoreBinding, CoreExpression> values) {
    for (int i = 0; i < patterns.size(); i++) if (!unify(patterns.get(i), es.get(i), variables, values)) return false;
    return patterns.size() == es.size();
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
    if (meta.auto && type instanceof CoreDefCallExpression goal && !"Or".equals(name(type)) && !"Empty".equals(name(type))) {
      for (Known h : new ArrayList<>(known)) {
        ConcreteExpression p = h.type instanceof CoreDefCallExpression call && call.getDefinition() == goal.getDefinition() ? adapt(call, goal, h.proof) : null;
        if (p != null) return p;
      }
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

  /** A proof of `P b` from [proof] of `P a`, where the arguments differ in numbers that are provably equal. */
  private ConcreteExpression adapt(CoreDefCallExpression from, CoreDefCallExpression to, ConcreteExpression proof) {
    List<? extends CoreExpression> a = from.getDefCallArguments(), b = to.getDefCallArguments();
    List<Integer> differ = new ArrayList<>();
    for (int i = 0; i < a.size(); i++) {
      if (same(a.get(i), b.get(i))) continue;
      if (!isNumber(a.get(i).computeType()) || !isNumber(b.get(i).computeType())) return null;
      differ.add(i);
    }
    for (int k : differ) {
      ConcreteExpression e = proveEquation(a.get(k), b.get(k), false);
      if (e == null) return null;
      ArendRef z = f.local("z");
      List<ConcreteArgument> args = new ArrayList<>();
      CoreParameter p = from.getDefinition().getParameters();
      for (int i = 0; i < a.size(); i++) {
        args.add(f.arg(i == k ? f.ref(z) : core(i < k ? b.get(i) : a.get(i)), p.isExplicit()));
        p = p.getNext();
      }
      TypedExpression t = typed(app("transport", f.lam(List.of(f.param(true, List.of(z), f.ref(prelude.getNatRef()))), f.app(f.ref(from.getDefinition().getRef()), args)), e, proof), null);
      if (t == null) return null;
      proof = f.core(t);
    }
    return proof;
  }

  private ConcreteExpression proveEquation(CoreExpression left, CoreExpression right, boolean fin) {
    ConcreteExpression le = proveLe(left, right, false), ge = le == null ? null : proveLe(right, left, false);
    return ge == null ? null : fin ? app("le-fin", le, ge) : app2("leN-antisym", left, right, le, ge);
  }

  /** Makes the numbers that [e] is applied to known, so that rules apply to them. */
  private void linearArguments(CoreExpression e) {
    if (!(e instanceof CoreFunCallExpression call)) return;
    for (CoreExpression arg : call.getDefCallArguments()) if ("iadd".equals(name(strip(arg)))) linear(arg);
  }

  private ConcreteExpression proveTest(CoreExpression e, boolean value) {
    CoreExpression b = strip(e);
    Boolean literal = bool(b);
    if (literal != null) return literal == value ? f.ref(prelude.getIdpRef()) : null;
    for (Test t : tests) if (t.value == value && same(t.expr, b)) return t.proof;
    String n = name(b);
    if (n == null) {
      linearArguments(b);
      TypedExpression t = rewriteArgument(b);
      if (t == null || !(head(t.getType()) instanceof CorePathTypeExpression path)) return null;
      ConcreteExpression p = proveTest(path.getRightArgument(), value);
      return p == null ? null : app("bool-of", f.core(t), p);
    }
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
    // Every case costs something, whether there is arithmetic in it or not.
    meta.work[0] += 10;
    if (meta.work[0] > KtAutoMeta.LIMIT) {
      fail(goal);
      return null;
    }
    List<ArendRef> named = hints.stream().map(h -> h instanceof ConcreteReferenceExpression ref ? ref.getReferent() : null)
      .filter(ref -> ref != null && tc.getFreeBinding(ref) == null && tc.getCoreDefinition(ref) instanceof CoreFunctionDefinition def && def.getParameters().hasNext()).toList();
    if (!named.isEmpty()) {
      meta.lemmas = new ArrayList<>(meta.lemmas);
      meta.lemmas.addAll(named);
      hints = hints.stream().filter(h -> !(h instanceof ConcreteReferenceExpression ref && named.contains(ref.getReferent()))).toList();
    }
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

    if (type instanceof CoreClassCallExpression record && meta.auto) {
      // A record of goals: each field is one.
      List<ConcreteClassElement> fields = new ArrayList<>();
      for (CoreClassField field : record.getDefinition().getNotImplementedFields()) {
        if (!record.isImplemented(field)) fields.add(f.implementation(field.getRef(), fresh()));
      }
      return tc.typecheck(f.newExpr(f.classExt(core(record), fields)), goal);
    }

    for (CoreBinding b : context()) add(f.ref(b));
    meta.lemmas.forEach(this::addLemma);
    if (meta.auto && absurdity == null) {
      ConcreteExpression e = substitute(goal);
      if (e == null) e = eliminateNothing();
      if (e != null) return tc.typecheck(e, goal);
    }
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
      if (!changed && meta.auto) changed = applyLemmas(goal);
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
      ConcreteExpression e = eliminate(type, true);
      if (e != null) return tc.typecheck(e, goal);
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
    if (meta.auto && meta.splits > 0) {
      ConcreteExpression e = eliminate(type, false);
      if (e != null) return tc.typecheck(e, goal);
    }
    fail(type);
    return null;
  }

  // Data

  /** Uses a hypothesis `x = t` for a variable `x`, which is then replaced by `t` everywhere. */
  private ConcreteExpression substitute(CoreExpression goal) {
    List<CoreBinding> context = context();
    for (Known h : known) {
      if (!(h.type instanceof CorePathTypeExpression path) || path.isDirected()) continue;
      Kind kind = kind(path);
      if (kind == Kind.BOOL || kind == Kind.FIN || kind == Kind.INT) continue;
      for (int side = 0; side < 2; side++) {
        CoreExpression x = side == 0 ? path.getLeftArgument() : path.getRightArgument(), t = side == 0 ? path.getRightArgument() : path.getLeftArgument();
        if (!(x.getUnderlyingExpression() instanceof CoreReferenceExpression ref)) continue;
        CoreBinding b = ref.getBinding();
        if (b instanceof CoreEvaluatingBinding || !context.contains(b) || t.findFreeBinding(b)) continue;
        if (kind == Kind.NAT && !(b.getType().normalize(NormalizationMode.WHNF).getUnderlyingExpression() instanceof CoreDataCallExpression d && d.getDefinition() == prelude.getNat())) continue;
        // What mentions `x` moves along with it, so `t` must not depend on that. A tuple among it is taken apart first.
        CoreBinding blocking = null;
        for (CoreBinding m : dependents(b, context)) if (m != b && t.findFreeBinding(m)) blocking = m;
        if (blocking != null) {
          if (head(blocking.getType()) instanceof CoreSigmaExpression) return f.meta("kt-auto", new Elimination(this, blocking, null, next(meta.splits, meta.done)));
          continue;
        }
        // The equation becomes a variable `e`, and then `\case \elim x, ..., \elim e \with { | x, ..., idp => ... }`.
        ArendRef e = f.local("e");
        ConcreteExpression body = f.meta("kt-auto", new Elimination(this, b, e, next(meta.splits, meta.done)));
        return f.app(f.lam(List.of(f.param(true, List.of(e), core(h.type))), f.typed(body, core(goal))), true, h.proof);
      }
    }
    return null;
  }

  /** [variable] and all of [context] whose types mention it, directly or not. */
  static List<CoreBinding> dependents(CoreBinding variable, List<CoreBinding> context) {
    Set<CoreBinding> moved = new HashSet<>(Set.of(variable));
    List<CoreBinding> result = new ArrayList<>(List.of(variable));
    for (CoreBinding b : context) {
      if (b == variable || b instanceof CoreEvaluatingBinding || b.getType() == null || b.getType().findFreeBindings(moved) == null) continue;
      moved.add(b);
      result.add(b);
    }
    return result;
  }

  /** The number of fields if [b] is a tuple, else 0. */
  static int fields(CoreBinding b) {
    int n = 0;
    if (head(b.getType()) instanceof CoreSigmaExpression sigma) for (CoreParameter p = sigma.getParameters(); p.hasNext(); p = p.getNext()) n++;
    return n;
  }

  /** Splits a variable of a data type on whose constructor something waits. If [single], only one with a single constructor. */
  private ConcreteExpression eliminate(CoreExpression goal, boolean single) {
    List<CoreExpression> where = new ArrayList<>(List.of(goal));
    for (Test t : tests) where.add(t.expr);
    for (Known h : known) where.add(h.type);
    where.addAll(atoms);
    List<CoreBinding> context = context();
    Set<CoreBinding> fresh = new HashSet<>();
    for (ArendRef r : meta.fresh) {
      CoreBinding b = tc.getFreeBinding(r);
      if (b != null) fresh.add(b);
    }
    CoreBinding[] found = new CoreBinding[1];
    for (CoreExpression e : where) {
      e.processSubexpression(s -> {
        if (found[0] != null) return CoreExpression.FindAction.STOP;
        if (!(s instanceof CoreFunCallExpression call) || !(call.getDefinition() instanceof CoreFunctionDefinition fun) || fun.getBody() instanceof CoreExpression) return CoreExpression.FindAction.CONTINUE;
        String n = names.get(fun.getRef());
        if (n != null && !EVALUATED.contains(n)) return CoreExpression.FindAction.CONTINUE;
        CoreExpression stuck = s.getStuckExpression();
        if (stuck == null || !(stuck.getUnderlyingExpression() instanceof CoreReferenceExpression ref)) return CoreExpression.FindAction.CONTINUE;
        CoreBinding b = ref.getBinding();
        if (b instanceof CoreEvaluatingBinding || !context.contains(b)) return CoreExpression.FindAction.CONTINUE;
        int constructors = constructors(b).size();
        if (single ? constructors == 1 : constructors > 1 && constructors <= 4 && !fresh.contains(b)) found[0] = b;
        return CoreExpression.FindAction.CONTINUE;
      });
      if (found[0] != null) return f.meta("kt-auto", new Elimination(this, found[0], null, next(single ? meta.splits : meta.splits - 1, meta.done)));
    }
    return null;
  }

  /** Splits `x` for a hypothesis `isNothing x = b`, which leaves one case. */
  private ConcreteExpression eliminateNothing() {
    List<CoreBinding> context = context();
    for (Test t : tests) {
      if (!"isNothing".equals(name(t.expr))) continue;
      if (strip(explicitArguments((CoreDefCallExpression) t.expr).getFirst()) instanceof CoreReferenceExpression ref && context.contains(ref.getBinding()) && !(ref.getBinding() instanceof CoreEvaluatingBinding)) {
        return f.meta("kt-auto", new Elimination(this, ref.getBinding(), null, next(meta.splits, meta.done)));
      }
    }
    return null;
  }

  /** The constructors of the type of [b], if it is a data type that is worth splitting. */
  List<CoreExpression.ConstructorWithDataArguments> constructors(CoreBinding b) {
    if (!(b.getType().normalize(NormalizationMode.WHNF).getUnderlyingExpression() instanceof CoreDataCallExpression data)) return List.of();
    CoreDefinition def = data.getDefinition();
    String n = names.get(def.getRef());
    if (def == prelude.getNat() || def == prelude.getFin() || def == prelude.getInt() || def == prelude.getPath() || "Or".equals(n) || "Empty".equals(n) || "Arr".equals(n)) return List.of();
    List<CoreExpression.ConstructorWithDataArguments> result = data.computeMatchedConstructorsWithDataArguments();
    return result == null ? List.of() : result;
  }

  private KtAutoMeta next(int splits, List<CoreExpression> done) {
    KtAutoMeta next = new KtAutoMeta(meta.refs, meta.auto, splits, done);
    next.work = meta.work;
    next.lemmas = meta.lemmas;
    next.fresh = meta.fresh;
    next.hidden = meta.hidden;
    return next;
  }

  /** The tactic with the search effort of a new call. */
  private ConcreteExpression fresh() {
    KtAutoMeta next = next(meta.splits, meta.done);
    next.work = new int[1];
    return f.meta("kt-auto", next);
  }

  private ConcreteExpression inner(int splits, List<CoreExpression> done) {
    return f.meta(meta.auto ? "kt-auto" : "kt-linarith", next(splits, done));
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
    Set<CoreBinding> context = new HashSet<>(context());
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

  /** A `\Sigma` whose later types mention its earlier fields: these have to be chosen. */
  private boolean isExistential(CoreExpression type) {
    if (!(head(type) instanceof CoreSigmaExpression sigma)) return false;
    for (CoreParameter p = sigma.getParameters(); p.hasNext(); p = p.getNext()) {
      for (CoreParameter q = p.getNext(); q.hasNext(); q = q.getNext()) if (q.getType().findFreeBinding(p.getBinding())) return true;
    }
    return false;
  }

  private boolean isNumber(CoreExpression type) {
    return type.normalize(NormalizationMode.WHNF).getUnderlyingExpression() instanceof CoreDataCallExpression data
      && (data.getDefinition() == prelude.getNat() || data.getDefinition() == prelude.getFin());
  }

  /** What the field [p] of a `\Sigma` can be: what makes one of the later fields an instance of `x = x`, or of something known. */
  private List<CoreExpression> witnesses(CoreParameter p, Map<CoreBinding, CoreExpression> values) {
    List<CoreExpression> result = new ArrayList<>();
    Set<CoreBinding> variable = Set.of(p.getBinding());
    for (CoreParameter q = p.getNext(); q.hasNext() && result.isEmpty(); q = q.getNext()) {
      if (!q.getType().findFreeBinding(p.getBinding())) continue;
      CoreExpression type = values.isEmpty() ? q.getType() : substitute(q.getType(), values);
      if (type.getUnderlyingExpression() instanceof CorePathTypeExpression path) {
        for (int side = 0; side < 2; side++) {
          CoreExpression a = side == 0 ? path.getLeftArgument() : path.getRightArgument(), b = side == 0 ? path.getRightArgument() : path.getLeftArgument();
          if (b.findFreeBinding(p.getBinding())) continue;
          Map<CoreBinding, CoreExpression> found = new HashMap<>();
          if (unify(a, b, variable, found) && found.containsKey(p.getBinding())) result.add(found.get(p.getBinding()));
        }
      }
      for (Known h : known) {
        Map<CoreBinding, CoreExpression> found = new HashMap<>();
        if (result.size() < 4 && unify(type, h.type, variable, found) && found.containsKey(p.getBinding())) result.add(found.get(p.getBinding()));
      }
    }
    return result;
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
    boolean chosen = false;
    for (CoreParameter q = p.getNext(); q.hasNext(); q = q.getNext()) chosen |= q.getType().findFreeBinding(p.getBinding());
    if (chosen) {
      for (CoreExpression w : witnesses(p, values)) {
        Map<CoreBinding, CoreExpression> next = new HashMap<>(values);
        next.put(p.getBinding(), w);
        List<ConcreteExpression> rest = proveFields(p.getNext(), next, witnesses);
        if (rest != null) {
          rest.addFirst(core(w));
          return rest;
        }
      }
      return null;
    }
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
    for (Test t : tests) {
      if (List.of("ltN", "leN", "eqN", "and", "or", "not").contains(Objects.requireNonNullElse(name(t.expr), ""))) continue;
      StringBuilder b = new StringBuilder();
      t.expr.prettyPrint(b, null, config);
      lines.add(DocFactory.text(b.toString().replaceAll("\\s+", " ").replaceAll("\\{Fin \\d+} ", "") + " = " + t.value));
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
