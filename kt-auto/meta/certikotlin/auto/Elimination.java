package certikotlin.auto;

import org.arend.core.expr.Expression;
import org.arend.ext.concrete.ConcreteClause;
import org.arend.ext.concrete.ConcreteFactory;
import org.arend.ext.concrete.expr.ConcreteCaseArgument;
import org.arend.ext.concrete.pattern.ConcretePattern;
import org.arend.ext.core.context.CoreBinding;
import org.arend.ext.core.context.CoreParameter;
import org.arend.ext.core.expr.CoreExpression;
import org.arend.ext.reference.ArendRef;
import org.arend.ext.typechecking.BaseMetaDefinition;
import org.arend.ext.typechecking.ContextData;
import org.arend.ext.typechecking.ExpressionTypechecker;
import org.arend.ext.typechecking.TypedExpression;
import org.arend.naming.reference.CoreReferable;
import org.arend.typechecking.result.TypecheckingResult;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.annotations.Nullable;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

/**
 * `\case \elim x, \elim h_1, ..., \elim h_n \with { ... }` for a variable `x` and all variables whose types mention it:
 * by the constructors of `x`, or, given an equation of `x` that is one of the `h_i`, by `idp`.
 */
final class Elimination extends BaseMetaDefinition {
  private final Prover prover;
  private final CoreBinding variable;
  private final ArendRef equation;
  private final KtAutoMeta next;

  Elimination(Prover prover, CoreBinding variable, ArendRef equation, KtAutoMeta next) {
    this.prover = prover;
    this.variable = variable;
    this.equation = equation;
    this.next = next;
  }

  /** A variable of the context as something that `\elim` accepts: Arend asks for a local name, and the API has none for a binding. */
  private static final class Variable extends CoreReferable {
    Variable(CoreBinding b) {
      super(b.getName(), new TypecheckingResult((Expression) b.makeReference(), (Expression) b.getType()));
    }

    @Override
    public boolean isLocalRef() {
      return true;
    }
  }

  @Override
  public @Nullable TypedExpression invokeMeta(@NotNull ExpressionTypechecker tc, @NotNull ContextData data) {
    ConcreteFactory f = tc.getFactory().withData(data.getMarker());
    CoreBinding e = equation == null ? null : tc.getFreeBinding(equation);
    List<CoreBinding> arguments = Prover.dependents(variable, tc.getFreeBindingsList().stream().filter(b -> !next.hidden.contains(b)).toList());
    List<ConcreteCaseArgument> cases = new ArrayList<>();
    for (CoreBinding b : arguments) cases.add(f.caseArg(f.ref(new Variable(b)), null));

    List<ConcreteClause> clauses = new ArrayList<>();
    if (equation != null) {
      clauses.add(clause(f, arguments, null, e));
    } else if (Prover.fields(variable) > 0) {
      clauses.add(clause(f, arguments, null, null));
    } else {
      for (CoreExpression.ConstructorWithDataArguments c : prover.constructors(variable)) clauses.add(clause(f, arguments, c, null));
    }
    return tc.typecheck(f.caseExpr(false, cases, null, null, clauses), data.getExpectedType());
  }

  private ConcreteClause clause(ConcreteFactory f, List<CoreBinding> arguments, CoreExpression.ConstructorWithDataArguments constructor, CoreBinding e) {
    List<ConcretePattern> patterns = new ArrayList<>();
    KtAutoMeta meta = new KtAutoMeta(next.refs, true, next.splits, next.done);
    meta.work = next.work;
    meta.lemmas = next.lemmas;
    meta.fresh = new HashSet<>(next.fresh);
    meta.hidden = new HashSet<>(next.hidden);
    meta.hidden.addAll(arguments);
    for (CoreBinding b : arguments) {
      if (b == e) {
        patterns.add(f.conPattern(f.getPrelude().getIdpRef()));
      } else if (b == variable && equation == null && constructor == null) {
        List<ConcretePattern> fields = new ArrayList<>();
        for (int i = 1; i <= Prover.fields(variable); i++) fields.add(f.refPattern(f.local(b.getName() + i), null));
        patterns.add(f.tuplePattern(fields));
      } else if (b == variable && constructor != null) {
        List<ConcretePattern> fields = new ArrayList<>();
        for (CoreParameter p = constructor.getParameters(); p.hasNext(); p = p.getNext()) {
          if (!p.isExplicit()) continue;
          String name = p.getBinding().getName();
          ArendRef ref = f.local(name == null ? "x" : name);
          meta.fresh.add(ref);
          fields.add(f.refPattern(ref, null));
        }
        patterns.add(f.conPattern(constructor.getConstructor().getRef(), fields));
      } else {
        patterns.add(f.refPattern(f.local(b.getName() == null ? "h" : b.getName()), null));
      }
    }
    return f.clause(patterns, f.meta("kt-auto", meta));
  }
}
