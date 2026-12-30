package certikotlin.auto;

import org.arend.ext.concrete.expr.ConcreteExpression;
import org.arend.ext.concrete.expr.ConcreteTupleExpression;
import org.arend.ext.core.context.CoreBinding;
import org.arend.ext.core.expr.CoreExpression;
import org.arend.ext.error.TypecheckingError;
import org.arend.ext.reference.ArendRef;
import org.arend.ext.typechecking.BaseMetaDefinition;
import org.arend.ext.typechecking.ContextData;
import org.arend.ext.typechecking.ExpressionTypechecker;
import org.arend.ext.typechecking.TypedExpression;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.annotations.Nullable;

import java.util.List;
import java.util.Map;
import java.util.Set;

/** `kt-linarith` and, if [auto], `kt-auto`. The tactic calls itself for the cases it splits a goal into. */
class KtAutoMeta extends BaseMetaDefinition {
  final Map<String, ArendRef> refs;
  final boolean auto;
  /** How many more case splits may be nested. */
  final int splits;
  /** What has been split on around here. */
  final List<CoreExpression> done;
  /** Variables that a split of a data variable introduced: these are not split again, or trees would never end. */
  Set<ArendRef> fresh = Set.of();

  /** Variables that have been eliminated around here. Arend keeps them in the context, next to those that replace them. */
  Set<CoreBinding> hidden = Set.of();

  /** Lemmas given by name: the tactic finds their arguments. */
  List<ArendRef> lemmas = List.of();

  /** How many systems of inequalities one call may solve, cases included. */
  static final int LIMIT = Integer.getInteger("kt.auto.limit", 40000);
  /** How many it has solved. Shared by the calls inside. */
  int[] work;

  KtAutoMeta(Map<String, ArendRef> refs, boolean auto, int splits, List<CoreExpression> done) {
    this.refs = refs;
    this.auto = auto;
    this.splits = splits;
    this.done = done;
  }

  @Override
  public boolean @Nullable [] argumentExplicitness() {
    return new boolean[] { true };
  }

  @Override
  public int numberOfOptionalExplicitArguments() {
    return 1;
  }

  @Override
  public boolean requireExpectedType() {
    return true;
  }

  @Override
  public @Nullable TypedExpression invokeMeta(@NotNull ExpressionTypechecker typechecker, @NotNull ContextData data) {
    List<? extends ConcreteExpression> given = List.of();
    if (!data.getArguments().isEmpty()) {
      ConcreteExpression arg = data.getArguments().getFirst().getExpression();
      given = arg instanceof ConcreteTupleExpression tuple ? tuple.getFields() : List.of(arg);
    }
    CoreExpression type = data.getExpectedType();
    if (type == null) {
      typechecker.getErrorReporter().report(new TypecheckingError("The expected type is unknown", data.getMarker()));
      return null;
    }
    KtAutoMeta meta = this;
    if (work == null) {
      // A call from a proof: this object is shared by all of them.
      meta = new KtAutoMeta(refs, auto, splits, done);
      meta.work = new int[1];
    }
    try {
      return new Prover(typechecker, data.getMarker(), meta, given).run(type);
    } catch (NullPointerException | IllegalArgumentException | ClassCastException | IndexOutOfBoundsException e) {
      // A mistake in the tactic should cost one goal, not the run of Arend.
      typechecker.getErrorReporter().report(new TypecheckingError("Internal error in kt-auto: " + e + " at " + e.getStackTrace()[0], data.getMarker()));
      return null;
    }
  }
}
