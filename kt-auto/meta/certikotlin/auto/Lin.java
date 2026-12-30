package certikotlin.auto;

import org.arend.ext.concrete.ConcreteFactory;
import org.arend.ext.concrete.expr.ConcreteExpression;
import org.arend.ext.reference.ArendRef;

import java.math.BigInteger;
import java.util.Map;
import java.util.function.Function;

/** A linear expression, as `Lin` in Kt.Auto.Linear. Its shape is that of the Arend term it was read from. */
sealed interface Lin {
  record Var(int index) implements Lin {}
  record Num(BigInteger value) implements Lin {}
  record Succ(Lin arg) implements Lin {}
  record Plus(Lin left, Lin right) implements Lin {}
  /** `factor * arg`, or `arg * factor` if not [onLeft]. */
  record Times(BigInteger factor, Lin arg, boolean onLeft) implements Lin {}

  /** Adds the coefficients of this, times [k], to [coefs], where -1 stands for the constant. */
  default void addTo(Map<Integer, BigInteger> coefs, BigInteger k) {
    switch (this) {
      case Var v -> coefs.merge(v.index, k, BigInteger::add);
      case Num n -> coefs.merge(-1, k.multiply(n.value), BigInteger::add);
      case Succ s -> { coefs.merge(-1, k, BigInteger::add); s.arg.addTo(coefs, k); }
      case Plus p -> { p.left.addTo(coefs, k); p.right.addTo(coefs, k); }
      case Times t -> t.arg.addTo(coefs, k.multiply(t.factor));
    }
  }

  /** The number this is, if it is a literal. */
  default BigInteger literal() {
    return switch (this) {
      case Num n -> n.value;
      case Succ s -> { BigInteger v = s.arg.literal(); yield v == null ? null : v.add(BigInteger.ONE); }
      default -> null;
    };
  }

  /** This as a term of `Lin`, with the variables numbered by [index]. */
  default ConcreteExpression concrete(ConcreteFactory f, Function<String, ArendRef> ref, Function<Integer, Integer> index) {
    return switch (this) {
      case Var v -> f.app(f.ref(ref.apply("var")), true, f.number(index.apply(v.index)));
      case Num n -> f.app(f.ref(ref.apply("num")), true, f.number(n.value));
      case Succ s -> f.app(f.ref(ref.apply("succ")), true, s.arg.concrete(f, ref, index));
      case Plus p -> f.app(f.ref(ref.apply("plus")), true, p.left.concrete(f, ref, index), p.right.concrete(f, ref, index));
      case Times t -> t.onLeft
        ? f.app(f.ref(ref.apply("times")), true, f.number(t.factor), t.arg.concrete(f, ref, index))
        : f.app(f.ref(ref.apply("timesR")), true, t.arg.concrete(f, ref, index), f.number(t.factor));
    };
  }
}
