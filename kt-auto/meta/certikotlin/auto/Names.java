package certikotlin.auto;

import java.util.List;
import java.util.Map;

/** The definitions that the tactics refer to, and the tables of rules (see Kt.Auto.Rules). */
final class Names {
  private Names() {}

  /** Names by the module that defines them. */
  static final Map<String, List<String>> DEFINITIONS = Map.of(
    "Kt.Base", List.of("Bool", "Bool.true", "Bool.false", "Maybe.nothing", "Maybe.just", "Empty", "isNothing", "and", "or", "not", "if", "ltN", "leN", "eqN", "natSub"),
    "Kt.Lemmas", List.of("absurd", "inv", "transport", "pmap", "and-true", "true-and", "not-true", "not-false", "bool-ext"),
    "Kt.Int32", List.of("iadd", "isub", "ineg", "imul", "imax", "imin", "iquot", "irem", "ilt"),
    "Kt.Pure", List.of("aSize", "nth", "alen", "aset", "Arr"),
    "Kt.Spec", List.of("Or", "Or.inl", "Or.inr", "toZ", "+Z", "-Z", "*Z", "maxZ", "minZ", "<=Z"),
    "Kt.Arith", List.of("natMax", "natMin", "natPred", "leN-antisym", "leN-0"),
    "Kt.Auto.Linear", List.of("var", "num", "succ", "plus", "times", "timesR", "end", "cell", "none", "fact", "refute", "prove-le"),
    "Kt.Auto.Rules", List.of(
      "iadd-value", "iadd-minus", "isub-value", "isub-below", "ineg-value", "imul-value", "imax-value", "imax-neg-l", "imin-value",
      "iquot-value", "irem-value", "aSize-value", "natSub-value", "natSub-none", "natMax-r", "natMax-l", "natMin-l", "natMin-r",
      "natPred-value", "natPred-none", "mod-value", "mod-below", "div-mod", "natSub-cases", "natMax-cases", "natMin-cases2",
      "natPred-cases", "if-cases-rule", "ilt-test", "ilt-neg", "ilt-pos", "ilt-rank", "leZ-rank", "rank", "rank-value", "rank-negative", "rank-not-negative", "rank-below-zero", "if-true-test", "if-false-test", "mul-bound", "mul-swap", "natMin-swap", "equal-arguments", "natMax-swap", "nth-equal", "natSub-bounds", "natMax-bounds", "natMin-bounds",
      "toZ-pos", "plusZ-pos", "mulZ-pos", "maxZ-pos'", "minZ-pos'", "subZ-pos", "excessZ-pos", "leZ-test", "pos-eq", "eq-pos", "toZ-lower",
      "clash", "fin-nat", "fin-range", "lt-le", "not-lt-le", "not-le-le", "eq-le", "eq-ge", "eqN-cases", "eqN-le", "eqN-ge",
      "le-lt", "le-not-lt", "lt-not-le", "le-eq", "lt-neq", "gt-neq", "le-fin",
      "and-false-cases", "or-true-cases", "or-false-both'", "and-false-l", "and-false-r", "or-true-l", "or-true-r", "or-both-false",
      "not-of-false", "not-of-true", "bool-of", "bool-to", "or-split", "bool-cases", "nothing-just", "just-nothing", "just-just",
      "alen-write", "nth-write-same", "nth-write-before", "nth-write-after"));

  /** Value rules: what is known of `f a b` once the side conditions are proved. `%` and `/` are the Prelude's. */
  static final Map<String, List<String>> VALUES = Map.ofEntries(
    Map.entry("iadd", List.of("iadd-value", "iadd-minus")),
    Map.entry("isub", List.of("isub-value", "isub-below")),
    Map.entry("rank", List.of("rank-value", "rank-negative", "rank-not-negative", "rank-below-zero")),
    Map.entry("ineg", List.of("ineg-value")),
    Map.entry("imul", List.of("imul-value")),
    Map.entry("imax", List.of("imax-value", "imax-neg-l")),
    Map.entry("imin", List.of("imin-value")),
    Map.entry("iquot", List.of("iquot-value")),
    Map.entry("irem", List.of("irem-value")),
    Map.entry("aSize", List.of("aSize-value")),
    Map.entry("natSub", List.of("natSub-value", "natSub-none", "natSub-bounds")),
    Map.entry("natMax", List.of("natMax-r", "natMax-l", "natMax-bounds")),
    Map.entry("natMin", List.of("natMin-l", "natMin-r", "natMin-bounds")),
    Map.entry("natPred", List.of("natPred-value", "natPred-none")),
    Map.entry("if", List.of("if-true-test", "if-false-test")),
    Map.entry("%", List.of("mod-value", "mod-below", "div-mod")),
    Map.entry("/", List.of("div-mod")));

  /** Case rules, tried when the goal does not follow otherwise. */
  static final Map<String, String> CASES = Map.of(
    "natSub", "natSub-cases", "natMax", "natMax-cases", "natMin", "natMin-cases2", "natPred", "natPred-cases", "if", "if-cases-rule");

  /** Test rules: another boolean that `f a b` is equal to. */
  static final Map<String, List<String>> TESTS = Map.of(
    "ilt", List.of("ilt-test", "ilt-neg", "ilt-pos", "ilt-rank"),
    "if", List.of("if-true-test", "if-false-test"));
}
