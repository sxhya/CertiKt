# kt-auto

Two tactics for proofs about code that [kt2ard](../kt2ard/README.md) translates. `\import Kt.Auto` gives

- `kt-linarith`: linear arithmetic that knows Kotlin's operations;
- `kt-auto`: that, and the routine steps around it.

```arend
\func inc {i : Int32} {n : Nat} (p : i < n) (q : n <= 100000) : iinc i <= n => kt-linarith
\func half {lo hi : Int32} (p : lo <= hi) (q : hi <= 1000000000) : lo <= iquot (iadd lo hi) 2 => kt-linarith

\func tgoals : maxArea-termination-goals invs \cowith
  | tenter15 => kt-auto
  | tnext15 => kt-auto
```

With generated goals (kt2ard README, "Goals"), what remains to be written is the invariant and the lemmas that need an
idea. In sample [005](../samples/proofs/src/problems/p005_container_with_most_water/Proof.ard) that is the invariant and one
witness. In [030](../samples/proofs/src/problems/p030_trapping_rain_water/Proof.ard) the lemmas about water are proved by
hand and passed to the tactic, which does the loop.

## What they do

`kt-linarith` proves comparisons (`<`, `<=`, `==`, `ilt`, `<=Z`, ..., also negated) and equations of `Nat`, `Int32` and `Int`,
or anything if the hypotheses contradict each other. It takes every hypothesis in the context that it can read, and
translates operations where they mean what they seem to: `iadd a b` is `a + b` once `a + b < 2^32` is proved, `ilt a b` is
`a < b` once both are proved to be below 2^31, `toZ x` is `pos x`, and so on. It proves these side conditions itself, from the
same hypotheses. Products are compared factor by factor, and bounded by the bounds of their factors.

`kt-auto` also

- introduces parameters, and takes `\Sigma`, `and`, `or`, `not` and `Or` apart, in goals and hypotheses;
- uses quantified hypotheses, at the indices at which arrays are read;
- tries these indices as witnesses for `\Sigma (i : Nat) ...`, and finds other witnesses by matching (`p' := x` for `just x = just p'`);
- uses equations of data: after `t = just n` it works with `just n`, on which functions compute;
- splits a variable of a data type (`Maybe`, a value class) that a function is waiting for;
- reads arrays after a write, `nth (aset xs i v) j`;
- uses a hypothesis about `i` for an equal number: `P (suc i)` for `P (iinc i)`;
- fills in records of goals: `\func goals : maxArea-goals invs => kt-auto`. To prove some of the fields by hand, give these in
  the type: `maxArea-goals invs { | ret24 pre c8 inv c => ... } => kt-auto`;
- splits cases, at most 5 deep: on `Or`, on premises of quantified hypotheses, on `if`, and on which argument of `natMax`,
  `natMin` or `natSub` is larger.

`kt-auto (e_1, ..., e_n)` also uses the facts and lemmas `e_i`. For a lemma its **name** is enough: the tactic finds the
arguments, by matching the conclusion with the goal and with terms that occur, and premises with what is known. So

```arend
\func every-combine {t : Maybe TreeNode} {p q s : Int32 -> Bool} (f : \Pi (x : Int32) -> p x -> q x -> s x)
  (a : every p t) (b : every q t) : every s t \elim t
  | nothing => idp
  | just (mkTreeNode v l r) => kt-auto (every-combine)
```

is a proof by induction: the choice to do one, and on what, is yours, and the function's own name gives the hypothesis. A
lemma's premise that is not known is looked for among the other lemmas.

They do not choose an induction or an invariant, and do not step through code: that is what the generated goals are for. If the
choice of a lemma's arguments is the point of a proof, apply the lemma yourself: with many candidates the search gives up.
Arithmetic on signed values that may be negative is out of reach, but not their order (`ilt`, `ile`, `toZ a <=Z toZ b`).

If a goal is not proved, the error shows what the tactic knew. A fact that is missing there is what the invariant lacks,
or a lemma to pass. Unneeded lemmas cost case splits, so pass only what the goal is about.

## Why it can be trusted

The tactics only write Arend terms, which Arend checks as if they were typed by hand. `meta/` finds, for arithmetic, how often to
add up which facts to get a contradiction. That this is one is checked by evaluating `check` in
[`Kt.Auto.Linear`](src/Kt/Auto/Linear.ard), which is proved correct there (`refute`).

## Adding an operation

Prove a rule in [`Kt.Auto.Rules`](src/Kt/Auto/Rules.ard), a lemma that takes the operation's explicit arguments and then side
conditions, and add its name to the tables in [`Names.java`](meta/certikotlin/auto/Names.java). For example, for `isub`:

```arend
\func isub-value (a b : Int32) (p : b <= a) : isub a b + b = a
```

No rule may add a literal near 2^32 to an unknown number, on either side: Arend would expand it (kotlin-shared README,
"Evaluation"). That is why `isub-value` is not `isub a b = a + 2^32 - b` or the like.

## Building and testing

The tactics are an Arend extension in Java. Arend loads its classes from `ext/`, which is not in the repository:

```sh
./gradlew :kt2ard:compileKtAuto   # compiles meta/ into ext/
./gradlew :kt2ard:testKtAuto      # the tests in test/ have to be proved, the goals in rejected/ refused
```

`KT_AUTO_DEBUG=1 arend --no-daemon ...` prints what the tactics try.
