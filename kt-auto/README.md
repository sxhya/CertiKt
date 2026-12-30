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
- tries these indices as witnesses for `\Sigma (i : Nat) ...`;
- splits cases, at most 5 deep: on `Or`, on premises of quantified hypotheses, on `if`, and on which argument of `natMax`,
  `natMin` or `natSub` is larger.

`kt-auto (e_1, ..., e_n)` also uses the facts and lemmas `e_i`. A lemma has to be about numbers and array elements that occur.

They do **no induction**, do not look into recursive functions (`natSum n f` is just a number), do not rewrite with equations
between data (`t = just n`), and do not step through code: that is what the generated goals are for. Signed values that may be
negative are only compared where their signs are known.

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
./gradlew :kt2ard:testKtAuto      # test/Kt/AutoTest.ard has to be proved, the goals in rejected/ refused
```

`KT_AUTO_DEBUG=1 arend --no-daemon ...` prints what the tactics try.
