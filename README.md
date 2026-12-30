# CertiKotlin

Machine-checked correctness proofs for Kotlin programs. kt2ard translates a subset of Kotlin into
[Arend](https://arend-lang.github.io/), where the translated code runs (tests are proved by
evaluation) and where its specifications are proved.

| Directory | What it is |
|---|---|
| [`kt2ard/`](kt2ard/README.md) | the Kotlin → Arend compiler, built on the K2 compiler: translation, specifications, proof goals |
| [`kotlin-shared/`](kotlin-shared/README.md) | the Arend library generated code runs on: Kotlin's semantics for the subset |
| [`kt-auto/`](kt-auto/README.md) | the tactics `kt-linarith` and `kt-auto`, which prove routine goals about translated code |
| [`samples/`](samples/README.md) | 30 algorithmic problems with Kotlin solutions and tests; 23 of them translate and have specifications |
| `samples/kt2ard-samples/` | kt2ard's output for the samples (generated, kept in the repository so proofs can be written against it) |
| `samples/proofs/` | hand-written Arend proofs: all 23 specifications are proved |

Plans and design notes: [`samples/SUBSET.md`](samples/SUBSET.md) (the Kotlin subset),
[`samples/AREND_PLAN.md`](samples/AREND_PLAN.md) (its semantics),
[`kt2ard/BACKEND_PLAN.md`](kt2ard/BACKEND_PLAN.md) (the compiler backend).

## Building and checking

Use JDK 21 and download `Arend.jar` and `arend-lib.zip` from the [Arend 1.13.0 release](https://github.com/arend-lang/Arend/releases/tag/v1.13.0).
Place `arend-lib.zip` in the repository root for the hand-written sample proofs. Put an executable
wrapper named `arend` on your `PATH`, or pass its path to Gradle with `-Parend=<path>`. The wrapper
should run `exec java -jar /path/to/Arend.jar "$@"`: the build compiles the tactics of kt-auto against that jar
(or `-ParendJar=<path>`).

To reproduce CI's source build, check out the Arend commit pinned in the [CI workflow](.github/workflows/ci.yml).
Run `./gradlew :cli:jarDep :arend-lib:meta:libZip` in that checkout and copy
`arend-lib/meta/build/distributions/arend-lib.zip` into this repository's root.

```sh
./gradlew check                       # all of the following
./gradlew :kt2ard:test                # unit tests of the compiler
./gradlew :kt2ard:testKotlinShared    # kotlin-shared's Arend tests
./gradlew :kt2ard:testKtAuto          # builds the tactics of kt-auto and tests them
./gradlew :kt2ard:checkSamples        # samples: JVM, translation, generated library up to date, Arend, proofs
./gradlew :kt2ard:updateSamples       # rewrite samples/kt2ard-samples after a change in kt2ard's output
```

Without `arend` these tasks fail: generated code and proofs mean nothing until Arend has checked
them. `-PskipArend` runs without it and says so.
