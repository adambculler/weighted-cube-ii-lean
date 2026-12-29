# Equality and stability for degree-product matchings in weighted hypercubes

[Read the preprint (PDF)](paper/Weighted-Hypercube-II.pdf) · [LaTeX source](paper/Weighted-Hypercube-II.tex) · [Earlier paper and proofs](https://github.com/adambculler/weighted-cube-lean)

Choose half the vertices of a hypercube and then choose $k$ more. The earlier result guarantees at least $k$ disjoint edges whose endpoints meet a weighted degree-product threshold. When is it impossible to find even one more?

For $n \ge 2$ and $k>0$, the maximum is exactly $k$ **for every strictly positive choice of direction weights** if and only if the chosen vertices contain an entire parity class. Equivalently, they include every bit string with an even number of ones, or every bit string with an odd number of ones. For a single weighting, there are other ways to attain equality.

The preprint also treats the half-size case, gives finite tests for universal equality, and studies how many vertex swaps are needed to reach equality when one direction dominates. It does not classify all configurations for every fixed weighting.

## Check the proofs

With [Elan](https://lean-lang.org/install/) installed, run these commands from the repository root. The first run needs network access for the pinned toolchain and dependencies.

```sh
lake exe cache get
lake env sh verify-plus.sh
```

The script compiles the modules in dependency order under Lean 4.35.0, treats warnings as errors and prints axiom dependencies for selected results. Use the script rather than relying on a bare `lake build`.

| Question | Where to look |
| --- | --- |
| When does every positive weighting give equality? | [Universal](Universal.lean) and [HalfTest](HalfTest.lean) |
| How many weightings must a detecting family include? | [TestLower](TestLower.lean) |
| What happens with one dominant direction? | [Concrete](Concrete.lean), [Stability](Stability.lean), [Sharp](Sharp.lean) and [Threshold](Threshold.lean) |
| How does a matching certify equality? | [EqualityCore](EqualityCore.lean), [Theorems](Theorems.lean) and [Faces](Faces.lean) |
| Which statements are checked together? | [Review](Review.lean) and [ReviewPlus](ReviewPlus.lean) |

## Research transparency

Adam Blake Culler directed the project and set the verification requirements. OpenAI GPT-6.3 Astra, used through Hermes Agent, contributed the mathematical arguments, manuscript and formal proofs. Lean checks the formal statements and their proofs, not the prose, correspondence between the two, or originality. This is a preprint without independent human peer review. No priority claim is made.
