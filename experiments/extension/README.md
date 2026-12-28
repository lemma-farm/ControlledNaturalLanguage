# Optional Lean productions

[HumanCNL.lean](HumanCNL.lean) adds scoped tactics to an installed HumanProof package. [ProseHint.lean](../ProseHint.lean) is independent of these tactics. It stores one Lean string literal in the syntax tree as an annotation. The two modules can be used separately.

```lean
import HumanCNL
import ProseHint
open scoped HumanProof HumanCNL

example : ∀ n : ℕ, 0 < n → ∃ m : ℕ, n < m := by
  declarative
    forEach (n : ℕ) withGuard positive : 0 < n
    Hint "Use the next natural number."
    takeWitness (n + 1)
    weHave step : n < n + 1 because Nat.lt_succ_self n
    exact step
```

All inputs to the mathematical productions are Lean terms and identifiers. An author or a translator still has to resolve the mathematical objects, binders and references. No count of parsed or proved source sentences follows from these examples.

## Production choices

| Source pattern | Formal production | Check or effect |
|---|---|---|
| Quantified introduction with a condition, as in U08.16–18 | `forEach (x : T)` and optional `withGuard h : P` | Introduces already required binders and checks their types against the target. |
| Conditional proof | `supposing h : P` | Introduces the next premise. It cannot freely add an assumption. |
| Announced target | `weShow P` | Checks definitional equality and changes the displayed target. A redundant, literally unchanged target can trigger the unused-tactic linter. |
| U03.01–02, branch-local definition | `weDefine x : T := t` or `weDefine f (x : T) : U := t` | Introduces a type-checked local value or unary function. |
| Explicit reason or cited theorem | `weHave h : P because evidence` or `weApply rule` | The former requires a proof of P. The latter leaves the rule's premises for the surrounding proof. |
| Existential conclusion, as in U03 | `takeWitness t` | Supplies a witness and leaves its property open. HumanProof's existing `choose` goes in the opposite direction. |
| Two branches, as in U03.01 and U03.07 | `distinguish h : P` | Splits on P and its negation. Deriving an alternative inequality in the second branch is a separate step. |
| Ordered correspondences, as in R11.23 | `respectively (a : P) (b : Q) because [u, v]` | Checks the two explicitly supplied facts in order without making either new name available to its partner. A naming convention must first be expressed as mathematical claims. |
| G05.04–05, reference to the middle inequality | `recordLinks seq := [u, v, w]` then `citeLink 2 of seq as h : P` | Selects a one-based position and checks its type. The caller supplies the proofs, and resolves words such as “middle” to a position. |
| Editorial or author guidance | `Hint "exact wording"` | No goal, hypothesis, premise or search effect. Only this syntax kind is registered as intentionally unused. |

The examples use fresh synthetic propositions and elementary arithmetic. The links are a heterogeneous collection of checked proofs, represented by a nested conjunction ending in True. Indexing is limited to 1–256. The collection does not enforce adjacency, transitivity or numerical order of the underlying expressions. Use native `calc` for that separate check. Any compatible conjunction can be projected. The text annotation has no runtime role in checking a reason or invoking a solver.

## Replay

Use an existing, built HumanProof Lean package with its pinned mathlib. The public experiment supplies no upstream source. From the directory holding this README run the following in a shell with Lake and Python 3 available.

```sh
extension="$PWD"
cd /path/to/LeanHumanProofs/lean
lake env python3 "$extension/replay.py" > "$extension/replayed.json"
diff -u "$extension/evidence.json" "$extension/replayed.json"
```

[replay.py](replay.py) compiles the modules sequentially in a fresh temporary output directory, enables warnings as errors, checks the axiom reports in [Examples.lean](Examples.lean) and [HintCheck.lean](HintCheck.lean), then checks [Mutations.lean](Mutations.lean). The mutation file is intentionally invalid. Its required Lean exit status is 1, with exactly one expected diagnostic in each labeled block. A crash, incomplete run, different failure or unexpected success fails the replay. The recorded [evidence](evidence.json) includes the dependency fingerprint, Lean and mathlib versions, source digests, declarations checked and individual failure diagnostics. Diagnostic wording, positions and metavariable numbers can change across Lean releases.

The fixture checks seven theorems using the scoped extension plus a separate literal-annotation theorem. All eight report no axiom dependencies. Seventeen negative cases cover type and goal changes, circular reasons, missing premises, misplaced witnesses, exchanged evidence, out-of-range references, branch leakage, and misuse of text as proof. In particular the unproved premise and the annotation-only assertion both leave a visible obligation.
