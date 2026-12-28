# Controlled English to Lean

These examples were tested on Linux using the [real reader input](../proofs/U03.json) and the [browser parser](../parser/corpus.js). A generated draft can elaborate with unsolved goals. The results below distinguish checked examples from draft obligations.

## Current reader examples

[Human Lean and its two English projections](roundtrip.md) covers the complete expanded Bolzano reading with 27 open goals, including the [native scope and goal extraction](Bolzano-surface.md). The [typed Picard calculation](picard/README.md) has 24 open goals. The [optional grammar extension](extension/README.md) has separate checked examples.

## Run the translator

[Sign input](Sign.json) → [generated sign example](Sign.lean) · [Expanded Bolzano input](../proofs/U03.json) → [generated draft](Deferred.lean) · [operation trace](Deferred.lean.json) · [Lean outcomes](checked.json)

The [translator](translate.cjs) accepts either a reader record or two arrays of controlled strings named `statement` and `body`. Its input to the compiler consists of section names and syntax trees. It does not read clause addresses, proof names or editorial operation labels. It supports a fragment of real arithmetic, interval membership, unary functions, continuity, branch-local definitions, two-way case analysis, scoped witnesses and calculation chains. Unsupported syntax, unbound names, insufficiently specified witnesses and invalid relation compositions produce errors. This is a partial translation. The trace marks omitted claims with unresolved contextual holes and identifies advisory reasoning, including source references.

Run these commands at the repository root. Generation uses Node.js alone. The examples below regenerate the checked-in outputs and their action traces.

```bash
node experiments/test.cjs
node experiments/check-fixtures.cjs
node experiments/reproduce.cjs
node experiments/translate.cjs experiments/Sign.json experiments/Sign.lean - --auto
node experiments/translate.cjs experiments/Reflexive.json experiments/Reflexive.lean - --auto
node experiments/translate.cjs experiments/Mixed.json experiments/Mixed.lean
node experiments/translate.cjs proofs/U03.json experiments/Deferred.lean definitions/U03.json
```

The fixed harness supplies imports, options, fresh local names and a final request to conclude. The visitor emits the theorem parameters, assumptions, target and declarative body from the typed trees. A function declared on a closed interval is modeled by a total real function with restricted continuity. Its interval order is a separate open obligation. The compiler waits for an explicit witness property in the expanded text. A reason never adds a hypothesis. The tests rename every clause address, change variables and operators, erase hints and reject malformed input.

| Generated example | Result with the pinned HumanProof dependency |
|---|---|
| [Sign](Sign.lean) and [Reflexive](Reflexive.lean) | Both checked with exit 0. |
| [Mixed](Mixed.lean) | Three comparisons and the unrelated target remain open. The final context contains a &lt; d. |
| [Bolzano](Deferred.lean) | 24 open obligations across two branches. The broader translation emits additional claims beyond the earlier pilot. A separate automation run ended with exit 137 and no Lean verdict. |

## Earlier pilot and calculation controls

| Input | Lean file | Observed result |
|---|---|---|
| [U03.01–03](https://lemma-farm.github.io/ControlledNaturalLanguage/#U03.03) | [SignControl](SignControl.lean) | Checked. One sign in the increasing branch. |
| [Expanded U03](https://lemma-farm.github.io/ControlledNaturalLanguage/?right=expandedCnl#U03.X05) | [U03Deferred](U03Deferred.lean) | 13 scoped obligations with automation disabled. |
| Same reading | [U03Auto](U03Auto.lean) | 3 open goals with automation enabled. |
| [U08.54–57](https://lemma-farm.github.io/ControlledNaturalLanguage/#U08.55) | [CalcU08](CalcU08.lean) | 5 open equalities and an independent target. Only chain structure is translated. |
| [Mixed chain input](calc.cjs) | [CalcMixed](CalcMixed.lean) | 3 comparisons and an independent target. The context contains the conditional result a &lt; d. |
| Handwritten dependency check | [CurrentSmoke](CurrentSmoke.lean) | Checked separately against newer Mathlib. |

[Lean results with local contexts](results.json) · [Calculation results](calc-results.json) · [Parsed U03 input](parser-trace.json) · [Picard terms and hint payloads](calc-trace.json)

## Scope of the examples

The first Bolzano pilot used an adapter that selected a subset of the expanded reading. The premise and conclusion terms, auxiliary functions, inequalities, continuity assertions and explicit choices came from parsed clauses. Its selection was specific to this document. The control checks the first inequality with an optional local hint. The harness supplies imports, binder conventions, the automation switch and the two-branch proof layout. A total real function with continuity on a closed interval models the textbook function. This exposes endpoint order as a separate unresolved condition.

The original compressed choices leave their properties implicit. The expanded [first](https://lemma-farm.github.io/ControlledNaturalLanguage/#U03.X05) and [second](https://lemma-farm.github.io/ControlledNaturalLanguage/#U03.X11) choices supply these properties. No proof of the cited lemma is inserted. Automation leaves the ordering of a and b open, together with a zero in the open interval for each of the two definitions of g. Later deductions may depend on these missing witnesses.

The earlier CalcU08 pilot abstracts six full expressions as real parameters. It does not formalize integration or passage to a limit. The calculation introduces a local fact without discharging the independent test goal. Run `node experiments/calc.cjs` from the checkout to regenerate both chains and test removal of the two edge hints.

## Replay the Lean checks

Use a fresh parent directory with Git, elan, Node.js and Python 3. The [HumanProof dependency](https://github.com/lemma-farm/LeanHumanProofs) needs authorized access. No dependency source or authentication material is included here. Run the following in a shell with the public checkout as your current directory.

```bash
reader="$PWD"
cd ..
git clone https://github.com/lemma-farm/LeanHumanProofs.git
cd LeanHumanProofs
git checkout --detach 31ceb9130dc3441480ef6f23a3b94c4c6c9f065b
cd lean
lake exe cache get
lake build HumanProof
git -C .lake/packages/mathlib rev-parse HEAD
lean --version
lake env lean "$reader/experiments/Sign.lean"
lake env lean "$reader/experiments/Reflexive.lean"
lake env lean "$reader/experiments/Mixed.lean"
trial=$(mktemp -d)
cp "$reader/experiments/"{ProseHint,Deferred}.lean "$trial/"
lake env bash -c 'cd "$1" && lean -o ProseHint.olean ProseHint.lean && LEAN_PATH="$PWD:$LEAN_PATH" lean Deferred.lean' _ "$trial"
lake env lean "$reader/experiments/SignControl.lean"
lake env lean "$reader/experiments/U03Deferred.lean"
lake env lean "$reader/experiments/U03Auto.lean"
lake env lean "$reader/experiments/CalcMixed.lean"
lake env lean "$reader/experiments/CalcU08.lean"
```

The HumanProof checkout pins Lean 4.35.0-rc2 and Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55. Sign, Reflexive and SignControl must exit 0. The six unfinished examples must exit 1 solely for unsolved goals. Check the goals against the linked JSON. Unexpected elaboration errors are failures.

The separate smoke test used Lean 4.38.0-rc2. Start again in the public checkout.

```bash
reader="$PWD"
cd ..
git clone https://github.com/leanprover-community/mathlib4.git MathlibCurrent
cd MathlibCurrent
git checkout --detach b7808c32e98265187e4a9da8ff7380cebbf94efc
lake exe cache get Mathlib/Analysis/Calculus/MeanValue.lean Mathlib/Topology/Order/IntermediateValue.lean
lake env lean "$reader/experiments/CurrentSmoke.lean"
```

The parsed text and adapted examples draw on Jiří Lebl, [Basic Analysis I, version 6.3](https://www.jirka.org/ra/realanal.pdf), © 2009–2026. Segmentation, controlled wording, inserted explanations and translations are editorial adaptations under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
