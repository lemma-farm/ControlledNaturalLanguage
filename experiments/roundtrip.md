# Bolzano in Human Lean

[Open the paired reader](https://lemma-farm.github.io/ControlledNaturalLanguage/?left=cnl&right=lean#U03.03) · [Inspect all three languages](https://lemma-farm.github.io/ControlledNaturalLanguage/roundtrip.html#U03.03) · [Generated source](Bolzano.lean) · [Native evidence](Bolzano.surface.json)

U03 is one end-to-end example for a restricted input language. The [author text and controlled adaptation](../proofs/U03.json) are manually aligned. The generator uses the expanded controlled reading. The 34 aligned items include a title, seven statement fragments, an explanation, twelve proof fragments and thirteen insertions. The title is presentation metadata. The explanation appears as an inert string. Both branches leave obligations open. **Lean reported 27 unsolved goals.** No machine check establishes that the author intended every editorial inference.

## Two ways back to controlled English

1. [Project from Human Lean](project.cjs). Given only a program, [parse its scoped syntax](reverse.cjs), verbalize the binders, propositions, branch guards and commands, then reparse every generated controlled clause and compare structure. The result has 37 controlled clauses. For example, the Lean function is total on the reals with a separate continuity hypothesis on a closed interval. The projection spells out these choices. It cannot infer the author's original restriction of the domain. A bare conclusion command requests closure and contributes no new claim.
2. [Reconstruct the editorial reading](roundtrip.cjs). Given the program, vocabulary and [presentation recipe](presentation.json), use 200 token references for names, numerals, operators and notation. The recipe retains prose frames, the title, punctuation, hints, omissions and grouping. It contains no copy of the input record. Reverse mode does not read the author file or forward trace. It parses the program, reconstructs the controlled fragments, reparses them, recompiles and compares the resulting scoped program including the inert annotation. A change to a mathematical token can change the reconstruction. A structurally incompatible edit can invalidate the recipe. A compatible change of wording inside a Lean Hint preserves that new source annotation, while editorial paraphrasing remains a presentation choice.

The [projection map](projection.json) joins fresh wording to original rows by overlap with generated Lean spans. The [alignment map](roundtrip.json) contains half-open UTF-16 offsets in four text streams and the exact code. The optional [native evidence check](Bolzano-surface.md) uses UTF-8 bytes and the digest of the program. It matches all 34 retained events, the six parameters, branch scopes and all pending goals. The native extractor needs a named companion declaration. Its unmodified planner stops at the new Hint and then at the case split. A local adapter preserves the annotation separately and delegates both branch bodies to that planner.

## Domain and limits

The accepted forward fragment uses real-valued terms, unary functions, interval membership, continuity, comparisons, logical connectives, a two-way disjunction, scoped definitions, explicit existential choices and linked calculations. The inverse recognizes the emitted, indented HumanProof subset with its fixed imports and options. Arbitrary Lean, arbitrary prose, and general source-to-source equivalence are outside this result. The ordinary parser sees the CNL and its preceding environment. The compiler also receives a section and, only for explicitly reviewed explanations, the verbatim author string. It uses no proof addresses to choose mathematical operations.

In the base reading, the witnesses do not yet have explicit predicates. Run with `--base --contextual` to see which operations remain deferred. The expanded version states the witness properties and keeps the choices in separate branches. The contextual pass can use a unique accessible interval. Remaining unresolved reference slots and optional search hints are recorded in the [trace](Bolzano.lean.json). They do not each create a separate Lean goal. The interval order is an additional modeling obligation. An unknown citation can guide later search but never supplies a hypothesis.

## Replay from the repository root

```sh
node experiments/project.cjs experiments/Bolzano.lean
node experiments/project.cjs experiments/Bolzano.lean experiments/Bolzano.surface.json
node experiments/roundtrip.cjs --reverse experiments/Bolzano.lean
node experiments/roundtrip.cjs --check
node experiments/inspect.cjs --check
node tests/reverse.cjs
node tests/project.cjs
node tests/roundtrip.cjs
node experiments/test.cjs
```

To regenerate the forward artifacts, run `node experiments/roundtrip.cjs`. After a code change, regenerate [native evidence](Bolzano-surface.md) before running `node experiments/inspect.cjs`. The latter rejects stale extracts.

To test Lean, use an authorized, already built LeanHumanProofs checkout as described in [the environment instructions](README.md). Set HUMANPROOF_LEAN to its absolute lean directory. The checks run in a fresh directory and expect Lean to report unsolved goals.

```sh
trial=$(mktemp -d)
cp experiments/ProseHint.lean experiments/Bolzano.lean experiments/Deferred.lean experiments/verify.sh "$trial/"
node tests/roundtrip.cjs "$trial"
(cd "$HUMANPROOF_LEAN" && lake env bash "$trial/verify.sh")
```

On the remote host, the annotated, erased and reworded runs gave identical ordered goal contexts and targets. The SHA-256 digest of each normalized goal log was `224486aa1bdd11aa0473c643afde856ac1e7a671498e57c14ad698d334aa4197`. Changing the first strict upper bound from 0 to 17 changed the controlled clause and the Lean goal to `g a < 17`. All four runs had 27 goals, making a comparison of counts alone insufficient. The older non-contextual draft has 24 goals.
