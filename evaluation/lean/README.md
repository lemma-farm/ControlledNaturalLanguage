# Checking a draft and recording its gaps

This runner takes generated Lean text as input. It never consults a corpus, a split assignment or a proof bank. All fixtures in this directory are synthetic.

For each input, two independent runs use the same theorem type, binders and tactic body.

1. Lean checks the original declaration. A closed draft must elaborate successfully. The only permitted error on an open draft is Lean's `Tactic.unsolvedGoals`.
2. The companion imports [GapCheck](GapCheck.lean) and replaces the seven characters `theorem` with `#record`. The command elaborates the named, implicit and instance binders and checks that the target has type Prop. It runs the tactic block on a disposable goal without error recovery. It then emits the remaining goals as JSON. It declares no theorem, adds no facts, and does not assign a proof to an open goal.

The runner requires the complete, ordered, pretty-printed goal displays from both runs to agree after whitespace normalization. This includes the displayed contexts. A successful registration alone cannot qualify a draft as closed. Normal Lean imports and the chosen local hypotheses remain part of the mathematical assumptions.

## Setup

Use a previously built HumanProof Lean package with its pinned mathlib, Lean 4.35.0-rc2 and Python 3.10 or later on Linux. No private dependency is included here. Run the following from the root of this repository, replacing the package path. The sibling [literal annotation](../../experiments/ProseHint.lean) and [scoped productions](../../experiments/extension/HumanCNL.lean) are built into this directory. The script makes no changes to HumanProof.

```sh
runner="$PWD/evaluation/lean"
cd /path/to/LeanHumanProofs/lean
lake env bash "$runner/build.sh"
lake env python3 "$runner/check.py" > "$runner/replayed.json"
diff -u "$runner/synthetic-evidence.json" "$runner/replayed.json"
lake env python3 "$runner/run.py" --output "$runner/demo" \
  "$runner/synthetic/Open.lean" "$runner/synthetic/Closed.lean"
```

[check.py](check.py) also checks a deliberately invalid prelude immediately followed by a valid file using the same names. The intentionally bad declaration cannot supply a definition or conflict with a declaration in the next file. Seven forbidden source mutations must be rejected before Lean starts. A literal annotation containing the same words is accepted.

## Input and output

A single input must contain the usual imports, any allowed opens, namespaces, sections, structure or single-line definition commands, then exactly one one-line header beginning with `theorem reading` and ending in ` := by`. The first indented line must be `declarative`. See [Open.lean](synthetic/Open.lean) for an example. Use the native HumanProof nested syntax `claim h : P :=` followed by an indented tactic body. Opening a new anonymous section in the source is optional.

The input gate targets a trusted generator. It permits a limited set of command heads, tactic heads, imports and options. Strings are accepted only in the literal `Hint` form. It rejects source constructs such as new axioms, admissions, custom syntax, macro declarations, embedded tactic proofs, command escapes and imports outside the listed libraries. The companion also checks the elaborated target, local types, local definition bodies and attempted proof for admissions. These checks are a defense against generation mistakes. They are neither an isolation boundary for untrusted Lean programs nor an audit of every imported theorem or macro.

Each invocation writes `index.json` in the output directory. In each input folder, `draft.json` and `companion.json` contain the raw Lean diagnostics, `companion.lean` is the generated input, and `report.json` records the classified result and the source-mapped gaps. Rejected inputs have an index entry only. Use a fresh output directory for each run.

| Status | Meaning |
| --- | --- |
| `closed` | Native declaration checked and the companion reported no residual goals. |
| `open` | The only native errors were unsolved goals. The companion succeeded with matching goal displays. |
| `invalid` | Another Lean error, an admission warning, a missing report or a discrepancy between runs. |
| `rejected` | Input failed the source gate or could not be read. |
| `infrastructure-error` | The process timed out, crashed, exceeded a bound or returned unusable diagnostics. |

The runner exits zero only when every file is either open or closed. The separate Lean process for an open draft normally exits one. Its standalone companion exits zero. For batched runs `processExit` belongs to the whole process. The per-input `errors` flag comes from that file's own Lean message log.

Each gap includes its tag, pretty-printed target, ordered visible local declarations with types and any values, the full Lean goal display and a source range. Lines are one-based and columns zero-based in Lean's file map. The end is exclusive. The companion adds one import line. The runner removes that one-line offset in the report. Raw diagnostics retain companion coordinates. The smallest tactic info range that first contains the new metavariable is used when available. `origin: body` explicitly indicates a fallback to the proof-body range. An automatically generated obligation may originate at a block instead of at a single sentence.

## Batching and bounds

The default batch size is ten, with a maximum of 64. Files are grouped by their exact import lines. [Batch.lean](Batch.lean) loads only the shared imports once per group and mode. Each file gets a fresh parser, command state, message log and the original post-import environment. The frontend processes files sequentially. `--batch-size 1` uses ordinary `lean --json` on each file as a separate process.

All runs use one Lean worker thread. Defaults are a 420-second timeout per process, a 16,384 MiB Lean memory threshold and a hard 32,768 MiB virtual address-space limit for the process. Mapped library files contribute to address-space consumption. Override with `--timeout`, `--memory` and `--address-space`. A process failure disqualifies its affected batch. Retry in smaller batches to isolate it. Input size is capped at one MiB per file.
