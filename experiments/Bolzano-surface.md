# Extracting the Bolzano outline

[Bolzano.surface.json](Bolzano.surface.json) records the Lean elaboration of [Bolzano.lean](Bolzano.lean) in outline mode, with automation disabled. **All 27 obligations remain open.** They include the proposed interval order, both witness choices and both branch conclusions.

The host extractor expects a named declaration. It rejected the anonymous example as uncaptured. The [adapter](bolzano_surface.py) names a temporary copy `theorem bolzano` and leaves the proof body unchanged. It maps the resulting ranges back to the original bytes and checks each source slice. The top-level SHA-256 digest covers the original file, including comments and whitespace.

## Reading the evidence

- The native LeanHumanProofs extractor captured 69 syntax and tactic events. The compact view retains 34 events, including the declarative block, both bullets, the disjunction split, local definitions, statements, choices, conclusions and the literal hint. It omits parser alternatives and redundant sequence wrappers.
- A span uses one-based lines and zero-based UTF-8 bytes with an exclusive end. The scope array names the enclosing bullet by its starting line. The bullets themselves belong to the outer scope. Lean's goal tags identify the left and right branches.
- Each event lists its goals before and after the tactic. The `goals` table associates each goal with its target and its ordered local context. The `locals` table records the types and available definitions of the 39 local binders. Compact IDs preserve sharing within this export. They need not be stable across edits.
- The 57 recorded goal states include 27 pending goals. Each pending goal has an authored origin. The `pending` array on the matching event points back to it. An empty list of active goals after a conclusion does not establish that its deferred obligations have been proved.
- The literal `Hint` at line 8 preserves its complete source text and has identical input and output goals. A separate extraction without the hint and its import yielded the same goal targets, local contexts, binder data and pending goal IDs.

## What the planner did

The host's unmodified prose planner rejects `HumanProof.proseHint` at line 8. Without the hint it stops at `Lean.Parser.Tactic.rcases`. The `plannerError` field retains the host's abbreviated diagnostic. The complete annotation is in the event source.

The adapter handles this particular two-branch split. It checks the extracted branch tags, bullet goal identities, consumed disjunction and new hypotheses. It records the hint as annotation metadata and delegates the two branch bodies to the host planner. The planner produced 15 and 13 steps respectively and assigned all 27 obligations to authored steps. The host generated TeX from this plan. The optional TeX projection does not display the new hint. The compact JSON preserves it. No PDF build or unrestricted tactic support is claimed.

## Reproduction on a configured host

The test used Lean 4.35.0-rc2 with Mathlib revision `065356127b1dc0016f66b7283ce0ce2c4055aa55`. The host must supply LeanHumanProofs, its renderer, LeanPrint with the Mathlib profile, and compatible compiled Declarative and Verso modules. These dependencies are external. Set `RENDERER` to the directory containing the host's `Extract.lean` and `render.py`. Use the host's configured Lean search path for those modules and HumanProof. Run from this directory in a writable test workspace.

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
export LEAN_SYSROOT="$(lean --print-prefix)"
export PATH="$LEAN_SYSROOT/bin:$PATH"
mkdir -p build-surface
lean -o build-surface/ProseHint.olean ProseHint.lean
export LEAN_PATH="$PWD/build-surface:$LEAN_PATH"
python3 -B bolzano_surface.py "$RENDERER" Bolzano.lean build-surface/Bolzano.surface.json \
  --tex build-surface/Bolzano.tex
cmp Bolzano.surface.json build-surface/Bolzano.surface.json
```

The Python adapter runs `lean --run "$RENDERER/Extract.lean" Named.lean Named.json --outline` in the configured environment with temporary input and output paths. The optional `--evidence Named.json` flag skips extraction and checks the named source bytes against an existing host export. The source check detects stale input. It cannot authenticate an arbitrary third-party export.
