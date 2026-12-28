# The Picard calculation in HumanProof

[Picard.lean](Picard.lean) is a generated, unfinished Lean draft of the five equalities in [U08](../../proofs/U08.json), clauses 54–57. Each endpoint contains the actual analytic expression. The tested run reached **24 open goals** with automation disabled. These comprise 18 conditions, five links and the final conclusion. Both the original and a changed-index control exited with code 1. The sole Lean error in each was `unsolved goals`. Neither run established a theorem.

[Picard.lean.json](Picard.lean.json) records the source clauses, structured hints, six terms, side conditions and binder scopes. [checked.json](checked.json) contains the actual Lean goal targets and labels, dependency commits and SHA-256 digests for both drafts. Proof contexts and machine paths are omitted.

## Reproduce the translation

Run these commands from the repository root with Node.js 20 or later. No Lean installation is needed for this part.

```sh
node experiments/picard/analytic.cjs proofs/U08.json definitions/U08.json experiments/picard/context.json experiments/picard/Picard.lean
node experiments/picard/test-analytic.cjs
```

The first command writes the draft and its JSON trace. The test compares the checked-in draft against fresh output and the recorded hashes. It independently changes the index shift, renames the index, changes the lower endpoint, renumbers every clause and removes both hints. It rejects unbound or mistyped variables, binder collisions, incompatible relations, unsupported limits and malformed expressions. The parser used in the remote run came from the commit in `checked.json`. Grammar 0.2.0 reproduced the same draft and trace byte for byte.

## Recheck in Lean

Use a separate, authorized checkout of LeanHumanProofs with its pinned Mathlib and the HumanProof library already built. The recorded environment used Lean 4.35.0-rc2. Set `HUMANPROOF_LEAN` to the absolute path of that checkout’s `lean` directory. From the public repository root, run the following in a shell without automatic exit on the first error.

```sh
trial=$(mktemp -d)
node experiments/picard/test-analytic.cjs "$trial/PicardShift.lean"
cp experiments/picard/Picard.lean "$trial/Picard.lean"
for draft in Picard PicardShift; do
  status=0
  (cd "$HUMANPROOF_LEAN" && lake env lean "$trial/$draft.lean") >"$trial/$draft.log" 2>&1 || status=$?
  printf '%s exit=%s\n' "$draft" "$status"
  grep -E 'error:|^case obligation\.' "$trial/$draft.log"
done
```

Inspect the goal targets against `checked.json`. The two links involving the shifted iterate and the pointwise recurrence should change from `n + 1` to `n + 2`. This intentionally altered sequence tests the translation. No analytic validity is asserted for the edit. The repository includes no private library source.

## What the visitor supplies

The adapter reads the expanded controlled clauses through the public parser. It selects a unique calculation containing both an integral and a limit, follows adjacent endpoints and visits the expression trees. Clauses outside that calculation supply parser context only. Each candidate expression is checked against the explicit [context](context.json). The visitor does not use proof IDs to construct Lean terms. The two optional hints resolve to a continuity reference and a candidate uniform-convergence method. Removing them and reparsing produces identical obligations and Lean text.

The adapter specializes the real-valued Picard setting. Its signature and side-condition rules are modeling choices. The source supplies two local hypotheses used in the draft.

* U08.T04 gives continuity on the rectangle `I ×ˢ J`.
* U08.52 restricts `x` to `[-h,h]`.

The earlier normalization in U08.08 explains the lower bound zero. The variable `u : ℕ → ℝ → ℝ` denotes the family written as `f_n`. The unindexed `f` is the proposed limit. The visitor checks the separate scopes of the real integration variable and the natural sequence index, including `u (n + 1) x`. It represents the two-argument field as a function on real pairs. Functions are total for Lean, with domain and range restrictions expressed as explicit obligations. The sets `I` and `J` are parameters. This fragment omits the surrounding boundedness, Lipschitz and interval-construction arguments.

The oriented integral uses Mathlib’s `intervalIntegral` with volume measure. The set `Set.uIcc 0 x` specifies the segment for either sign of `x`. Each sequential limit is written with `limUnder atTop`. Because this operator returns a value even without convergence, separate `Tendsto` obligations require convergence to the displayed values. Integrability, uniform convergence, rectangle membership and the pointwise recurrence also remain open. The recurrence is one sufficient justification of the link between adjacent limits. No citation or implicit analytic condition is made a hypothesis.

The conclusion is the displayed chain’s endpoint equality. This test covers a local step in the existence argument. Construction of the iterates, their convergence proofs and the full existence and uniqueness theorem remain outside the translation.

## Read the formulas from LeanPrint

[reading.json](reading.json) lists an explicit “Show that” obligation for each analytic condition, equality link and final conclusion. Each link carries its Lean goal and left, operator and right source spans. The two uses of clause 57 have separate operator positions. The optional hint records remain separate from the claims.

```sh
node experiments/picard/project.cjs --check
```

Without `--check`, the script regenerates the reading from the [recorded mathematical output](leanprint.json). It verifies the trace hash, the six endpoints, all five equalities, the 18 condition labels and strict KaTeX rendering. It obtains source locations by replaying the controlled clauses. The source TeX is available for comparison and supplies no rendered formula.

The remote printer run elaborated definitions of the six terms, the five equalities and the 18 analytic conditions, then displayed their Lean expressions with the LeanPrint Mathlib profile. The stock printer used raw Lean in 18 of 29 rows. Two experiment-local display rules handled `Filter.limUnder` and `Set.MapsTo`. All 29 extended outputs passed strict KaTeX. The operator name `limUnder` and the family name `u` remain visible. These are rendered obligations, with a fixed English sentence frame. The Node command replays the recorded outputs. It does not rerun LeanPrint, recover the original prose or certify a round trip through the parser.

## Check the native HumanProof outline

[outline.json](outline.json) records an independent run of the LeanHumanProofs outline renderer. For display only, the anonymous example was named `picard` and an import supplied the two local display rules. The stock structured renderer had refused a fallback for the quantified `Set.MapsTo` condition. The modified display copy preserved every proof line. Source line numbers in the public record refer to the unmodified [draft](Picard.lean).

The remote run used `Extract.lean --outline --structured`, followed by `render.py` with `make_plan(..., allow_outlines=True)` and `render_tex`. It returned 18 assertions, a five-row calculation and a conclusion. The normalized record includes all 24 open targets. The declaration is flagged as an outline with `sorryAx` because extraction permits deferred goals. The authored draft contains no explicit admissions. TeX was generated, and no PDF was built.

The `project.cjs --check` command compares all 24 target formulas against the independently evaluated LeanPrint expressions and checks the corresponding original lines. It also checks the source hash, status and obligation order. Re-running native extraction requires the private renderer and compatible printer builds. These dependencies and their sources are excluded here.
