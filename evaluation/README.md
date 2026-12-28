# Prospective translation evaluation

The fixed [manifest](split.json) was supplied by the coordinator. Run `node evaluation/freeze.cjs` to verify the continuous 32-bit LCG and descending stratified Fisher–Yates shuffle. The baseline revision is `6da3b5b904b7b58bf16415389ea01afaa28811d9`.

The team had inspected all 50 sources and their parser results before randomization. U03 and U08 had dedicated experiments. These exposures preclude a claim of historically unseen data. All baseline work is retained. The prospective protocol separates new work by document and freezes code before each new fold is opened.

Build on the 17 development items. Record the initial validation results on the next 17 before improving the mapping. Freeze the resulting version before a single first test on the last 16. Keep that score unchanged and report subsequent repairs separately. Text alignment, translation, Lean elaboration with open obligations, compilation of the gap-registering build and proof completion are separate outcomes. No result from earlier pilots counts as a new measured result.

## Reproduction

Read the [scoring protocol](protocol.md), [authoring grammar](authoring.md) and [Lean build instructions](lean/README.md). The web report is [here](https://lemma-farm.github.io/ControlledNaturalLanguage/evaluation/). To run a self-contained example at the project root, use Node.js.

```sh
node evaluation/freeze.cjs
node evaluation/test.cjs
node evaluation/language.cjs evaluation/example.cnl
```

The parser reads only the text of the controlled document. The emitter receives a typed syntax tree. A sentence may state a target, fix variables, introduce hypotheses or name definitions. Universal quantification, existential quantification and conditionals are recursive. Inside a scoped claim the next steps address that claim, and the final conclusion is a request to discharge the goal. The formula sublanguage uses Lean notation. Its syntax and types receive their definitive checks in Lean. In particular, changing a number, term, variable or relation changes the generated code. Unknown operations fail explicitly.

For local source editions, `node evaluation/build.cjs U01` joins the manually annotated controlled clauses to their existing locations, renders two standalone controlled documents, reparses each one and checks that compilation is unchanged. The generator produces corresponding Lean and JSON maps under the ignored `.local/runs/development/U01` folder. The standalone command `node evaluation/language.cjs .local/runs/development/U01/base.cnl` reproduces the base output without access to any author record, address or previous output.

The private reader uses `node evaluation/pack.cjs U01` to prepare an offline edition. It displays the typed reading alongside the editorial CNL when Human Lean is paired with a controlled reading. Pick the expanded reading to include the insertions. The underlying sources and the two independently generated programs stay separate.

## Mathematical review

The recorded obligations include disputed claims in the source. In R07, over the field of seven elements, the map sending (x,y,z) to (x,y+z) is surjective. Take the first set to be {0} and the remaining two to be {0,1,2,3,4}. Their minimum and maximum sizes sum to 6. The kernel support consists of the last two coordinates. The image has 7 distinct elements, while the proposed lower bound gives 25 − 16 = 9. Run `node evaluation/check-counterexample.cjs` to enumerate the 25 inputs and the kernel. The source assertion is retained as a disputed goal. The expansion identifies the issue when restricting the global size condition to the support.

## Exact source and presentation

[Open the translator](https://lemma-farm.github.io/ControlledNaturalLanguage/evaluation/translate.html) or select **Executable CNL** or **Expanded executable CNL** in the reader. Both panes support the complete document. Select **Human Lean** opposite it. **Save .cnl** writes exactly the visible source with its terminal newline. **Copy** includes all setup lines. **Recompile** parses those characters and compares the output with the recorded Lean bytes. It runs JavaScript in the browser. Actual Lean checking is a separate build.

**Typeset** is a presentation of that same syntax tree. The renderer uses KaTeX for supported mathematical expressions and keeps other terms in their source notation. Hover to inspect an original sentence. **Show source** restores the original text. Download and recompile always use the source. **Editorial English** is the earlier reading and has its own parser and scores. The author text is separate again.

The [rules](translate.html#guide) cover typed binders, propositions, implications, existential witnesses, definitions, conditional branches and nested subproofs. A named assertion can be cited by later mathematical expressions. Imported results that still require proof are stated as obligations. A prose explanation emits one inert literal. A title has no proof command. A true continuation shares its parent's output. A scope ending changes indentation without generating a command. An omitted terminal conclusion is supplied by the grammar. None of these operations looks up the author, example number or an expected answer. The compiler does not reconstruct the original prose from Lean.

## Results and provenance

The original-text track produced zero full pairs on each fold. The validation run generated both U03 programs, one with all operations emitted. The held-out automatic run generated zero of 32 programs. The typed track began with independently authored terms and binders. On the first test, all 32 typed inputs generated Lean and 18 readings in nine pairs passed both checks. The unchanged nine are U08, U02, G15, G03, G06, R11, R03, R10 and R05. Their original evidence is retained by digest. Duplicate reruns are unnecessary for credit.

| Repaired document | First error or rejection | Change to the typed input |
| --- | --- | --- |
| U11 | String literal in data outside the input gate | Preserve the text as Unicode scalar values and map them to characters. |
| U12 | Missing finite enumeration of a set of orbits | Convert using the explicit finiteness proof. |
| U14 | Undecidable membership test | Compute the predecessor first, then test membership in the original side. |
| U16 | Natural pair compared with integer pair | Coerce both coordinates. |
| G11 | Ambiguous ambient measurable space | Specify the ambient instances of the conditional expectations and probabilities. |
| G13 | Product in a possibly noncommutative group and a range instance | Specify ordering, commutation obligations and the underlying function range. |
| R14 | Unfinished sufficiency blocks | Write reduction implications and a scoped even-number argument. |

Frozen revisions are recorded in [freeze-validation.json](freeze-validation.json) and [freeze-test.json](freeze-test.json). The original test score is at commit `dc97c32`. The first typed score is at `269fe34`. The [final comparison](results/test-repaired.json) identifies identical first submissions separately. The [complete audit](results/verified.json) counts 100 checked readings with 8,875 residual goals and no closed proofs. There are 51 recorded modeling caveats across 22 documents. Formal adequacy still requires mathematical review. A checked program can faithfully record a false claim.

## Repeat the checks

These are the sequence commands used at the time of measurement. The freeze and first-score commands refuse to overwrite the archived outputs. Use the recorded revisions and a fresh authorized checkout to reproduce the historical stages. Source and annotation inputs for protected works are private.

~~~sh
node evaluation/freeze.cjs
node evaluation/original.cjs development
node evaluation/audit.cjs development
node evaluation/freeze-stage.cjs validation
node evaluation/original.cjs validation
node evaluation/audit.cjs validation
node evaluation/freeze-stage.cjs test
node evaluation/original.cjs test
node evaluation/blind.cjs U02 G03
# Likewise once for each remaining sealed submission.
node evaluation/collect.cjs test-first
~~~

For an authorized local copy, regenerate the final programs and run the offline consistency checks from the repository root. Consult [the local reader guide](../scripts/private-reader.md) to start the loopback server first. Browser checks require Playwright and its Chromium binary. The local verification script reads the saved remote logs. It does not invoke Lean.

~~~sh
node evaluation/test.cjs
node evaluation/bundle.cjs --check
node evaluation/check-counterexample.cjs
for stage in development validation test-repaired; do
  group=${stage%-repaired}
  ids=$(node -p "require('./evaluation/split.json').$group.join(' ')")
  node evaluation/build.cjs --stage="$stage" $ids
  node evaluation/pack.cjs --stage="$stage" $ids
  node evaluation/check-displayed.cjs --stage="$stage" --json
  node evaluation/check-displayed.cjs --stage="$stage" --url=http://127.0.0.1:4187/ --local --json
done
node evaluation/finalize.cjs
node evaluation/verify.cjs
~~~

The [ordinary](lean/README.md) and [cached](lean/fast/README.md) build instructions describe the pinned remote environment. The actual corpus command below runs in the authorized HumanProof package. Set `D` to a new run directory containing the generated files in one subdirectory per example and `runner` to the freshly built directory containing the cached GapCheck module and runner. A batch size of one checks each file in its own Lean process. The development, validation and repair runs also used groups of two with fresh command state. First typed tests used one. Infrastructure failures were retried on identical program bytes.

~~~sh
lake env python3 "$runner/run.py" --timeout 1500 --batch-size 1 --output "$D/reports" "$D"/*/*.lean
~~~

Every credited record gives the run and directory under the private checks folder. The report retains the original target, local context, origin, source range and ordered display for every goal. The companion adds one import and replaces the theorem header with the recording command. It makes no declaration from an open proof. The public editions include a compact goal list and the exact companion source. The raw private logs stay with the authorized sources.

### Private evidence index

Run `node evaluation/local-index.cjs` after verification to regenerate the private navigation page at `.local/Verification.html`. It links both standalone source files, exact drafts, companion programs, raw diagnostics, goal reports and source spans for all 50 local records. The generator checks the local link targets before writing the page. Only the generator belongs in version control.

The [display audit](check-displayed.cjs) reads the DOM and captures real browser downloads. Each reading is tested with the controlled source on both the left and the right. It verifies all source owners, including split and shared ranges. It checks every typeset line against the original before returning to the exact source. The offline and loopback results must have identical document digests. The [verification script](verify.cjs) joins those results to the remote evidence by SHA-256 and compares ordered native goal displays with the companion reports.
