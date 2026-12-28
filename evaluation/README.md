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
