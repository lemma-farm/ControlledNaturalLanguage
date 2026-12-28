# Controlled Natural Language

[Browse the 50 selections](https://lemma-farm.github.io/ControlledNaturalLanguage/) · [Read the Controlled English specification](https://lemma-farm.github.io/ControlledNaturalLanguage/controlled-english.html)

This project studies how mathematical proof writing can be annotated and expressed in controlled English. Try [choosing a zero in the intermediate value theorem](https://lemma-farm.github.io/ControlledNaturalLanguage/#U03.05) or [a uniform limit in Picard’s theorem](https://lemma-farm.github.io/ControlledNaturalLanguage/#U08.46). Both examples preserve Jiří Lebl’s proof wording with retypeset mathematics. [The irrationality of √2](https://lemma-farm.github.io/ControlledNaturalLanguage/#U01) is an independently written third pilot.

[Inspect the tested Lean examples and open goals](experiments/README.md)

## Source coverage

The [all-author inventory](https://lemma-farm.github.io/ControlledNaturalLanguage/grammar/) and [recovery study](https://lemma-farm.github.io/ControlledNaturalLanguage/grammar/recovery.html) use all 50 source records. Their public data contains locators and classifications. The private edition also includes the source readings and page images.

**11 of 50 public selections have aligned author wording.** These are U03, U06, U07, U08, U10, U14, U15, U16, U18, R09, R11. The other 39 records are editorial fallbacks. The [edition manifest](sources.json) gives the physical PDF pages, SHA-256 digest and reuse note for every selection. The [per-record audit](SOURCES.md) separates local preparation from public coverage. The reader keeps displaced versions under **Archived fallback**.

A dotted underline identifies a draft that the parser does not accept. Open the atom to see the diagnostic. U03 and U08 have trees for both entire readings, including mathematical expressions. Contextual holes, unknown types and open obligations remain explicit. A source transcription and a syntax tree are separate results.

## Read the collection

Search titles, authors, statements, source locations and annotation prompts. Filter by level, page count or subject. Page counts include supporting arguments. The PDF button opens the linked edition at the selected passage. Its physical PDF page may differ from the printed page number.

Each pane has its own representation menu. Hover a sentence to follow its counterpart. Choose **Show atoms** to inspect the proposed operations within the prose. Click to keep a selection, use the arrows to move, or link directly to an address such as `#U03.05`. The two panes follow corresponding clauses when text wraps differently. **Definitions** opens a single layer of vocabulary for the current document and preserves both pane settings.

The collection covers 18 undergraduate passages, 16 graduate passages and 16 research passages. For empirical claims about an author's phrasing, consult the source text or original PDF. Reconstructions study the mathematics and cannot establish how the original author wrote it. **Source & tags** identifies provenance, prerequisites and annotation targets. G14 explicitly marks an omitted argument. R07 tests a reading of the printed size hypothesis and states the variant proved here.

## Four text readings and Human Lean

Both menus include **Human Lean**. Try [Bolzano](https://lemma-farm.github.io/ControlledNaturalLanguage/?left=cnl&right=lean#U03.03) or [the Picard calculation](https://lemma-farm.github.io/ControlledNaturalLanguage/?left=cnl&right=lean#U08.56). The [alignment audit](https://lemma-farm.github.io/ControlledNaturalLanguage/roundtrip.html#U03.03) shows independent Lean-first wording and native open goals. [Reproduce the checks](experiments/roundtrip.md).

Each pane offers Natural language, Controlled English, Expanded natural language and Expanded controlled English. The first pair is the default. Try [the two expanded readings](https://lemma-farm.github.io/ControlledNaturalLanguage/?left=expanded&right=expandedCnl#U03.X03), or [a base and expanded comparison](https://lemma-farm.github.io/ControlledNaturalLanguage/?left=text&right=expandedCnl#U03.X05). The view keys are `text`, `cnl`, `expanded` and `expandedCnl`.

Green prose marks added reasoning. Each insertion has a stable X-prefixed address and points to the exact base step it follows. Hover an insertion to see its match in an expanded pane or its anchor in a base pane. The inspector links both ways. An insertion permalink opens the extra detail automatically. Erasure drops only insertions, leaving every original statement, paragraph, hint and proof address in place.

## Scope

All documents have proposed atom boundaries and operation labels. They remain open to revision. Every proof has a manually prepared controlled-English reading and parallel editorial expansions. These are working interpretations, with no machine certification. The vocabulary distinguishes linked declarations from local, uncompiled definitions and unavailable matches.

The [specification](controlled-english.html) describes a first language fragment, including typed references, optional search hints and proof obligations. The [implemented grammar](parser/grammar.md) recognizes a subset of the controlled clauses. Select a clause and open the parser button to inspect the operation tree, scope, typed arguments, contextual holes, hint spans or first unsupported location. The reader runs no tactics and verifies no proofs.

Run `node tests/coverage.cjs` to repeat both syntax passes and compare the results with the [saved measurements](parser/coverage.json). Use `--write` after a grammar or corpus change. Run the independent structural checks with `node tests/math.cjs`, `node tests/english.cjs` and `node tests/domain.cjs`. The internal representation and future translation pipeline remain open.

## Edit and check

Serve the repository root with `python3 -m http.server 4173 --bind 127.0.0.1`. Open [the local reader](http://127.0.0.1:4173/). No bundler or remote math service is needed. Run `node tests/validate.cjs` to validate coverage, IDs, page counts, hint spans, four-way alignment and KaTeX expressions.

- [catalog.json](catalog.json) records titles, document IDs, topic, source edition, boundaries, statement and annotation focus.
- Each file in [proofs](proofs/) contains a provenance kind, credit, imported results and ordered steps. Never renumber existing IDs when adding an operation. Use new IDs and keep display order in the array. Each step has an ID, an operation and text. The statementSteps array holds theorem clauses with T-prefixed IDs. An optional theoremName is shared by the heading views. Optional expansion notes are separate from aligned CNL. Optional fields include sentence, paragraph, cnl and hint. The hint field records an exact substring and its source field. It supplies no evidence.
- The `insertions` array holds paired editorial sentences with `id`, `after`, `op`, `text` and `cnl`. Items at the same anchor follow array order. The shared [projection code](alignment.js) controls which records are visible.
- Each file in [definitions](definitions/) lists direct vocabulary with a meaning, parameterized phrase or role-specific forms, and optional Lean text or reference. [vocabulary.json](vocabulary.json) holds shared type and binder forms.
- Use dollar signs for inline math and double dollar signs for display math. Escape TeX backslashes in JSON. No raw HTML is needed.

For the optional browser smoke test, make Playwright and its Chromium browser available, start the server, then run `node tests/browser.cjs`. Its first argument can override the default local URL.

## Local source access

Choose **Check edition** to view the source PDF directly or open an exact local copy in your browser. The file stays local and its hash must match. Embedding depends on the publisher and browser. For local facsimiles run `python3 scripts/prepare.py --download` with Poppler and curl installed, then serve on loopback and open [private mode](http://127.0.0.1:4173/?local=1#U01). The script checks each edition, renders the selected pages and keeps text extraction separate from the page images. A changed edition stops the import. The cache is ignored by Git. Private aligned texts are present only on the prepared machine. The optional `--aligned DIRECTORY` argument imports previously reviewed JSON, notes and figures. The public download alone gives page images, without the private annotations.

Use `node tests/sources.cjs --local` for the local reading checks and local syntax counts. Use `node tests/calc.cjs` and `node tests/hints.cjs` for inferred facts, open edge goals, structured hints and erasure. The [calculation specification](controlled-english.html#calculations) describes the semantics. No Lean process runs in the reader.

## Local source access

Choose **Check edition** to view the source PDF directly or open an exact local copy in your browser. The file stays local and its hash must match. Embedding depends on the publisher and browser. For local facsimiles run `python3 scripts/prepare.py --download` with Poppler and curl installed, then serve on loopback and open [private mode](http://127.0.0.1:4173/?local=1#U01). The script checks each edition, renders the selected pages and keeps text extraction separate from the page images. A changed edition stops the import. The cache is ignored by Git. Private aligned texts are present only on the prepared machine. The optional `--aligned DIRECTORY` argument imports previously reviewed JSON, notes and figures. The public download alone gives page images, without the private annotations.

Use `node tests/sources.cjs --local` for the local reading checks and local syntax counts. Use `node tests/calc.cjs` and `node tests/hints.cjs` for inferred facts, open edge goals, structured hints and erasure. The [calculation specification](controlled-english.html#calculations) describes the semantics. No Lean process runs in the reader.

## Attribution

Jiří Lebl’s [Basic Analysis I](https://www.jirka.org/ra/realanal.pdf) and [II](https://www.jirka.org/ra/realanal2.pdf) use [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). Lehman, Leighton and Meyer’s [Mathematics for Computer Science](https://courses.csail.mit.edu/6.042/spring18/mcs.pdf) uses [CC BY-SA 3.0](https://creativecommons.org/licenses/by-sa/3.0/). Jeff Erickson’s [Algorithms](https://jeffe.cs.illinois.edu/teaching/algorithms/book/Algorithms-JeffE.pdf) and Justin Gilmer’s [paper](https://arxiv.org/abs/2211.09055v2) use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Anup Rao’s [Coding for Sunflowers](https://doi.org/10.19086/da.11887) uses [CC BY 3.0](https://creativecommons.org/licenses/by/3.0/). Individual records identify changes. Source-specific licenses apply to the respective transcriptions, diagrams and adaptations.

The reader bundles [KaTeX](https://katex.org/) 0.19.4 and its WOFF2 fonts under the [MIT license](vendor/KaTeX-LICENSE.txt). Mathlib references link to the upstream declarations or documentation, and their short excerpts are credited to the [Mathlib contributors](https://github.com/leanprover-community/mathlib4) under [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/master/LICENSE).
