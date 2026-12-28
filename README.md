# Controlled Natural Language

[Browse the 50 selections](https://lemma-farm.github.io/ControlledNaturalLanguage/) · [Read the Controlled English specification](https://lemma-farm.github.io/ControlledNaturalLanguage/controlled-english.html)

This project studies how mathematical proof writing can be annotated and expressed in controlled English. Try [choosing a zero in the intermediate value theorem](https://lemma-farm.github.io/ControlledNaturalLanguage/#U03.05) or [a uniform limit in Picard’s theorem](https://lemma-farm.github.io/ControlledNaturalLanguage/#U08.46). Both examples preserve Jiří Lebl’s proof wording with retypeset mathematics. [The irrationality of √2](https://lemma-farm.github.io/ControlledNaturalLanguage/#U01) is an independently written third pilot.

## Source coverage

**2 of 50 selected passages have aligned author wording.** U03 and U08 are the two transcriptions. The other 48 four-view sets are editorial fallbacks, kept in a separate group in the reader. A PDF link, a reconstructed proof and a successful parse each count for zero additional transcriptions. The target is a checked statement and proof span for every selection, including its supporting results.

## Read the collection

Search titles, authors, statements, source locations and annotation prompts. Filter by level, page count or subject. Page counts include supporting arguments. The PDF button opens the linked edition at the selected passage. Its physical PDF page may differ from the printed page number.

Each pane has its own representation menu. Hover a sentence to follow its counterpart. Choose **Show atoms** to inspect the proposed operations within the prose. Click to keep a selection, use the arrows to move, or link directly to an address such as `#U03.05`. The two panes follow corresponding clauses when text wraps differently. **Definitions** opens a single layer of vocabulary for the current document and preserves both pane settings.

The collection covers 18 undergraduate passages, 16 graduate passages and 16 research passages. It contains two retypeset source proofs, four credited adaptations, 43 independent reconstructions and one independent sketch. For empirical claims about an author's phrasing, consult the source text or original PDF. Reconstructions study the mathematics and cannot establish how the original author wrote it. **Source & tags** identifies provenance, prerequisites and annotation targets. G14 explicitly marks an omitted argument. R07 tests a reading of the printed size hypothesis and states the variant proved here.

## Four readings per record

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

## Attribution

U03 and U08 retypeset and annotate proofs from Jiří Lebl, [Basic Analysis I, v6.3](https://www.jirka.org/ra/realanal.pdf), © 2009–2026. U10 adapts his [Basic Analysis II](https://www.jirka.org/ra/realanal2.pdf). These materials and adaptations use [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). U06 and U07 adapt Lehman, Leighton and Meyer, [Mathematics for Computer Science](https://courses.csail.mit.edu/6.042/spring18/mcs.pdf), under [CC BY-SA 3.0](https://creativecommons.org/licenses/by-sa/3.0/). R09 adapts Anup Rao, [Coding for Sunflowers](https://doi.org/10.19086/da.11887), under [CC BY 3.0](https://creativecommons.org/licenses/by/3.0/). Individual records identify changes. Linked books and papers retain their own terms.

The reader bundles [KaTeX](https://katex.org/) 0.19.4 and its WOFF2 fonts under the [MIT license](vendor/KaTeX-LICENSE.txt). Mathlib references link to the upstream declarations or documentation, and their short excerpts are credited to the [Mathlib contributors](https://github.com/leanprover-community/mathlib4) under [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/master/LICENSE).
