# Development semantic edition v1

Write .local/formal/ID.json. Use the existing author and controlled strings unchanged. A new controlled layer aligns formal sentences to their original **local** IDs (e.g. T01, 01, X01, P01), in the source order supplied by alignment.js. No IDs are visible to the compiler. Attach every meaningful atom. The title N is implicit metadata. A value can be one controlled sentence or an array of sentences. Use ASCII backticks around each Lean *term* inside a controlled sentence. Sentences end with a period. No tactics, holes, by-proofs, declarations, axiom, sorry, placeholders or prewritten Lean lines in a term. Full formulas may include ∀ ∃ → ∧ etc. Make formulas self-contained under the theorem's parameters and previous definitions. Share genuine domain definitions in the prelude. Include mathematical obligations even for references to missing results.

Example shape, with terms in Lean notation:

~~~json
{
 "opens":["Set","MeasureTheory"],
 "scopes":["BigOperators"],
 "prelude":["Define `twice (n : ℕ) : ℕ` as `n + n`."],
 "atoms":{
  "T01":["Fix `(x : ℕ)`.","Assume `(hx : 0 < x)`.","Show `x < twice x`."],
  "E01":"Explain.",
  "01":"Define `z : ℕ` as `twice x`.",
  "02":"Have `z = x + x`.",
  "03":"Have `x < z`.",
  "X01":"Have `∀ w : ℕ, w = x → w < z`.",
  "04":"Conclude."
 },
 "explanations":{"E01":"A reviewed historical aside."},
 "notes":["Scope and modeling caveats."]
}
~~~

- Fix takes a binder or space-separated binder group (parentheses, implicit braces or instance brackets). Assume takes a single named propositional binder. They emit theorem parameters, may appear in prelude or statement, and must be available to both readings. Show takes a proposition. Exactly one Show is required across prelude and atoms. If a target is split across statement atoms, use "Continue." on the adjacent fragments to share the same target or specify "Continue T01." to share an explicitly identified formal atom. Continue means genuine syntactic continuation, never an omitted logical step. Explain. copies the exact author prose into an inert Hint. Only use when explicitly reviewed genuine explanation, never statements, arguments, citations, attempted derivations or insertions. For each Explain add top-level "explanations":{"01":"why it has no mathematical force"}.
- Define in prelude accepts a *definition signature*, optionally with binders, and body term, emits noncomputable def before theorem. Inside body use "Define `z : τ` as `value`." for a local let. No string backticks inside terms. You can group several controlled commands per atom.
- Have emits an open declarative have. "Have `h : P`." labels the fact. "Choose `⟨x, hx⟩` such that `∃ x : ℕ, 0 < x`." emits HumanProof choose. Use "Have `∀ x : ℕ, 0 < x → ...`." for a restricted subargument. Use "Conclude." only when the text literally closes the specified main goal. Otherwise express the actual conclusion as a Have. A final conclude will be added if missing. All prelude arguments must reflect real input data. Intermediate objects must be defined, chosen or bound by explicit quantified propositions. Never put derived claims in assumptions. Do not rely on an insertion to bind anything used in base text.
- A proof can combine theorem(s) into a structured goal or include supporting lemmas as genuinely typed Have commands with local quantification. If semantics remain incomplete report this explicitly in top-level "gaps":["..."]. Treat private source text as local-only, use permitted remote testing environment. No private text or generated Hint payloads to GitHub. No fallback generating repeated goals for every step.
- Generate and test using node evaluation/build.cjs ID (writes .local/runs/development/ID/{base,expanded}.lean). Default imports HumanProof, ProseHint, Mathlib when available. Scope HumanProof. Noncomputable. Use "imports" for additional Mathlib submodules. Open groups per top-level fields. Remote tests only inside your allotted DARPA subdirectory.

## Conditional subproofs

A controlled block may start with `When ` followed by a labeled premise in backticks, a comma and `show` followed by a target in backticks. The compiler emits a claim about the implication and introduces the named hypothesis inside the claim. End the block with `Conclude.` and `End proof.` An insertion on the closing atom stays inside its parent scope. A subsequent branch has its own binders and names.

In the standalone files, `We have` and `We must show` introduce propositions. A proposition can be a math span or a recursive expression with the frames “for every …, …”, “there exists … such that …” and “if …, then …”. A reviewer supplies the mathematical terms. Numeric addresses used for alignment never reach this grammar.
