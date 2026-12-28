# Controlled English parser

The English parser accepts one authored fragment per call. It consumes strings and linguistic context. It has no access to the corpus ID or the editor’s operation label. It returns a syntax tree and a new context, or throws an error with a code, an offset and a diagnostic. Input context is never modified.

```js
const English = require('./english.js')
let {context} = English.parse('Let $f\\colon [a,b]\\to\\mathbb R$')
;({context} = English.parse('be a continuous function.', context))
const {ast} = English.parse('If $f(a)<f(b)$, then $a<b$.', context)
console.log(ast.kind) // Implies
```

The example shows the logical shape of a sentence. Successful parsing does not establish that the implication holds. A parsed assertion still requires evidence.

## Lexical conventions

`ProofEnglish.lex(text)` emits word, punctuation and math tokens. Words are normalized to NFC and matched case-insensitively. A period between digits belongs to a number. Dollar-delimited expressions use one or two dollars and are parsed by `ProofMath.parse`. Tokens preserve their original UTF-16 offsets. All ranges are half-open and refer to the current fragment. For math, the token includes its delimiters and the inner expression starts at `inner`.

## Core productions

The sketch describes the principal constructions. Quoted words are literals. Uppercase names denote grammatical categories. Some productions span multiple calls, marked here by a vertical double bar. The lexical inventories and exact accepted alternatives live in the parser modules.

```ebnf
Clause      = Binder | Assumption | Goal | Branch | Implication | Definition
            | Inference | Choice | Conclusion | Commentary
Binder      = ("Let" | "Fix") Declaration
            | "Let" Name "be" NumberType
            | "Let" Declaration || "be a continuous function"
Assumption  = ("Suppose" | "Assume") ["that"] Prop
            | "Assume for contradiction that" Prop
            | "Suppose" Member || "satisfies either" Prop || "or" Prop
Goal        = ["Then"] "there" ("exists" | "is") ["a" | "an"] Bound
              || "such that" Prop
Branch      = ["Similarly,"] "if" Prop "," || "then define" Assignment
            | ("First" | "Now") "suppose that" Prop
Implication = ["As before,"] "if" Prop "," "then" Prop
Definition  = ("Define" | "Let" | "Put") Assignment
            | "Define" Name "on" Region "by" Equation
Inference   = ["By" Hint ","] ["we have" ["that"]] Prop
            | "Since" Prop "," "we have" Prop
            | "From" Prop "obtain" Prop
Choice      = ["By" Hint [","]] "choose" Member "such that" Prop
            | ["and"] ["we"] "apply" Citation ["to" Function] "to find" Name
Conclusion  = "Conclude that" Prop | "This is a contradiction"
            | "This" Term "is the required witness"
Prop        = Atom ["and" Prop]
Atom        = ["it is false that"] (MathProp | PropName | Predicate | Membership)
Commentary  = ("This" | "The") ResultName "says that" (Prop | Attainment)
Attainment  = FunctionSubject AttainmentVerb Quantity "values" ["between" Bounds]
```

Predicate constructions include continuity on an explicit or contextual domain, parity and sign, registered templates, case quantifiers and coverage of alternatives. Other productions combine premises, cited choices, continuous differences, operations on equalities and case conclusions. The domain and binder extensions use closed lexical categories and their own structural checks. They run only on a miss of the core grammar. Unsupported syntax remains a diagnostic. The parser does not accept a generic English sentence as a proposition.

## Scope and unresolved information

The context stores the visible type environment in `env`, the current blocks in `scope`, and the active continuation in `pending`. A theorem’s existential name is local to the predicate. Sibling cases start from the same saved environment. A conditional assertion produces an implication, without adding its antecedent as an assumption. The grammar recognizes case forms but does not check coverage or the validity of a case split.

Pronouns and licensed omissions produce typed holes. A hole captures its source span, expected type, visible names, scope and possible candidates. A missing slot uses a zero-length span. The compressed instruction to find a witness leaves its property open. A subsequent explicit choice can state a predicate for that provisional name. It does not certify the choice. Unknown variable types may remain in symbolic mathematics. A term of unknown type cannot by itself serve as a proposition.

Hints are advisory spans. A prefix ends at an outer comma or at the choice verb. Parentheses and math tokens protect internal commas. A trailing method on a continuity assertion and a named result in a compressed application also carry advisory spans. The parser does not infer a fact from a lemma name. No resolution or proof search takes place.

## Vocabulary

Supply an array in `context.vocabulary`, or an object whose values are entries. An entry can specify `name`, a `role` and `phrase`, or a `forms` dictionary keyed by grammatical role. Supported template roles include predicate, membership, hypothesis and binder. Each placeholder occupies one math token, a licensed pronoun or a binder name. An optional `slots` dictionary restricts the expected types. Repeated slots must agree. Distinct matching declarations yield an ambiguity diagnostic. A Lean code sample alone does not register grammar.

```json
{"name":"Local support","role":"predicate","phrase":"{f} is supported near {x}.","slots":{"f":"Real → Real","x":"Real"}}
```

Run `node tests/english.cjs` from the repository root for structural, erasure, scoping, ambiguity and rejection checks. This is a working subset of the proposed language. It does not implement full proof elaboration or translate the trees into Lean.
