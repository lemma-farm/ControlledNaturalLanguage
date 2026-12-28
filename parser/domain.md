# Domain grammar

The English parser calls `ProofDomain.parse(tokens, api)` for a single clause. Every recognized production consumes a full token slice. The extension either returns a typed syntax tree, returns null for unrecognized English, or reports an invalid mathematical role at its source offset. It never uses the corpus ID or manually assigned operation. The shared mathematical parser interprets every formula in a content slot.

## Productive families

In these examples, lower-case metavariables stand for mathematical token slots. `P` and `Q` stand for recursively parsed propositions, and `op` denotes another operation. The tables in domain.js contain the complete closed inventories of nouns, properties, relations and method names.

~~~text
op ::= Assume [for contradiction] [that] P | Suppose [that] P
     | Since P, op | From P deduce Q | If P, then op | When P, op
     | For each binder, op | Choose binder such that P
     | Use [strong] induction [on t] | Conclude by induction that P
     | Apply method [to t] to obtain P | method gives P
     | Define equation | Define indexed-name inductively
     | Substitute equation to obtain expression
     | Clear the denominator [and square] to obtain equation
     | Divide t by u to get equation with P
     | Write equation with relatively prime positive integers m and n
     | To show that P | Conclude that P | P
P  ::= formula | t is property | t relation u | t maps S to T
     | t is at least u and at most v | t converges [uniformly] to u [on S]
     | P and Q | P or Q | P whenever Q | P for every binder
~~~

For example, “For each integer $k$ choose $z$ such that $z>k$ and $z<k+2$.” yields a universal binder containing a witness choice whose property is a conjunction. “Since $c<1$, $u_n$ is uniformly Cauchy.” records a premise and a separate assertion. The parser does not claim that either inference is valid.

## Roles and context

An assignment needs an equation with a named target and distinct formal parameters. A witness binder needs a name, a declaration or a constraint on a variable. A term cannot supply a proposition or vice versa. Known scalar, function and set types are checked for the roles that require them. Unknown term types can remain unresolved. The dedicated binders extension manages publication of names on its own successful paths. Domain-only binders record local syntax and do not establish persistent proof state.

The shared parser separates prefix hints. Recognized suffixes and citations retain advisory spans. A calculation beginning with an equality or inequality keeps the immediately preceding mathematical expression with its atom index. Without that context it gets an explicit typed hole. Unresolved referents such as “their interiors” are also contextual. A failed parse is unsupported and supplies no fallback proposition. This is a finite grammar for experiments, not a proof checker or a translation to Lean.

Run `node tests/domain.cjs` to test varied names, nesting, malformed inputs, slot types, contextual holes and hint erasure. The tests reuse the production tokenizer and mathematical parser.


## Explanatory writing

A lexical slot grammar distinguishes plans and hopes from assertions. It parses numbered equation references, orientation of equation sides, approximation goals, named iteration methods, convergence restrictions, integral evaluations, changes of variables and factor signs. A method such as “We try to …” creates an explanation, with the intended operation as a child. It does not assert the success of the method. Contextual arguments such as “the integrand” retain a grammatical role and source span.

The end-to-end checks run both controlled projections of U08. They check that every math token has a parsed mathematical descendant, that each authored advisory span is present, and that display continuations carry their operator span and preceding expression. These checks cover syntax, not the mathematical validity of the arguments.
