# What gets counted

The frozen split uses whole documents. Both the base and expanded reading must pass for a document to pass. The author record is the source of the alignment. Editorial expansions appear only in the expanded input. The baseline had already been exposed to all sources, so the scores measure subsequent changes on fixed folds.

There are two distinct input tracks.

1. **Existing controlled text.** Use the exact pre-split controlled reading with its original vocabulary. Count complete clause parses, full-program generation and any deferred omissions separately. No curated mathematical annotations enter this track. A single missing operation prevents complete automatic coverage.
2. **Typed controlled text.** A person or an agent translates the mathematics into explicit terms and binders, under the same atom locators. The resulting self-contained CNL document is an input to the compiler. This is a new authored reading. It is not evidence that the earlier English can be translated unaided. No theorem ID, atom index, expected Lean, proof-specific solver or phrase table is available to the compiler.

Freeze the compiler before opening the next fold. Record the original-text score on that fold before repairing it. The typed track uses the same fixed grammar, with separately identified authoring and repair steps. Retain the first held-out score even when a later repair succeeds. All post-test work is labeled as remediation.

A successful native draft has no errors other than deferred goals. A separate command elaborates the same argument in a temporary state, records the goals, checks their ordered displays against the native run and registers no theorem for the incomplete proof. Count this as a successful compilation only when the companion has no errors and agrees with the native result. Count a completed proof only if the unmodified theorem also checks without obligations. A type-correct proposition can be wrong or model the wrong mathematics. Model caveats and source errors require human review.

The public tables contain counts and digests. Source text and the joined readers for rights-restricted works stay in the local bundle. The local bundle also contains controlled input files, generated programs, spans and full logs.

## Stage records

The validation input audit at the initial freeze is the original-text score. The typed validation editions are subsequent attempts with more explicit mathematical information. The original development input hashes are retained in development-v1-inputs.json. Further work on the geometric models in G08 and G09 is identified by the later development-inputs.json hashes.

The test first measures untouched original CNL once. The second test track accepts one independently authored typed edition per held-out source, with the compiler frozen. Store these submissions before running the compiler on them. Keep parse, generation, native elaboration, and successful companion results, including unsuccessful first attempts. A failed infrastructure check may be repeated on identical bytes. Any change to the typed input or compiler after that first measurement belongs to a separately labeled repair run.

## Mapping changes during validation

The initial map is the revision named by freeze-validation.json. The validation revision adds a conditional subproof with a locally bound premise. It also distinguishes a named proposition introduced with a colon from the list constructor written with two colons. The source gate accepts the set difference operator in a term. The reporting harness hashes the original bytes even for a rejected file. The fast goal recorder shares repeated local displays while retaining the ordered equality check against ordinary Lean output.

A first typed test submission is sealed as a whole document before either reading is generated. The first test uses separate processes for each draft and companion. Lost processes have no mathematical score and may be retried on identical inputs. Rejected inputs and genuine Lean errors count as failed submissions.
