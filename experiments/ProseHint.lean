import HumanProof

/-! A literal source annotation. It never evaluates or submits the text as a
    proposition, a tactic, or a search argument. Inspect the syntax to read it. -/
namespace HumanProof

scoped syntax (name := proseHint) "Hint " str : tactic

@[tactic proseHint] def elabProseHint : Lean.Elab.Tactic.Tactic := fun _ => pure ()

end HumanProof

-- This tactic alone is intentionally observational.
#allow_unused_tactic! HumanProof.proseHint
