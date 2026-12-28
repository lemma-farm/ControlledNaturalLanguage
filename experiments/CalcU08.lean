import HumanProof
open scoped HumanProof
set_option humanProof.auto false
-- U08.54–57. Each whole expression is a real parameter. No integral or limit semantics are assumed.
example (t0 t1 t2 t3 t4 t5 u v : ℝ) : u = v := by
  declarative
    calc
      t0 = t1
      t1 = t2
      t2 = t3
      t3 = t4
      t4 = t5
    conclude
