import HumanProof
open Filter MeasureTheory Set Topology
open scoped HumanProof
set_option humanProof.auto false
set_option maxHeartbeats 3200000

-- Continuous field on the declared rectangle and a point in the local interval.
-- Every additional analytic condition below is a pending obligation.
example (I J : Set ℝ) (F : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (u : ℕ → ℝ → ℝ)
    (h x y₀ : ℝ) (cnlField : ContinuousOn F (I ×ˢ J))
    (cnlPoint : x ∈ (Set.Icc (-h) h)) :
    (y₀ + (∫ t in 0..x, (F (t, (f t))))) = (f x) := by
  declarative
    have cnlNeed1 : (Set.Icc (-h) h) ⊆ I
    have cnlNeed2 : Set.MapsTo f (Set.Icc (-h) h) J
    have cnlNeed3 : ∀ cnlk : ℕ, Set.MapsTo (u cnlk) (Set.Icc (-h) h) J
    have cnlNeed4 : TendstoUniformlyOn u f atTop (Set.Icc (-h) h)
    have cnlNeed5 : ∀ t ∈ (Set.uIcc 0 x), (t, (f t)) ∈ I ×ˢ J
    have cnlNeed6 : (Set.uIcc 0 x) ⊆ (Set.Icc (-h) h)
    have cnlNeed7 : IntervalIntegrable (fun t : ℝ => (F (t, (f t)))) volume 0 x
    have cnlNeed8 : ∀ t ∈ (Set.uIcc 0 x), Tendsto (fun n : ℕ => (u n t)) atTop (𝓝 (limUnder atTop (fun n : ℕ => (u n t))))
    have cnlNeed9 : ∀ t ∈ (Set.uIcc 0 x), (t, (limUnder atTop (fun n : ℕ => (u n t)))) ∈ I ×ˢ J
    have cnlNeed10 : IntervalIntegrable (fun t : ℝ => (F (t, (limUnder atTop (fun n : ℕ => (u n t)))))) volume 0 x
    have cnlNeed11 : ∀ n : ℕ, ∀ t ∈ (Set.uIcc 0 x), (t, (u n t)) ∈ I ×ˢ J
    have cnlNeed12 : ∀ t ∈ (Set.uIcc 0 x), Tendsto (fun n : ℕ => (F (t, (u n t)))) atTop (𝓝 (limUnder atTop (fun n : ℕ => (F (t, (u n t))))))
    have cnlNeed13 : IntervalIntegrable (fun t : ℝ => (limUnder atTop (fun n : ℕ => (F (t, (u n t)))))) volume 0 x
    have cnlNeed14 : ∀ n : ℕ, IntervalIntegrable (fun t : ℝ => (F (t, (u n t)))) volume 0 x
    have cnlNeed15 : Tendsto (fun n : ℕ => (y₀ + (∫ t in 0..x, (F (t, (u n t)))))) atTop (𝓝 (limUnder atTop (fun n : ℕ => (y₀ + (∫ t in 0..x, (F (t, (u n t))))))))
    have cnlNeed16 : Tendsto (fun n : ℕ => (u (n + 1) x)) atTop (𝓝 (limUnder atTop (fun n : ℕ => (u (n + 1) x))))
    have cnlNeed17 : TendstoUniformlyOn (fun n : ℕ => fun t : ℝ => (F (t, (u n t)))) (fun t : ℝ => (F (t, (f t)))) atTop (Set.uIcc 0 x)
    have cnlNeed18 : ∀ cnlk : ℕ, (fun n : ℕ => (y₀ + (∫ t in 0..x, (F (t, (u n t)))))) cnlk = (fun n : ℕ => (u (n + 1) x)) cnlk
    calc
      (y₀ + (∫ t in 0..x, (F (t, (f t))))) = (y₀ + (∫ t in 0..x, (F (t, (limUnder atTop (fun n : ℕ => (u n t)))))))
      (y₀ + (∫ t in 0..x, (F (t, (limUnder atTop (fun n : ℕ => (u n t))))))) = (y₀ + (∫ t in 0..x, (limUnder atTop (fun n : ℕ => (F (t, (u n t)))))))
      (y₀ + (∫ t in 0..x, (limUnder atTop (fun n : ℕ => (F (t, (u n t))))))) = (limUnder atTop (fun n : ℕ => (y₀ + (∫ t in 0..x, (F (t, (u n t)))))))
      (limUnder atTop (fun n : ℕ => (y₀ + (∫ t in 0..x, (F (t, (u n t))))))) = (limUnder atTop (fun n : ℕ => (u (n + 1) x)))
      (limUnder atTop (fun n : ℕ => (u (n + 1) x))) = (f x)
    conclude
