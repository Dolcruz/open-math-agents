import OMAReductions.R_wp_gnrs_conjecture_R1

/-- Give each cut its own coordinate. Its two sides are mapped to zero and the cut weight. -/
theorem OMA.solution : OMA.R_wp_gnrs_conjecture_R1.H2 := by
  intro n S cut a ha
  let val (u : Fin n) (i : ℕ) : ℝ := if cut i u then a i else 0
  let f (u : Fin n) : lp (fun _ : ℕ => ℝ) 1 :=
    ∑ i ∈ S, lp.single 1 i (val u i)
  refine ⟨f, ?_⟩
  intro u v
  have hnorm := lp.norm_sum_single (E := fun _ : ℕ => ℝ) (p := 1)
    (by simp) (fun i => val u i - val v i) S
  simp only [ENNReal.toReal_one, Real.rpow_one] at hnorm
  dsimp only [f]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← lp.single_sub]
  rw [hnorm]
  apply Finset.sum_congr rfl
  intro i hi
  cases hu : cut i u <;> cases hv : cut i v <;>
    simp [val, hu, hv, Real.norm_eq_abs, abs_of_nonneg (ha i hi)]
