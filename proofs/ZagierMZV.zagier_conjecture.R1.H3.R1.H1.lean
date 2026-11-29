import OMAReductions.R_ZagierMZV_zagier_conjecture_R1_H3_R1

/-!
Weight two has just one admissible index, [2]. Its multiple zeta value is
π² / 6, which is nonzero, so its rational span has dimension one.

The singleton-span organization follows the accepted weight-zero proof by
@cclyles in proofs/ZagierMZV.zagier_conjecture.R1.H1.lean (Apache License 2.0).
Euler's value is the proved API theorem ZagierMZV.multiZeta_two from the
Formal Conjectures Authors' FormalConjectures/Paper/ZagierMZV.lean.
No conjectural dimension or upper-bound result is invoked.
-/

open ZagierMZV

theorem OMA.solution : OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1.H1 := by
  have hset : mzvSetOfWeight 2 = {multiZeta [2]} := by
    ext x
    constructor
    · rintro ⟨s, ⟨hadm, hw⟩, rfl⟩
      have hs : s = [2] := by
        cases s with
        | nil => simp [weight] at hw
        | cons a rest =>
          have ha : 1 < a := hadm.1
          have hw' : a + rest.sum = 2 := by simpa [weight] using hw
          have he : a = 2 := by omega
          subst a
          have hr : rest = [] := by
            cases rest with
            | nil => rfl
            | cons b tail =>
              have hb : 0 < b := hadm.2 b (by simp)
              simp only [List.sum_cons] at hw'
              omega
          simp [hr]
      simp [hs]
    · rintro rfl
      exact ⟨[2], ⟨by simp [AdmissibleIndex], rfl⟩, rfl⟩
  change Module.finrank ℚ (mzvSpanOfWeight 2) = 1
  rw [mzvSpanOfWeight, hset]
  apply finrank_span_singleton
  rw [multiZeta_two]
  exact div_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (by norm_num)
