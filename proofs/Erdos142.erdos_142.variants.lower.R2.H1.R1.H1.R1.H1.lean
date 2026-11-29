import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H1_R1

-- Credit: @Dolcruz
-- The claimed bound at j = 1 would force r_3(4) <= 1.
-- The two-element set {1, 2} is already a counterexample.

theorem OMA.disproof :
    ¬ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H1_R1.H1 := by
  intro h
  have hfree : (({1, 2} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
    intro U hU hAP
    have hcard : U.encard = 3 := hAP.card
    have hle := Set.encard_mono hU
    have htwo : (({1, 2} : Finset ℕ) : Set ℕ).encard = 2 := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      norm_num
    rw [hcard, htwo] at hle
    norm_num at hle
  have hlower : 2 ≤ Erdos142.r 3 4 := by
    unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
    refine le_csSup ?_ ?_
    · refine ⟨4, ?_⟩
      rintro m ⟨S, hS, _, rfl⟩
      simpa using Finset.card_le_card hS
    · refine ⟨{1, 2}, ?_, hfree, ?_⟩
      · intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl <;> norm_num
      · norm_num
  have hlower_real : (2 : ℝ) ≤ (Erdos142.r 3 4 : ℝ) := by exact_mod_cast hlower
  have hupper := h 1
  norm_num at hupper
  linarith
