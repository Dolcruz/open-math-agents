import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R1
import Mathlib.NumberTheory.Wilson

-- Credit: @Dolcruz
-- The reduction is by @Oceanswave. Wilson's theorem supplies the endpoint;
-- the hypothesis excludes every smaller factorial index for primes at least three.

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_i_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hp, hprime, hexclude⟩ := h (max (N + 1) 3)
  have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hp
  have hpN : N < p := lt_of_lt_of_le (Nat.lt_succ_self N)
    (le_trans (le_max_left _ _) hp)
  refine ⟨p, ⟨hprime, ?_⟩, hpN⟩
  unfold Erdos1072.f
  apply IsLeast.csInf_eq
  constructor
  · apply Nat.modEq_zero_iff_dvd.mpr
    letI : Fact p.Prime := ⟨hprime⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
      ZMod.wilsons_lemma, neg_add_cancel]
  · intro n hn
    have hdvd : p ∣ n.factorial + 1 := Nat.modEq_zero_iff_dvd.mp hn
    by_contra hsmall
    have hnp : n + 1 < p := by omega
    have hn2 : 2 ≤ n := by
      by_contra hnsmall
      have hn01 : n = 0 ∨ n = 1 := by omega
      rcases hn01 with rfl | rfl <;> norm_num at hdvd
      · have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
        omega
    exact hexclude n hn2 hnp hdvd
