import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R2

/-!
# Proof of `Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R2.H1`

Interpolates any integer `N ≥ 2` by `2 ^ j` with `j = Nat.log 2 N + 1`, so `N < 2 ^ j ≤ 2 * N`
and `log N ≤ j * log 2`. Monotonicity of `r k` gives
`r k N ≤ r k (2 ^ j) ≤ C * 2 ^ j / j ^ (1 + ε) ≤ (2 * C * (log 2) ^ (1 + ε)) * N / (log N) ^ (1 + ε)`.
-/

open Erdos142 Filter Real

private lemma r_bddAbove (k N : ℕ) :
    BddAbove {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 N), ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k),
      S.card = x} := by
  refine ⟨N, ?_⟩
  rintro n ⟨S, hS, _, rfl⟩
  have h := Finset.card_le_card hS
  rw [Nat.card_Icc] at h
  omega

private lemma r_mono (k : ℕ) {M N : ℕ} (hMN : M ≤ N) : r k M ≤ r k N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le_csSup' (r_bddAbove k N)
  rintro n ⟨S, hS, hfree, rfl⟩
  exact ⟨S, hS.trans (Finset.Icc_subset_Icc_right hMN), hfree, rfl⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R2.H1 := by
  intro k C ε hC hε hdy
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp hdy
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨2 * C * (Real.log 2) ^ (1 + ε), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max 2 (2 ^ J0))] with N hNge
  have hN2 : 2 ≤ N := (le_max_left 2 (2 ^ J0)).trans hNge
  have hNpow : 2 ^ J0 ≤ N := (le_max_right 2 (2 ^ J0)).trans hNge
  let j : ℕ := Nat.log 2 N + 1
  have hN_lt_2j : N < 2 ^ j := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have h2j_le : 2 ^ j ≤ 2 * N := by
    have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have h2 : 2 ^ j = 2 * 2 ^ Nat.log 2 N := by
      dsimp only [j]
      rw [pow_succ']
    omega
  have hj_ge : J0 ≤ j := by
    have hlog_ge : J0 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide : 1 < 2) hNpow
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Nat.succ_pos (Nat.log 2 N))
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog_le : Real.log (N : ℝ) ≤ (j : ℝ) * Real.log 2 := by
    have hN_le_2j : (N : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hN_lt_2j.le
    calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ j) := Real.log_le_log hN_pos hN_le_2j
      _ = (j : ℝ) * Real.log 2 := Real.log_pow 2 j
  have hpow_le : Real.log (N : ℝ) ^ (1 + ε) ≤ (j : ℝ) ^ (1 + ε) * (Real.log 2) ^ (1 + ε) := by
    calc Real.log (N : ℝ) ^ (1 + ε)
        ≤ ((j : ℝ) * Real.log 2) ^ (1 + ε) :=
          Real.rpow_le_rpow hlogN_pos.le hlog_le (by linarith)
      _ = (j : ℝ) ^ (1 + ε) * (Real.log 2) ^ (1 + ε) :=
          Real.mul_rpow hj_pos.le hlog2_pos.le
  have hdy_j : (r k (2 ^ j) : ℝ) ≤ C * (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε) := hJ0 j hj_ge
  have hr_le : (r k N : ℝ) ≤ (r k (2 ^ j) : ℝ) := by exact_mod_cast r_mono k hN_lt_2j.le
  have h2j_real : (2 : ℝ) ^ j ≤ 2 * (N : ℝ) := by exact_mod_cast h2j_le
  have hinv_le : (1 : ℝ) / (j : ℝ) ^ (1 + ε) ≤ (Real.log 2) ^ (1 + ε) / Real.log (N : ℝ) ^ (1 + ε) := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hj_pos _) (Real.rpow_pos_of_pos hlogN_pos _)]
    linarith
  calc (r k N : ℝ)
      ≤ (r k (2 ^ j) : ℝ) := hr_le
    _ ≤ C * (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε) := hdy_j
    _ = C * (2 : ℝ) ^ j * (1 / (j : ℝ) ^ (1 + ε)) := by ring
    _ ≤ C * (2 * (N : ℝ)) * ((Real.log 2) ^ (1 + ε) / Real.log (N : ℝ) ^ (1 + ε)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h2j_real hC.le) hinv_le (by positivity) (by positivity)
    _ = 2 * C * (Real.log 2) ^ (1 + ε) * (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε) := by ring
