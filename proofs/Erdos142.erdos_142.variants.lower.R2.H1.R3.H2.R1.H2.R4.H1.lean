import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4

/-!
# Proof of `Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R1.H2.R4.H1`

Given an eventual dyadic bound `r k (2 ^ j) ≤ 2 ^ j * exp (-c * (log j) ^ A)` (`A > 1, c > 0`),
monotonicity of `r k` on `N < 2 ^ (Nat.log 2 N + 1) ≤ 2 * N` together with
`log N ≤ j * log 2 ≤ j` (so `log (log N) ≤ log j`) gives
`r k N ≤ 2 * N * exp (-c * (log (log N)) ^ A)`. Absorbing the factor `2` into
`exp (-(c / 2) * (log (log N)) ^ A)` proves the bound with `c' = c / 2 > 0`.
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

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4.H1 := by
  intro k A c hA hc hdy
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp hdy
  refine ⟨c / 2, by linarith, ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hpow : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) ^ A) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < A)).comp hloglog
  filter_upwards [Filter.eventually_ge_atTop (max 3 (2 ^ J0)),
    hlog.eventually (Filter.eventually_gt_atTop 1),
    hloglog.eventually (Filter.eventually_gt_atTop 0),
    hpow.eventually (Filter.eventually_ge_atTop (2 * Real.log 2 / c))]
    with N hNge hlogN1 hllpos hpowge
  have hN3 : 3 ≤ N := (le_max_left 3 (2 ^ J0)).trans hNge
  have hNpow : 2 ^ J0 ≤ N := (le_max_right 3 (2 ^ J0)).trans hNge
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
  have hlog_le_j : Real.log (N : ℝ) ≤ (j : ℝ) := by
    have hN_le_2j : (N : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hN_lt_2j.le
    have h1 : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ j) := Real.log_le_log hN_pos hN_le_2j
    rw [Real.log_pow] at h1
    have hlog2_le_one : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    calc Real.log (N : ℝ) ≤ (j : ℝ) * Real.log 2 := h1
      _ ≤ (j : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le_one hj_nonneg
      _ = (j : ℝ) := mul_one _
  have hll_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (j : ℝ) :=
    Real.log_le_log (by linarith) hlog_le_j
  have hpow_le : Real.log (Real.log (N : ℝ)) ^ A ≤ Real.log (j : ℝ) ^ A :=
    Real.rpow_le_rpow hllpos.le hll_le (by linarith)
  have hdy_j : (r k (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A) := hJ0 j hj_ge
  have hr_le : (r k N : ℝ) ≤ (r k (2 ^ j) : ℝ) := by exact_mod_cast r_mono k hN_lt_2j.le
  have h2j_real : (2 : ℝ) ^ j ≤ 2 * (N : ℝ) := by exact_mod_cast h2j_le
  have hexp_le : Real.exp (-c * Real.log (j : ℝ) ^ A) ≤
      Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have habsorb : 2 * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) ≤
      Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A) := by
    have hlog2 : Real.log 2 ≤ (c / 2) * Real.log (Real.log (N : ℝ)) ^ A := by
      have hmul := (div_le_iff₀ hc).mp hpowge
      linarith
    have h2eq : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm
    conv_lhs => rw [h2eq]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (r k N : ℝ)
      ≤ (r k (2 ^ j) : ℝ) := hr_le
    _ ≤ (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A) := hdy_j
    _ ≤ (2 * (N : ℝ)) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) := by
          exact mul_le_mul h2j_real hexp_le (Real.exp_nonneg _) (by positivity)
    _ = (N : ℝ) * (2 * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)) := by ring
    _ ≤ (N : ℝ) * Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_left habsorb hN_pos.le
