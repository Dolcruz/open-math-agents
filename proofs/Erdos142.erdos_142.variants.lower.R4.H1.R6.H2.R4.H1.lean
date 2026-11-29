import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R4.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R4
-- Credit: @Dolcruz

/-!
# Weighted Olivier Condensation and Dyadic Interpolation for `Erdos142.r`

Proves `OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4.H1`:
1. Translation-invariant splitting gives monotonicity and subadditivity of `r k`, so the dyadic
   density `a j = r k (2 ^ j) / 2 ^ j` is nonnegative and antitone.
2. Summability of `j ^ ε * a j` implies that the dyadic block tail `∑_{j/2 ≤ i ≤ j} i ^ ε * a i`
   tends to `0`, which forces `a j ≤ 1 / j ^ (1 + ε)` for all large `j`.
3. Interpolating along `N < 2 ^ (Nat.log 2 N + 1) ≤ 2 * N` yields `r k N ≤ N / (log N) ^ (1 + ε / 2)`
   for all sufficiently large `N`.
-/

open Erdos142 Filter Real Finset
open scoped Topology

private lemma apFree_subset {s t : Set ℕ} {l : ℕ∞} (h : t ⊆ s) (hs : s.IsAPOfLengthFree l) :
    t.IsAPOfLengthFree l :=
  fun u hu hap => hs u (hu.trans h) hap

private lemma apFree_translate {s : Set ℕ} {l : ℕ∞} (M : ℕ) (hs : s.IsAPOfLengthFree l) :
    {x | x + M ∈ s}.IsAPOfLengthFree l := by
  intro u hu hap
  obtain ⟨a, d, hcard, heq⟩ := hap
  apply hs ((fun x => x + M) '' u)
  · rintro _ ⟨x, hx, rfl⟩
    exact hu hx
  · refine ⟨a + M, d, ?_, ?_⟩
    · rw [← hcard]
      exact (add_left_injective M).injOn.encard_image
    · rw [heq]
      ext y
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨x, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by ring⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a + n • d, ⟨n, hn, rfl⟩, by ring⟩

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

private lemma r_subadd (k M N : ℕ) : r k (M + N) ≤ r k M + r k N := by
  classical
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro n ⟨S, hS, hfree, rfl⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ M)
  have h1 : (S.filter (fun x => x ≤ M)).card ≤
      sSup {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 M), ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k),
        S.card = x} := by
    apply le_csSup (r_bddAbove k M)
    refine ⟨S.filter (fun x => x ≤ M), ?_, ?_, rfl⟩
    · intro x hx
      obtain ⟨hxS, hxle⟩ := Finset.mem_filter.mp hx
      have h1x := (Finset.mem_Icc.mp (hS hxS)).1
      exact Finset.mem_Icc.mpr ⟨h1x, hxle⟩
    · exact apFree_subset (Finset.coe_subset.mpr (Finset.filter_subset _ S)) hfree
  let S2 : Finset ℕ := (S.filter (fun x => ¬ x ≤ M)).image (fun x => x - M)
  have hS2_card : S2.card = (S.filter (fun x => ¬ x ≤ M)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    dsimp only at hxy
    have hxM : M < x := Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2
    have hyM : M < y := Nat.lt_of_not_ge (Finset.mem_filter.mp hy).2
    omega
  have h2 : S2.card ≤
      sSup {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 N), ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k),
        S.card = x} := by
    apply le_csSup (r_bddAbove k N)
    refine ⟨S2, ?_, ?_, rfl⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxS, hxgt⟩ := Finset.mem_filter.mp hx
      have hxle := (Finset.mem_Icc.mp (hS hxS)).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · refine apFree_subset ?_ (apFree_translate M hfree)
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      obtain ⟨hxS, hxgt⟩ := Finset.mem_filter.mp hx
      have hadd : x - M + M = x := by omega
      simpa [hadd] using Finset.mem_coe.mpr hxS
  omega

private lemma dyadic_density_antitone (k : ℕ) :
    Antitone (fun j : ℕ => (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by
  apply antitone_nat_of_succ_le
  intro j
  have hnat : r k (2 ^ (j + 1)) ≤ 2 * r k (2 ^ j) := by
    have h := r_subadd k (2 ^ j) (2 ^ j)
    have he : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    rw [he]
    omega
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rw [div_le_div_iff₀ (by positivity) hpos]
  have h2p : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := pow_succ' 2 j
  have hreal : (r k (2 ^ (j + 1)) : ℝ) ≤ 2 * (r k (2 ^ j) : ℝ) := by exact_mod_cast hnat
  nlinarith

private lemma olivier_dyadic_bound {a : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hnn : ∀ j, 0 ≤ a j) (hanti : Antitone a)
    (hsum : Summable (fun j : ℕ => (j : ℝ) ^ ε * a j)) :
    ∀ᶠ j : ℕ in atTop, a j ≤ 1 / (j : ℝ) ^ (1 + ε) := by
  let f : ℕ → ℝ := fun j => (j : ℝ) ^ ε * a j
  have htsum : Tendsto (fun n : ℕ => ∑ i ∈ range n, f i) atTop (𝓝 (∑' i, f i)) :=
    hsum.hasSum.tendsto_sum_nat
  have hsucc : Tendsto (fun j : ℕ => ∑ i ∈ range (j + 1), f i) atTop (𝓝 (∑' i, f i)) :=
    htsum.comp (tendsto_add_atTop_nat 1)
  have hhalf_atTop : Tendsto (fun j : ℕ => j / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun j hj => by omega⟩
  have hhalf : Tendsto (fun j : ℕ => ∑ i ∈ range (j / 2), f i) atTop (𝓝 (∑' i, f i)) :=
    htsum.comp hhalf_atTop
  have htail : Tendsto (fun j : ℕ => ∑ i ∈ Ico (j / 2) (j + 1), f i) atTop (𝓝 0) := by
    have hsub : Tendsto (fun j : ℕ => (∑ i ∈ range (j + 1), f i) - ∑ i ∈ range (j / 2), f i)
        atTop (𝓝 ((∑' i, f i) - ∑' i, f i)) := hsucc.sub hhalf
    rw [sub_self] at hsub
    refine hsub.congr fun j => ?_
    have hle : j / 2 ≤ j + 1 := by omega
    have hadd := Finset.sum_range_add_sum_Ico f hle
    linarith
  let c : ℝ := 1 / (2 * (4 : ℝ) ^ ε)
  have hc_pos : 0 < c := by positivity
  have hev_tail : ∀ᶠ j : ℕ in atTop, ∑ i ∈ Ico (j / 2) (j + 1), f i ≤ c :=
    htail.eventually (Iic_mem_nhds hc_pos)
  filter_upwards [Filter.eventually_ge_atTop 2, hev_tail] with j hj2 htj
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have h4_le : (j : ℝ) / 4 ≤ ((j / 2 : ℕ) : ℝ) := by
    have hnat : j ≤ 4 * (j / 2) := by omega
    have hreal : (j : ℝ) ≤ 4 * ((j / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hterm : ∀ i ∈ Ico (j / 2) (j + 1), ((j : ℝ) / 4) ^ ε * a j ≤ f i := by
    intro i hi
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
    have hai : a j ≤ a i := hanti (by omega)
    have hpow : ((j : ℝ) / 4) ^ ε ≤ (i : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) (h4_le.trans (by exact_mod_cast hlo)) hε.le
    exact mul_le_mul hpow hai (hnn j) (Real.rpow_nonneg (Nat.cast_nonneg i) ε)
  have hcard_ge : (j : ℝ) / 2 ≤ ((Ico (j / 2) (j + 1)).card : ℝ) := by
    have hcard : (Ico (j / 2) (j + 1)).card = j + 1 - j / 2 := Nat.card_Ico _ _
    have hnat : j ≤ 2 * (j + 1 - j / 2) := by omega
    have hreal : (j : ℝ) ≤ 2 * ((j + 1 - j / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hcard]
    linarith
  have hlower : c * ((j : ℝ) ^ (1 + ε) * a j) ≤ ∑ i ∈ Ico (j / 2) (j + 1), f i := by
    have hsplit : ((j : ℝ) / 2) * (((j : ℝ) / 4) ^ ε * a j) = c * ((j : ℝ) ^ (1 + ε) * a j) := by
      have hdiv : ((j : ℝ) / 4) ^ ε = (j : ℝ) ^ ε / (4 : ℝ) ^ ε :=
        Real.div_rpow hj_pos.le (by norm_num) ε
      have hpow1 : (j : ℝ) ^ (1 + ε) = (j : ℝ) * (j : ℝ) ^ ε := by
        rw [Real.rpow_add hj_pos, Real.rpow_one]
      rw [hdiv, hpow1]
      dsimp only [c]
      ring
    calc
      c * ((j : ℝ) ^ (1 + ε) * a j)
          = ((j : ℝ) / 2) * (((j : ℝ) / 4) ^ ε * a j) := hsplit.symm
      _ ≤ ((Ico (j / 2) (j + 1)).card : ℝ) * (((j : ℝ) / 4) ^ ε * a j) :=
        mul_le_mul_of_nonneg_right hcard_ge (mul_nonneg (Real.rpow_nonneg (by positivity) ε) (hnn j))
      _ = ∑ _i ∈ Ico (j / 2) (j + 1), ((j : ℝ) / 4) ^ ε * a j := by simp
      _ ≤ ∑ i ∈ Ico (j / 2) (j + 1), f i := Finset.sum_le_sum hterm
  have hprod : (j : ℝ) ^ (1 + ε) * a j ≤ 1 := by
    have hle : c * ((j : ℝ) ^ (1 + ε) * a j) ≤ c * 1 := by linarith
    exact le_of_mul_le_mul_left hle hc_pos
  have hjpow : 0 < (j : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hj_pos _
  rw [le_div_iff₀ hjpow]
  linarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4.H1 := by
  intro k ε hε hsum
  have hdy_dens := olivier_dyadic_bound hε (fun j => by positivity) (dyadic_density_antitone k) hsum
  have hdy : ∀ᶠ j : ℕ in atTop, (r k (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε) := by
    filter_upwards [hdy_dens] with j hj
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [div_le_iff₀ h2pos] at hj
    calc
      (r k (2 ^ j) : ℝ) ≤ 1 / (j : ℝ) ^ (1 + ε) * (2 : ℝ) ^ j := hj
      _ = (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε) := by ring
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp hdy
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let C : ℝ := 2 * (Real.log 2) ^ (1 + ε)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop (by positivity : 0 < ε / 2)).comp hlog
  filter_upwards [Filter.eventually_ge_atTop (max 2 (2 ^ J0)),
    hpow.eventually (Filter.eventually_ge_atTop C),
    hlog.eventually (Filter.eventually_gt_atTop 0)] with N hNge hC hlogN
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
  have hj_pos : (0 : ℝ) < (j : ℝ) := by
    have : 0 < j := Nat.succ_pos _
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_le : Real.log (N : ℝ) ≤ (j : ℝ) * Real.log 2 := by
    have hle_real : (N : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hN_lt_2j.le
    calc
      Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ j) := Real.log_le_log hN_pos hle_real
      _ = (j : ℝ) * Real.log 2 := Real.log_pow 2 j
  have hdiv_le : Real.log (N : ℝ) / Real.log 2 ≤ (j : ℝ) :=
    (div_le_iff₀ hlog2_pos).mpr hlog_le
  have hrpow_le : (Real.log (N : ℝ) / Real.log 2) ^ (1 + ε) ≤ (j : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow (div_nonneg hlogN.le hlog2_pos.le) hdiv_le (by linarith)
  have hdenom_pos : 0 < (Real.log (N : ℝ) / Real.log 2) ^ (1 + ε) :=
    Real.rpow_pos_of_pos (div_pos hlogN hlog2_pos) _
  have hjpow_pos : 0 < (j : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hj_pos _
  have hdy_j : (r k (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε) := hJ0 j hj_ge
  have h2j_real : (2 : ℝ) ^ j ≤ 2 * (N : ℝ) := by exact_mod_cast h2j_le
  have hrmono : (r k N : ℝ) ≤ (r k (2 ^ j) : ℝ) := by
    exact_mod_cast r_mono k hN_lt_2j.le
  have hCbound : (r k N : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε) := by
    calc
      (r k N : ℝ) ≤ (r k (2 ^ j) : ℝ) := hrmono
      _ ≤ (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε) := hdy_j
      _ ≤ (2 * (N : ℝ)) / (j : ℝ) ^ (1 + ε) :=
        div_le_div_of_nonneg_right h2j_real hjpow_pos.le
      _ ≤ (2 * (N : ℝ)) / (Real.log (N : ℝ) / Real.log 2) ^ (1 + ε) :=
        div_le_div_of_nonneg_left (by positivity) hdenom_pos hrpow_le
      _ = (2 * (N : ℝ)) / (Real.log (N : ℝ) ^ (1 + ε) / Real.log 2 ^ (1 + ε)) := by
        rw [Real.div_rpow hlogN.le hlog2_pos.le]
      _ = C * (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε) := by
        dsimp only [C]
        rw [div_div_eq_mul_div]
        ring
  have hd : 0 < Real.log (N : ℝ) ^ (1 + ε / 2) := Real.rpow_pos_of_pos hlogN _
  have he : 0 < Real.log (N : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hlogN _
  have hsplit : Real.log (N : ℝ) ^ (1 + ε) =
      Real.log (N : ℝ) ^ (1 + ε / 2) * Real.log (N : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hlogN]
    congr 1
    ring
  have habsorb : C * (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε) ≤
      (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε / 2) := by
    rw [hsplit, div_le_div_iff₀ (mul_pos hd he) hd]
    calc
      C * (N : ℝ) * Real.log (N : ℝ) ^ (1 + ε / 2)
          ≤ Real.log (N : ℝ) ^ (ε / 2) * (N : ℝ) * Real.log (N : ℝ) ^ (1 + ε / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hN_pos.le) hd.le
      _ = (N : ℝ) * (Real.log (N : ℝ) ^ (1 + ε / 2) * Real.log (N : ℝ) ^ (ε / 2)) := by ring
  exact hCbound.trans habsorb
