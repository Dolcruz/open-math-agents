import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R1
-- Credit: @Dolcruz

/-!
# Vertical-triple elimination for three-partite collinear-triple families

Proves `OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1.H1`: if any two of the three distinct
collinear points `(e.1, e.2.1, e.2.2)` share a first coordinate, then `line[ℝ, e.1, e.2.1]` is
the vertical line `{u | u 0 = e.1 0}`. By line-injectivity on `T`, distinct vertical triples map
injectively via `e ↦ e.1 0` into `(W1 ∪ W2 ∪ W3).image (fun p => p 0)`, so at most
`|W1 ∪ W2 ∪ W3|` triples are vertical.
-/

open EuclideanGeometry
open scoped Classical

private lemma r2_ext {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma vertical_line_iff {p q : ℝ²} (hpq : p ≠ q) (h0 : p 0 = q 0) (r : ℝ²) :
    r ∈ line[ℝ, p, q] ↔ r 0 = p 0 := by
  have h1 : q 1 - p 1 ≠ 0 := by
    intro h
    exact hpq (r2_ext h0 (by linarith))
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0]
    ring
  · intro hr0
    refine ⟨(r 1 - p 1) / (q 1 - p 1), r2_ext ?_ ?_⟩
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [h0, hr0]
      linarith
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [h1]
      ring

private lemma vertical_triple_line_iff {p q r : ℝ²}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hr : r ∈ line[ℝ, p, q])
    (hv : ¬ (p 0 ≠ q 0 ∧ p 0 ≠ r 0 ∧ q 0 ≠ r 0)) (u : ℝ²) :
    u ∈ line[ℝ, p, q] ↔ u 0 = p 0 := by
  have hpL : p ∈ line[ℝ, p, q] := left_mem_affineSpan_pair ℝ p q
  have hqL : q ∈ line[ℝ, p, q] := right_mem_affineSpan_pair ℝ p q
  by_cases h1 : p 0 = q 0
  · exact vertical_line_iff hpq h1 u
  · by_cases h2 : p 0 = r 0
    · have hline : line[ℝ, p, r] = line[ℝ, p, q] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hr hpr
      rw [← hline]
      exact vertical_line_iff hpr h2 u
    · have h3 : q 0 = r 0 := by
        by_contra hne
        exact hv ⟨h1, h2, hne⟩
      have hline : line[ℝ, q, r] = line[ℝ, p, q] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hqL hr hqr
      have hp0 : p 0 = q 0 := by
        have hp' : p ∈ line[ℝ, q, r] := hline ▸ hpL
        exact (vertical_line_iff hqr h3 p).mp hp'
      exact False.elim (h1 hp0)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / η)
  refine ⟨N, ?_⟩
  intro W1 W2 W3 hd12 hd13 hd23 hNcard _hnc T hTdense hTmem hTinj
  let U : Finset ℝ² := W1 ∪ W2 ∪ W3
  let P : ℝ² × ℝ² × ℝ² → Prop :=
    fun e => e.1 0 ≠ e.2.1 0 ∧ e.1 0 ≠ e.2.2 0 ∧ e.2.1 0 ≠ e.2.2 0
  let T' : Finset (ℝ² × ℝ² × ℝ²) := T.filter P
  let Tv : Finset (ℝ² × ℝ² × ℝ²) := T \ T'
  have hT'sub : T' ⊆ T := Finset.filter_subset _ T
  have hv_char : ∀ e ∈ Tv, ∀ u : ℝ², u ∈ line[ℝ, e.1, e.2.1] ↔ u 0 = e.1 0 := by
    intro e he u
    obtain ⟨heT, hnotT'⟩ := Finset.mem_sdiff.mp he
    have hnotP : ¬ P e := fun hP => hnotT' (Finset.mem_filter.mpr ⟨heT, hP⟩)
    obtain ⟨h1m, h2m, h3m, hcol⟩ := hTmem e heT
    have hpq : e.1 ≠ e.2.1 := Finset.disjoint_left.mp hd12 h1m |> fun h hEq => h (hEq ▸ h2m)
    have hpr : e.1 ≠ e.2.2 := Finset.disjoint_left.mp hd13 h1m |> fun h hEq => h (hEq ▸ h3m)
    have hqr : e.2.1 ≠ e.2.2 := Finset.disjoint_left.mp hd23 h2m |> fun h hEq => h (hEq ▸ h3m)
    exact vertical_triple_line_iff hpq hpr hqr hcol hnotP u
  have hinj : Set.InjOn (fun e : ℝ² × ℝ² × ℝ² => e.1 0) (Tv : Set (ℝ² × ℝ² × ℝ²)) := by
    intro e1 he1 e2 he2 heq
    dsimp only at heq
    have h1 : e1 ∈ Tv := he1
    have h2 : e2 ∈ Tv := he2
    have hline : line[ℝ, e1.1, e1.2.1] = line[ℝ, e2.1, e2.2.1] := by
      ext u
      rw [hv_char e1 h1 u, hv_char e2 h2 u, heq]
    exact hTinj (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1 hline
  have himg_sub : Tv.image (fun e => e.1 0) ⊆ U.image (fun p => p 0) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    have h1m : e.1 ∈ W1 := (hTmem e (Finset.mem_sdiff.mp he).1).1
    have hU : e.1 ∈ U := Finset.mem_union_left _ (Finset.mem_union_left _ h1m)
    exact Finset.mem_image_of_mem _ hU
  have hTv_le : Tv.card ≤ U.card :=
    calc
      Tv.card = (Tv.image (fun e => e.1 0)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (U.image (fun p => p 0)).card := Finset.card_le_card himg_sub
      _ ≤ U.card := Finset.card_image_le
  have hsum : T.card = T'.card + Tv.card := by
    have hsd : Tv.card + T'.card = T.card := Finset.card_sdiff_add_card_eq_card hT'sub
    omega
  have hU_le : (U.card : ℝ) ≤ (η / 2) * (U.card : ℝ) ^ 2 := by
    have hlt : 2 / η < (N : ℝ) := hN
    have hNU : (N : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hNcard
    have h2U : 2 / η ≤ (U.card : ℝ) := hlt.le.trans hNU
    have h1 : (1 : ℝ) ≤ (η / 2) * (U.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h2U (show 0 ≤ η / 2 by positivity)
      have hcancel : (η / 2) * (2 / η) = 1 := by field_simp [hη.ne']
      linarith
    calc
      (U.card : ℝ) = 1 * (U.card : ℝ) := (one_mul _).symm
      _ ≤ ((η / 2) * (U.card : ℝ)) * (U.card : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = (η / 2) * (U.card : ℝ) ^ 2 := by ring
  refine ⟨T', hT'sub, ?_, fun e he => (Finset.mem_filter.mp he).2⟩
  have hTv_r : (Tv.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hTv_le
  have hsum_r : (T.card : ℝ) = (T'.card : ℝ) + (Tv.card : ℝ) := by exact_mod_cast hsum
  linarith
