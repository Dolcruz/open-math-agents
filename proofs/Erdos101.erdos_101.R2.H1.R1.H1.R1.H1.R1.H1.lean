import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R1
-- Credit: @Dolcruz

/-!
# Vertical-line elimination for four-point lines

Proves `OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1.H1`: the set of four-point lines on a finite
planar set `S` is finite, and every vertical four-point line is uniquely determined by its constant
first coordinate in `S.image (fun r => r 0)`. Removing vertical lines removes at most `|S|` lines,
leaving at least `(δ / 2) |S|²` non-vertical four-point lines once `|S| > 2 / δ`.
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

private lemma line_eq_of_four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  refine ((S ×ˢ S).finite_toSet.image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).subset ?_
  intro L hL
  obtain ⟨⟨a, ha, b, hb, _, rfl⟩, _⟩ := hL
  exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ha, hb⟩), rfl⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  refine ⟨N, ?_⟩
  intro S hSN _hnc hdense
  have hfin : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := four_lines_finite S
  let A0 : Finset (AffineSubspace ℝ ℝ²) := hfin.toFinset
  have hA0_card : A0.card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard :=
    (Set.ncard_eq_toFinset_card _ hfin).symm
  have hA0_mem : ∀ L ∈ A0, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL =>
    hfin.mem_toFinset.mp hL
  let P : AffineSubspace ℝ ℝ² → Prop :=
    fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0
  let A' : Finset (AffineSubspace ℝ ℝ²) := A0.filter P
  let Av : Finset (AffineSubspace ℝ ℝ²) := A0 \ A'
  have hA'sub : A' ⊆ A0 := Finset.filter_subset _ A0
  have hex : ∀ L ∈ Av, ∃ x : ℝ, x ∈ S.image (fun r => r 0) ∧ ∀ r : ℝ², r ∈ L ↔ r 0 = x := by
    intro L hL
    obtain ⟨hLA, hnotA'⟩ := Finset.mem_sdiff.mp hL
    have hnotP : ¬ P L := fun hP => hnotA' (Finset.mem_filter.mpr ⟨hLA, hP⟩)
    dsimp only [P] at hnotP
    push Not at hnotP
    obtain ⟨p, hpS, q, hqS, hpL, hqL, hpq, h0⟩ := hnotP
    refine ⟨p 0, Finset.mem_image_of_mem _ hpS, fun r => ?_⟩
    rw [← line_eq_of_four_points (hA0_mem L hLA) hpL hqL hpq]
    exact vertical_line_iff hpq h0 r
  let xcoord : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    if h : L ∈ Av then (hex L h).choose else 0
  have hinj : Set.InjOn xcoord (Av : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    have h1 : L1 ∈ Av := hL1
    have h2 : L2 ∈ Av := hL2
    simp only [xcoord, dif_pos h1, dif_pos h2] at heq
    ext r
    rw [(hex L1 h1).choose_spec.2 r, (hex L2 h2).choose_spec.2 r, heq]
  have himg_sub : Av.image xcoord ⊆ S.image (fun r => r 0) := by
    intro x hx
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hx
    simp only [xcoord, dif_pos hL]
    exact (hex L hL).choose_spec.1
  have hAv_le : Av.card ≤ S.card :=
    calc
      Av.card = (Av.image xcoord).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (S.image (fun r => r 0)).card := Finset.card_le_card himg_sub
      _ ≤ S.card := Finset.card_image_le
  have hsum : A0.card = A'.card + Av.card := by
    have hsd : Av.card + A'.card = A0.card := Finset.card_sdiff_add_card_eq_card hA'sub
    omega
  have hS_le : (S.card : ℝ) ≤ (δ / 2) * (S.card : ℝ) ^ 2 := by
    have hlt : 2 / δ < (N : ℝ) := hN
    have hNS : (N : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSN
    have h2S : 2 / δ ≤ (S.card : ℝ) := hlt.le.trans hNS
    have h1 : (1 : ℝ) ≤ (δ / 2) * (S.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h2S (show 0 ≤ δ / 2 by positivity)
      have hcancel : (δ / 2) * (2 / δ) = 1 := by field_simp [hδ.ne']
      linarith
    calc
      (S.card : ℝ) = 1 * (S.card : ℝ) := (one_mul _).symm
      _ ≤ ((δ / 2) * (S.card : ℝ)) * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = (δ / 2) * (S.card : ℝ) ^ 2 := by ring
  refine ⟨A', ?_, fun L hL => ⟨hA0_mem L (hA'sub hL), (Finset.mem_filter.mp hL).2⟩⟩
  have hAv_r : (Av.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hAv_le
  have hsum_r : (A0.card : ℝ) = (A'.card : ℝ) + (Av.card : ℝ) := by exact_mod_cast hsum
  have hdense' : δ * (S.card : ℝ) ^ 2 ≤ (A0.card : ℝ) := by
    rw [hA0_card]
    exact hdense
  linarith
