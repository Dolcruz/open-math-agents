import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5
-- Credit: @Dolcruz

/-!
# High-Degree Core Extraction for Four-Partite Rainbow Line Families

Proves `OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5.H1`: since each line `L ∈ B'` contains a
unique point of `W0`, the pencils `B'.filter (fun L => p ∈ L)` for `p ∈ W0` partition `B'`.
Keeping `W0' = {p ∈ W0 | (η / 2) |S| ≤ deg_{B'}(p)}` and `B'' = {L ∈ B' | ∃ p ∈ W0', p ∈ L}`
drops strictly fewer than `|W0| * (η / 2) |S| ≤ (η / 2) |S|²` lines, leaving `(η / 2) |S|² ≤ |B''|`.
By the four-point pencil bound `3 * deg_{B''}(p) ≤ |S| - 1 ≤ |S|`, summing degrees over `W0'`
also forces `(η / 2) |S| ≤ |W0'|`.
-/

open EuclideanGeometry
open scoped Classical

private lemma four_points_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma pencil_le_card {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p : ℝ²} (hp : p ∈ S) :
    (A.filter (fun L => p ∈ L)).card ≤ S.card := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    refine Finset.disjoint_left.mpr fun q hqL hqM => ?_
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_through (hA L hLA) hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_through (hA M hMA) hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard : ∀ L ∈ pencil, (others L).card = 3 := by
    intro L hL
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points_card (hA L hLA)]
  have hsub : pencil.biUnion others ⊆ S := by
    intro q hq
    obtain ⟨L, _, hq'⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp (Finset.mem_erase.mp hq').2).1
  have h3 : 3 * pencil.card ≤ S.card := by
    calc
      3 * pencil.card = ∑ _L ∈ pencil, 3 := by simp [mul_comm]
      _ = ∑ L ∈ pencil, (others L).card := Finset.sum_congr rfl fun L hL => (hcard L hL).symm
      _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  change pencil.card ≤ S.card
  omega

private lemma sum_pencil_eq_card {W : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (huniq : ∀ L ∈ B, (W.filter (fun p => p ∈ L)).card = 1) :
    ∑ p ∈ W, (B.filter (fun L => p ∈ L)).card = B.card := by
  calc
    ∑ p ∈ W, (B.filter (fun L => p ∈ L)).card
        = ∑ p ∈ W, ∑ L ∈ B, if p ∈ L then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter]
    _ = ∑ L ∈ B, ∑ p ∈ W, if p ∈ L then 1 else 0 := Finset.sum_comm
    _ = ∑ L ∈ B, (W.filter (fun p => p ∈ L)).card := by
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [Finset.card_filter]
    _ = ∑ _L ∈ B, 1 := Finset.sum_congr rfl fun L hL => huniq L hL
    _ = B.card := by simp

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5.H1 := by
  intro η hη S W0 W1 W2 W3 hW0 _ _ _ _ _ _ _ _ _ B' hB' hBr
  let W0' : Finset ℝ² := W0.filter (fun p => (η / 2) * (S.card : ℝ) ≤ (B'.filter (fun L => p ∈ L)).card)
  let B'' : Finset (AffineSubspace ℝ ℝ²) := B'.filter (fun L => ∃ p ∈ W0', p ∈ L)
  have hW0'sub : W0' ⊆ W0 := Finset.filter_subset _ W0
  have hB''sub : B'' ⊆ B' := Finset.filter_subset _ B'
  have hW0'uniq : ∀ L ∈ B'', (W0'.filter (fun p => p ∈ L)).card = 1 := by
    intro L hL
    obtain ⟨hLB', p, hpW0', hpL⟩ := Finset.mem_filter.mp hL
    have huniq1 : (W0.filter (fun q => q ∈ L)).card = 1 := (hBr L hLB').2.1
    have hsub : W0'.filter (fun q => q ∈ L) ⊆ W0.filter (fun q => q ∈ L) :=
      Finset.filter_subset_filter _ hW0'sub
    have hmem : p ∈ W0'.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hpW0', hpL⟩
    have hpos : 1 ≤ (W0'.filter (fun q => q ∈ L)).card := Finset.one_le_card.mpr ⟨p, hmem⟩
    have hle : (W0'.filter (fun q => q ∈ L)).card ≤ 1 := by
      rw [← huniq1]
      exact Finset.card_le_card hsub
    omega
  have hpencil_eq : ∀ p ∈ W0', B''.filter (fun L => p ∈ L) = B'.filter (fun L => p ∈ L) := by
    intro p hpW0'
    ext L
    simp only [B'', Finset.mem_filter]
    exact ⟨fun ⟨⟨hLB', _⟩, hpL⟩ => ⟨hLB', hpL⟩, fun ⟨hLB', hpL⟩ => ⟨⟨hLB', p, hpW0', hpL⟩, hpL⟩⟩
  have hdeg : ∀ p ∈ W0', (η / 2) * (S.card : ℝ) ≤ (B''.filter (fun L => p ∈ L)).card := by
    intro p hpW0'
    rw [hpencil_eq p hpW0']
    exact (Finset.mem_filter.mp hpW0').2
  have hsum_B' : ∑ p ∈ W0, (B'.filter (fun L => p ∈ L)).card = B'.card :=
    sum_pencil_eq_card fun L hL => (hBr L hL).2.1
  have hsum_B'' : ∑ p ∈ W0', (B''.filter (fun L => p ∈ L)).card = B''.card :=
    sum_pencil_eq_card hW0'uniq
  have hsplit : ∑ p ∈ W0', (B'.filter (fun L => p ∈ L)).card +
      ∑ p ∈ W0 \ W0', (B'.filter (fun L => p ∈ L)).card = B'.card := by
    rw [← hsum_B', add_comm, Finset.sum_sdiff hW0'sub]
  have hsum_W0'_eq : ∑ p ∈ W0', (B'.filter (fun L => p ∈ L)).card = B''.card := by
    rw [← hsum_B'']
    exact Finset.sum_congr rfl fun p hp => by rw [hpencil_eq p hp]
  have hdrop_le : (∑ p ∈ W0 \ W0', ((B'.filter (fun L => p ∈ L)).card : ℝ)) ≤
      (η / 2) * (S.card : ℝ) ^ 2 := by
    have hterm : ∀ p ∈ W0 \ W0',
        ((B'.filter (fun L => p ∈ L)).card : ℝ) ≤ (η / 2) * (S.card : ℝ) := by
      intro p hp
      obtain ⟨hpW0, hnot⟩ := Finset.mem_sdiff.mp hp
      have hlt : ¬ (η / 2) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ) :=
        fun h => hnot (Finset.mem_filter.mpr ⟨hpW0, h⟩)
      linarith
    have hcard_le : ((W0 \ W0').card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.sdiff_subset.trans hW0)
    calc
      ∑ p ∈ W0 \ W0', ((B'.filter (fun L => p ∈ L)).card : ℝ)
          ≤ ∑ _p ∈ W0 \ W0', (η / 2) * (S.card : ℝ) := Finset.sum_le_sum hterm
      _ = ((W0 \ W0').card : ℝ) * ((η / 2) * (S.card : ℝ)) := by simp
      _ ≤ (S.card : ℝ) * ((η / 2) * (S.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (η / 2) * (S.card : ℝ) ^ 2 := by ring
  have hB''card : (η / 2) * (S.card : ℝ) ^ 2 ≤ B''.card := by
    have hsplit_r : (B''.card : ℝ) +
        ∑ p ∈ W0 \ W0', ((B'.filter (fun L => p ∈ L)).card : ℝ) = (B'.card : ℝ) := by
      rw [← hsum_W0'_eq]
      exact_mod_cast hsplit
    linarith
  have hW0'card : (η / 2) * (S.card : ℝ) ≤ W0'.card := by
    by_cases hS0 : S.card = 0
    · simp [hS0]
    · have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
      have hB''_le : B''.card ≤ W0'.card * S.card := by
        rw [← hsum_B'']
        calc
          ∑ p ∈ W0', (B''.filter (fun L => p ∈ L)).card
              ≤ ∑ _p ∈ W0', S.card := Finset.sum_le_sum fun p hp =>
                pencil_le_card (fun L hL => (hBr L (hB''sub hL)).1) (hW0 (hW0'sub hp))
          _ = W0'.card * S.card := by simp
      have hB''_le_r : (B''.card : ℝ) ≤ (W0'.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hB''_le
      have hprod : ((η / 2) * (S.card : ℝ)) * (S.card : ℝ) ≤ (W0'.card : ℝ) * (S.card : ℝ) := by
        have hsq : ((η / 2) * (S.card : ℝ)) * (S.card : ℝ) = (η / 2) * (S.card : ℝ) ^ 2 := by ring
        linarith
      exact le_of_mul_le_mul_right hprod hSpos
  exact ⟨W0', hW0'sub, B'', hB''sub, hW0'card, hB''card, hW0'uniq, hdeg⟩
