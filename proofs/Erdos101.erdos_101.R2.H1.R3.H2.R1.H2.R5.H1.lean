import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5
-- Credit: @Dolcruz

/-!
# Three-Coordinate Minimum-Degree Core Extraction via Potential Maximization

Proves `OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5.H1`: let
`Φ(T) = |T| - (η₀ / 6) * |S| * (|π₁(T)| + |π₂(T)| + |π₃(T)|)` on `T ∈ T₁.powerset`.
At `T = T₁`, each projection has cardinality at most `|S|`, so `Φ(T₁) ≥ (η₀ / 2) * |S|²`.
Choosing `T₂ ⊆ T₁` maximizing `Φ` gives `|T₂| ≥ Φ(T₂) ≥ (η₀ / 2) * |S|²`, and removing any
vertex slice with fewer than `(η₀ / 6) * |S|` triples would strictly increase `Φ`, forcing
every active vertex in each coordinate to have degree at least `(η₀ / 6) * |S|`.
-/

open EuclideanGeometry
open scoped Classical

private lemma card_image_le_card_type {S : Finset ℝ²} (T : Finset (S × S × S))
    (π : S × S × S → S) : (T.image π).card ≤ S.card := by
  have hle : (T.image π).card ≤ Fintype.card S := Finset.card_le_univ (T.image π)
  simpa [Fintype.card_coe] using hle

private lemma remove_slice_image_lt {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (π : α → β) {e : α} (he : e ∈ T) :
    ((T.filter (fun f => π f ≠ π e)).image π).card + 1 ≤ (T.image π).card := by
  have hsub : (T.filter (fun f => π f ≠ π e)).image π ⊆ (T.image π).erase (π e) := by
    intro b hb
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hfT, hne⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem π hfT⟩
  have hmem : π e ∈ T.image π := Finset.mem_image_of_mem π he
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at hle
  have hpos : 1 ≤ (T.image π).card := Finset.one_le_card.mpr ⟨π e, hmem⟩
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5.H1 := by
  intro η₀ hη₀ S T₁ hT₁card
  let w : ℝ := (η₀ / 6) * (S.card : ℝ)
  have hw_nn : 0 ≤ w := by dsimp only [w]; positivity
  let π1 : S × S × S → S := fun e => e.1
  let π2 : S × S × S → S := fun e => e.2.1
  let π3 : S × S × S → S := fun e => e.2.2
  let Φ : Finset (S × S × S) → ℝ := fun T =>
    (T.card : ℝ) - w * (((T.image π1).card : ℝ) + ((T.image π2).card : ℝ) + ((T.image π3).card : ℝ))
  have hne : T₁.powerset.Nonempty := ⟨T₁, Finset.mem_powerset_self T₁⟩
  obtain ⟨T₂, hT₂mem, hT₂max⟩ := Finset.exists_max_image T₁.powerset Φ hne
  have hT₂sub : T₂ ⊆ T₁ := Finset.mem_powerset.mp hT₂mem
  have hΦ_T₁ : (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ Φ T₁ := by
    have h1 : ((T₁.image π1).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast card_image_le_card_type T₁ π1
    have h2 : ((T₁.image π2).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast card_image_le_card_type T₁ π2
    have h3 : ((T₁.image π3).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast card_image_le_card_type T₁ π3
    have hsum : ((T₁.image π1).card : ℝ) + ((T₁.image π2).card : ℝ) + ((T₁.image π3).card : ℝ) ≤
        3 * (S.card : ℝ) := by linarith
    have hpen : w * (((T₁.image π1).card : ℝ) + ((T₁.image π2).card : ℝ) + ((T₁.image π3).card : ℝ)) ≤
        w * (3 * (S.card : ℝ)) := mul_le_mul_of_nonneg_left hsum hw_nn
    have h3w : w * (3 * (S.card : ℝ)) = (η₀ / 2) * (S.card : ℝ) ^ 2 := by
      dsimp only [w]
      ring
    dsimp only [Φ]
    linarith
  have hT₂_card : (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ T₂.card := by
    have hle : Φ T₁ ≤ Φ T₂ := hT₂max T₁ (Finset.mem_powerset_self T₁)
    have hpen_nn : 0 ≤ w * (((T₂.image π1).card : ℝ) + ((T₂.image π2).card : ℝ) +
        ((T₂.image π3).card : ℝ)) := mul_nonneg hw_nn (by positivity)
    dsimp only [Φ] at hle
    linarith
  have hslice : ∀ (π : S × S × S → S) (e : S × S × S), e ∈ T₂ →
      (π = π1 ∨ π = π2 ∨ π = π3) →
      w ≤ ((T₂.filter (fun f => π f = π e)).card : ℝ) := by
    intro π e he hπ
    by_contra hlt
    push Not at hlt
    let T' : Finset (S × S × S) := T₂.filter (fun f => π f ≠ π e)
    have hT'sub : T' ⊆ T₂ := Finset.filter_subset _ T₂
    have hT'mem : T' ∈ T₁.powerset := Finset.mem_powerset.mpr (hT'sub.trans hT₂sub)
    have hmax : Φ T' ≤ Φ T₂ := hT₂max T' hT'mem
    have hsplit : (T₂.filter (fun f => π f = π e)).card + T'.card = T₂.card :=
      Finset.card_filter_add_card_filter_not (s := T₂) (fun f => π f = π e)
    have hsplit_r : ((T₂.filter (fun f => π f = π e)).card : ℝ) + (T'.card : ℝ) = (T₂.card : ℝ) := by
      exact_mod_cast hsplit
    have hmono1 : ((T'.image π1).card : ℝ) ≤ ((T₂.image π1).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image hT'sub)
    have hmono2 : ((T'.image π2).card : ℝ) ≤ ((T₂.image π2).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image hT'sub)
    have hmono3 : ((T'.image π3).card : ℝ) ≤ ((T₂.image π3).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image hT'sub)
    have hdrop_nat : (T'.image π).card + 1 ≤ (T₂.image π).card :=
      remove_slice_image_lt T₂ π he
    have hdrop : ((T'.image π).card : ℝ) + 1 ≤ ((T₂.image π).card : ℝ) := by
      exact_mod_cast hdrop_nat
    have hsum_drop :
        (((T'.image π1).card : ℝ) + ((T'.image π2).card : ℝ) + ((T'.image π3).card : ℝ)) + 1 ≤
          ((T₂.image π1).card : ℝ) + ((T₂.image π2).card : ℝ) + ((T₂.image π3).card : ℝ) := by
      rcases hπ with rfl | rfl | rfl <;> linarith
    have hpen_drop :
        w * (((T'.image π1).card : ℝ) + ((T'.image π2).card : ℝ) + ((T'.image π3).card : ℝ)) + w ≤
          w * (((T₂.image π1).card : ℝ) + ((T₂.image π2).card : ℝ) + ((T₂.image π3).card : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hsum_drop hw_nn
      linarith
    dsimp only [Φ] at hmax
    linarith
  refine ⟨T₂, hT₂sub, hT₂_card, fun e he => ⟨?_, ?_, ?_⟩⟩
  · exact hslice π1 e he (Or.inl rfl)
  · exact hslice π2 e he (Or.inr (Or.inl rfl))
  · exact hslice π3 e he (Or.inr (Or.inr rfl))
