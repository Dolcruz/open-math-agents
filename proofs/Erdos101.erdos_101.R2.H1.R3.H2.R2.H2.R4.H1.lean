import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R4.H1`

For any finite set `S : Finset ℝ²`, we compose two unit-determinant shears:
- `shearX t : (x, y) ↦ (x + t * y, y)` where `t : ℝ` avoids the finite set of slopes
  `{ -(p 0 - q 0) / (p 1 - q 1) | p, q ∈ S, p 1 ≠ q 1 }`, making the first coordinate injective on `S`;
- `shearY s : (x, y) ↦ (x, y + s * x)` where `s : ℝ` avoids the finite set of reciprocal slopes
  on `S.image (shearX t)`, preserving injectivity of the first coordinate and making the second
  coordinate injective as well.
-/

open EuclideanGeometry
open scoped Classical

private noncomputable def shearX (t : ℝ) : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun p := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then p 0 + t * p 1 else p 1)
  invFun p := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then p 0 - t * p 1 else p 1)
  map_add' p q := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c p := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext i
    fin_cases i <;> simp

private noncomputable def shearY (s : ℝ) : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun p := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then p 0 else p 1 + s * p 0)
  invFun p := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then p 0 else p 1 - s * p 0)
  map_add' p q := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c p := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext i
    fin_cases i <;> simp

private lemma exists_shearX_inj (S : Finset ℝ²) :
    ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (shearX t p) 0 ≠ (shearX t q) 0 := by
  let bad : Finset ℝ :=
    (S ×ˢ S).image (fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun p hp q hq hpq heq => ?_⟩
  have heq' : p 0 + t * p 1 = q 0 + t * q 1 := by
    simpa [shearX] using heq
  by_cases h1 : p 1 = q 1
  · rw [h1] at heq'
    have h0 : p 0 = q 0 := by linarith
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · have hne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    have ht_eq : t = -(p 0 - q 0) / (p 1 - q 1) := by
      field_simp [hne]
      linarith
    apply ht
    rw [ht_eq]
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

private lemma exists_shearY_inj (S : Finset ℝ²) :
    ∃ s : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (shearY s p) 1 ≠ (shearY s q) 1 := by
  let bad : Finset ℝ :=
    (S ×ˢ S).image (fun pq => -(pq.1 1 - pq.2 1) / (pq.1 0 - pq.2 0))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset bad
  refine ⟨s, fun p hp q hq hpq heq => ?_⟩
  have heq' : p 1 + s * p 0 = q 1 + s * q 0 := by
    simpa [shearY] using heq
  by_cases h0 : p 0 = q 0
  · rw [h0] at heq'
    have h1 : p 1 = q 1 := by linarith
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · have hne : p 0 - q 0 ≠ 0 := sub_ne_zero.mpr h0
    have hs_eq : s = -(p 1 - q 1) / (p 0 - q 0) := by
      field_simp [hne]
      linarith
    apply hs
    rw [hs_eq]
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4.H1 := by
  intro S
  obtain ⟨t, ht⟩ := exists_shearX_inj S
  let S1 : Finset ℝ² := S.image (shearX t)
  obtain ⟨s, hs⟩ := exists_shearY_inj S1
  refine ⟨(shearX t).trans (shearY s), fun p hp q hq hpq => ?_⟩
  have h1 : (shearX t p) 0 ≠ (shearX t q) 0 := ht p hp q hq hpq
  have hp1 : shearX t p ∈ S1 := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hq1 : shearX t q ∈ S1 := Finset.mem_image.mpr ⟨q, hq, rfl⟩
  have hne1 : shearX t p ≠ shearX t q := fun h => hpq ((shearX t).injective h)
  have h2 : (shearY s (shearX t p)) 1 ≠ (shearY s (shearX t q)) 1 :=
    hs (shearX t p) hp1 (shearX t q) hq1 hne1
  refine ⟨?_, h2⟩
  simpa [shearY] using h1
