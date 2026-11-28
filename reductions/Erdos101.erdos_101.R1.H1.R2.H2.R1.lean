import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2

-- Reduction Erdos101.erdos_101.R1.H1.R2.H2.R1 of step Erdos101.erdos_101.R1.H1.R2.H2
-- Credit: @Dolcruz

/-!
# Affine three-anchor frame normalization and polynomial pullback for rainbow curve capture

This reduction attacks `Erdos101.erdos_101.R1.H1.R2.H2` (regularized four-partite rainbow
bounded-degree curve capture) by separating affine focal-triangle normalization (`H1`) from
curve capture in standard coordinates (`H2`), connected in `main` by an explicit affine
polynomial pullback theorem:

1. `H1` (affine three-anchor rainbow normalization): from any regularized four-partite rainbow
   configuration `(S, W0, W1, W2, W3, B)` with `NonCollinearFor 5 S`, extract an affine
   equivalence `e : ℝ² ≃ᵃ[ℝ] ℝ²` mapping a non-collinear focal triangle in `W1` to the standard
   frame `((0, 0), (1, 0), (0, 1))`, together with a linear-sized subset `T ⊆ W0.image e` off all
   three triangle side lines (`p 0 ≠ 0`, `p 1 ≠ 0`, `p 0 + p 1 ≠ 1`) every point of which is
   joined to all three standard focal vertices by rainbow four-point lines in `B.image (map e)`.

2. `H2` (standard-frame three-anchor rainbow curve capture): in an affine-normalized four-partite
   rainbow configuration carrying the standard focal triangle `(0, 0), (1, 0), (0, 1) ∈ W1` and a
   linear-sized side-avoiding witness set `T ⊆ W0` joined to all three vertices by rainbow lines,
   some nonzero polynomial `F'` of degree at most `d` captures linearly many points of `W0`.

3. Unconditionally in `main`, we construct the explicit affine pullback polynomial
   `F = MvPolynomial.aeval L F'` of `F'` along `e`, prove `eval p F = eval (e p) F'`,
   `F.totalDegree ≤ F'.totalDegree`, and `F ≠ 0` via surjectivity of `e`, and transport the
   captured subset of `W0.image e` back to `W0` via injectivity of `e`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Affine three-anchor normalization for regularized four-partite rainbow configurations:
extract an invertible affine equivalence `e` transporting a non-collinear focal triangle of `W1`
to `((0, 0), (1, 0), (0, 1))` together with a linear-sized witness subset `T ⊆ W0.image e`
avoiding all three triangle sides and joined to all three focal vertices by rainbow lines. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
        ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (T : Finset ℝ²),
          let S' := S.image e
          let W0' := W0.image e
          let W1' := W1.image e
          let W2' := W2.image e
          let W3' := W3.image e
          let B' := B.image (fun L => L.map e.toAffineMap)
          T ⊆ W0' ∧ ρ * (S'.card : ℝ) ≤ T.card ∧
          NonCollinearFor 5 (S' : Set ℝ²) ∧
          (0 : ℝ²) ∈ W1' ∧
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ W1' ∧
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ W1' ∧
          (∀ L ∈ B', L ∈ linesWithPointsFor 4 (S' : Set ℝ²) ∧
            (W0'.filter (fun p => p ∈ L)).card = 1 ∧
            (W1'.filter (fun p => p ∈ L)).card = 1 ∧
            (W2'.filter (fun p => p ∈ L)).card = 1 ∧
            (W3'.filter (fun p => p ∈ L)).card = 1) ∧
          (∀ p ∈ W0' ∪ W1' ∪ W2' ∪ W3', η * S'.card ≤ (B'.filter (fun L => p ∈ L)).card) ∧
          (∀ p ∈ T, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
            line[ℝ, (0 : ℝ²), p] ∈ B' ∧
            line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p] ∈ B' ∧
            line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p] ∈ B')

/-- Standard-frame three-anchor rainbow curve capture: in a regularized four-partite rainbow
configuration carrying the standard focal triangle `(0, 0), (1, 0), (0, 1) ∈ W1` and a
linear-sized side-avoiding witness set `T ⊆ W0` joined to all three focal vertices by rainbow
lines, some nonzero bounded-degree polynomial captures linearly many points of `W0`. -/
def H2 : Prop :=
  ∀ η ρ : ℝ, 0 < η → 0 < ρ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 T : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S → T ⊆ W0 →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      (0 : ℝ²) ∈ W1 →
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ W1 →
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ W1 →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      ρ * S.card ≤ T.card →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
        (∀ p ∈ T, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
          line[ℝ, (0 : ℝ²), p] ∈ B ∧
          line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p] ∈ B ∧
          line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p] ∈ B) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

lemma coords_eq {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma affineEquiv_apply_coords (e : ℝ² ≃ᵃ[ℝ] ℝ²) (p : ℝ²) (i : Fin 2) :
    e p i = e 0 i + (e (EuclideanSpace.single 0 1) - e 0) i * p 0 +
      (e (EuclideanSpace.single 1 1) - e 0) i * p 1 := by
  let e0 : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : ℝ² := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hp : p = (p 0 • e0 + p 1 • e1) +ᵥ (0 : ℝ²) := by
    apply coords_eq
    · simp [e0, e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · simp [e0, e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have he0 : e.linear e0 = e e0 - e 0 := by
    have := e.map_vadd (0 : ℝ²) e0
    simpa [vadd_eq_add] using eq_sub_of_add_eq this.symm
  have he1 : e.linear e1 = e e1 - e 0 := by
    have := e.map_vadd (0 : ℝ²) e1
    simpa [vadd_eq_add] using eq_sub_of_add_eq this.symm
  have hep : e p = p 0 • (e e0 - e 0) + p 1 • (e e1 - e 0) + e 0 := by
    conv_lhs => rw [hp, e.map_vadd]
    rw [map_add, map_smul, map_smul, he0, he1, vadd_eq_add]
  rw [hep]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma totalDegree_affine_linear (a b c : ℝ) :
    (C a + C b * X (0 : Fin 2) + C c * X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp [totalDegree_C]
    · refine (totalDegree_mul _ _).trans ?_
      simp [totalDegree_C, totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    simp [totalDegree_C, totalDegree_X]

lemma totalDegree_aeval_le_of_deg_le_one (L : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (hL : ∀ i, (L i).totalDegree ≤ 1) (F' : MvPolynomial (Fin 2) ℝ) :
    (aeval L F').totalDegree ≤ F'.totalDegree := by
  rw [aeval_def, eval₂_eq']
  refine (totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro s hs
  refine (totalDegree_mul _ _).trans ?_
  have hC0 : ((algebraMap ℝ (MvPolynomial (Fin 2) ℝ)) (coeff s F')).totalDegree = 0 :=
    totalDegree_C (coeff s F')
  rw [hC0, zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  have hsum : ∑ i : Fin 2, ((L i) ^ s i).totalDegree ≤ s.sum (fun _ k => k) := by
    have hterm : ∀ i : Fin 2, ((L i) ^ s i).totalDegree ≤ s i := fun i => by
      have hp := totalDegree_pow (L i) (s i)
      have h1 := hL i
      exact hp.trans (by simpa using Nat.mul_le_mul_left (s i) h1)
    calc
      ∑ i : Fin 2, ((L i) ^ s i).totalDegree ≤ ∑ i : Fin 2, s i :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = s.sum (fun _ k => k) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact hsum.trans (le_totalDegree hs)

lemma exists_affine_pullback_poly (e : ℝ² ≃ᵃ[ℝ] ℝ²) {F' : MvPolynomial (Fin 2) ℝ}
    (hF'0 : F' ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ F'.totalDegree ∧
      ∀ p : ℝ², eval (fun i => p i) F = eval (fun i => e p i) F' := by
  let L : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i =>
    C (e 0 i) + C ((e (EuclideanSpace.single 0 1) - e 0) i) * X 0 +
      C ((e (EuclideanSpace.single 1 1) - e 0) i) * X 1
  have hLdeg : ∀ i, (L i).totalDegree ≤ 1 := fun i => totalDegree_affine_linear _ _ _
  have hLeval : ∀ (p : ℝ²) (i : Fin 2), eval (fun j => p j) (L i) = e p i := fun p i => by
    simp only [L, map_add, map_mul, eval_C, eval_X]
    exact (affineEquiv_apply_coords e p i).symm
  have heval_all : ∀ (G : MvPolynomial (Fin 2) ℝ) (p : ℝ²),
      eval (fun i => p i) (aeval L G) = eval (fun i => e p i) G := by
    intro G p
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add P Q ihP ihQ =>
      rw [map_add, map_add, map_add, ihP, ihQ]
    | mul_X P i ihP =>
      rw [map_mul, map_mul, map_mul, ihP, aeval_X, eval_X, hLeval p i]
  let F : MvPolynomial (Fin 2) ℝ := aeval L F'
  have heval : ∀ p : ℝ², eval (fun i => p i) F = eval (fun i => e p i) F' :=
    fun p => heval_all F' p
  have hF0 : F ≠ 0 := by
    intro h0
    apply hF'0
    apply MvPolynomial.funext
    intro x
    let q : ℝ² := WithLp.toLp 2 x
    have hxq : (fun i => q i) = x := by
      funext i; rfl
    rw [← hxq]
    have h1 := heval (e.symm q)
    rw [h0, map_zero, AffineEquiv.apply_symm_apply] at h1
    exact h1.symm
  exact ⟨F, hF0, totalDegree_aeval_le_of_deg_le_one L hLdeg F', heval⟩

lemma disjoint_image_of_inj {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {s t : Finset α} (hd : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left]
  intro y hys hyt
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hys
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hyt
  exact Finset.disjoint_left.mp hd ha (hf hba ▸ hb)

lemma map_affineEquiv_injective (e : ℝ² ≃ᵃ[ℝ] ℝ²) :
    Function.Injective (fun L : AffineSubspace ℝ ℝ² => L.map e.toAffineMap) := by
  intro L1 L2 h
  dsimp only at h
  ext p
  have hiff : ∀ L : AffineSubspace ℝ ℝ², e p ∈ L.map e.toAffineMap ↔ p ∈ L := fun L => by
    constructor
    · rintro ⟨q, hq, hqp⟩; exact e.injective hqp ▸ hq
    · intro hp; exact ⟨p, hp, rfl⟩
  rw [← hiff L1, ← hiff L2, h]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2.H2 := by
  intro h1 h2 η hη
  obtain ⟨ρ, hρ, N1, hnorm⟩ := h1 η hη
  obtain ⟨d, c, hc, N2, hcap⟩ := h2 η ρ hη hρ
  refine ⟨d, c, hc, max N1 N2, ?_⟩
  intro S W0 W1 W2 W3 hSN hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23
    hnc hW0_sz hW1_sz hW2_sz hW3_sz B hB_sz hB hdeg
  obtain ⟨e, T, hTW0', hT_sz, hS'_nc, he00, he10, he01, hB', hdeg', hT_prop⟩ :=
    hnorm S W0 W1 W2 W3 ((le_max_left N1 N2).trans hSN)
      hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23 hnc
      hW0_sz hW1_sz hW2_sz hW3_sz B hB_sz hB hdeg
  let S' := S.image e
  let W0' := W0.image e
  let W1' := W1.image e
  let W2' := W2.image e
  let W3' := W3.image e
  let B' := B.image (fun L => L.map e.toAffineMap)
  have hS'_card : S'.card = S.card := Finset.card_image_of_injective S e.injective
  have hW0'_card : W0'.card = W0.card := Finset.card_image_of_injective W0 e.injective
  have hW1'_card : W1'.card = W1.card := Finset.card_image_of_injective W1 e.injective
  have hW2'_card : W2'.card = W2.card := Finset.card_image_of_injective W2 e.injective
  have hW3'_card : W3'.card = W3.card := Finset.card_image_of_injective W3 e.injective
  have hB'_card : B'.card = B.card :=
    Finset.card_image_of_injective B (map_affineEquiv_injective e)
  obtain ⟨F', hF'0, hF'deg, hcap'⟩ :=
    hcap S' W0' W1' W2' W3' T (by rw [hS'_card]; exact (le_max_right N1 N2).trans hSN)
      (Finset.image_subset_image hW0) (Finset.image_subset_image hW1)
      (Finset.image_subset_image hW2) (Finset.image_subset_image hW3) hTW0'
      (disjoint_image_of_inj e.injective hd01) (disjoint_image_of_inj e.injective hd02)
      (disjoint_image_of_inj e.injective hd03) (disjoint_image_of_inj e.injective hd12)
      (disjoint_image_of_inj e.injective hd13) (disjoint_image_of_inj e.injective hd23)
      hS'_nc he00 he10 he01
      (by rw [hS'_card, hW0'_card]; exact hW0_sz)
      (by rw [hS'_card, hW1'_card]; exact hW1_sz)
      (by rw [hS'_card, hW2'_card]; exact hW2_sz)
      (by rw [hS'_card, hW3'_card]; exact hW3_sz)
      hT_sz B' (by rw [hS'_card, hB'_card]; exact hB_sz) hB' hdeg' hT_prop
  obtain ⟨F, hF0, hFdeg, hFeval⟩ := exists_affine_pullback_poly e hF'0
  refine ⟨F, hF0, hFdeg.trans hF'deg, ?_⟩
  have hflt : W0'.filter (fun q => eval (fun i => q i) F' = 0) =
      (W0.filter (fun p => eval (fun i => p i) F = 0)).image e := by
    ext q
    simp only [W0', Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hzero⟩
      exact ⟨p, ⟨hp, by rw [hFeval p]; exact hzero⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hzero⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, by rw [← hFeval p]; exact hzero⟩
  have hcard : (W0'.filter (fun q => eval (fun i => q i) F' = 0)).card =
      (W0.filter (fun p => eval (fun i => p i) F = 0)).card := by
    rw [hflt, Finset.card_image_of_injective _ e.injective]
  rw [hS'_card, hcard] at hcap'
  exact hcap'

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1
