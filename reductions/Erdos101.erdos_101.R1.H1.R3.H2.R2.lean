import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3

-- Reduction Erdos101.erdos_101.R1.H1.R3.H2.R2 of step Erdos101.erdos_101.R1.H1.R3.H2
-- Credit: @Dolcruz

/-!
# Affine standard-frame normalization and polynomial pullback for focal three-web curve capture

This reduction attacks `Erdos101.erdos_101.R1.H1.R3.H2` (bounded-degree algebraic curve capture
for regularized focal-triangle three-webs) via an invertible affine change of frame to standard
coordinates `((0, 0), (1, 0), (0, 1))`, independent of fourth-hub extraction (`R3`):

1. `H1` (affine standard-frame normalization and quadratic line density): from any regularized
   focal-triangle three-web `(S, W, q1, q2, q3)` with pairwise disjoint linear-sized pencils of
   ray capacity at most `3` and linear four-point-line degree on `W`, construct an affine
   equivalence `e : ℝ² ≃ᵃ[ℝ] ℝ²` mapping `(q1, q2, q3)` to `((0, 0), (1, 0), (0, 1))` that
   preserves `NonCollinearFor 5`, the three focal-ray conditions, disjoint linear-sized pencils of
   capacity at most `3`, and coordinate side avoidance `p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1` on
   `W' = W.image e`, together with a quadratic family `L4` of at least `(η² / 4) |S'|²`
   four-point lines of `S' = S.image e`.

2. `H2` (standard-frame focal three-web curve capture): in standard coordinates carrying
   `(0, 0), (1, 0), (0, 1) ∈ S'`, a side-avoiding linear-sized three-web `W' ⊆ S'` with disjoint
   linear-sized pencils of ray capacity at most `3`, and a quadratic family `L4` of four-point
   lines of `S'`, some nonzero bounded-degree polynomial `F'` captures linearly many points of `W'`.

3. Unconditionally in `main`, we construct the explicit affine pullback polynomial
   `F = MvPolynomial.aeval L F'` of `F'` along `e`, proving `eval p F = eval (e p) F'`,
   `F.totalDegree ≤ F'.totalDegree`, `F ≠ 0` by surjectivity of `e`, and transporting the captured
   subset of `W.image e` back to `W` by injectivity of `e`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Affine standard-frame normalization and quadratic four-point-line density for a regularized
focal-triangle three-web `(S, W, q1, q2, q3)`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ S W : Finset ℝ², W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    η * S.card ≤ W.card →
    ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S →
      ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
      (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
        line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
        let S' := S.image e
        let W' := W.image e
        let e0 : ℝ² := EuclideanSpace.single 0 1
        let e1 : ℝ² := EuclideanSpace.single 1 1
        e q1 = 0 ∧ e q2 = e0 ∧ e q3 = e1 ∧
        NonCollinearFor 5 (S' : Set ℝ²) ∧
        (∀ p ∈ W', p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
          line[ℝ, (0 : ℝ²), p] ∈ linesWithPointsFor 4 (S' : Set ℝ²) ∧
          line[ℝ, e0, p] ∈ linesWithPointsFor 4 (S' : Set ℝ²) ∧
          line[ℝ, e1, p] ∈ linesWithPointsFor 4 (S' : Set ℝ²)) ∧
        (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) ∧
        (η ^ 2 / 4) * (S'.card : ℝ) ^ 2 ≤ L4.card

/-- Standard-frame focal three-web bounded-degree curve capture: given `(0, 0), (1, 0), (0, 1) ∈ S`,
a side-avoiding linear-sized three-web `W ⊆ S` with pairwise disjoint linear-sized focal pencils,
and a quadratic family `L4` of four-point lines of `S`, some nonzero bounded-degree polynomial
captures linearly many points of `W`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W.card →
      (0 : ℝ²) ∈ S →
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ S →
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ S →
      (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
        line[ℝ, (0 : ℝ²), p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      let P1 := W.image (fun p => line[ℝ, (0 : ℝ²), p])
      let P2 := W.image (fun p => line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p])
      let P3 := W.image (fun p => line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p])
      Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
      η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
      ∀ L4 : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (η ^ 2 / 4) * (S.card : ℝ) ^ 2 ≤ L4.card →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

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
  refine (totalDegree_finsetProd _ _).trans ?_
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

lemma map_line_affineEquiv (e : ℝ² ≃ᵃ[ℝ] ℝ²) (a b : ℝ²) :
    line[ℝ, a, b].map e.toAffineMap = line[ℝ, e a, e b] := by
  rw [AffineSubspace.map_span, Set.image_pair]
  rfl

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

lemma pencil_image_eq (e : ℝ² ≃ᵃ[ℝ] ℝ²) (W : Finset ℝ²) (q : ℝ²) :
    (W.image e).image (fun p => line[ℝ, e q, p]) =
      (W.image (fun p => line[ℝ, q, p])).image (fun L => L.map e.toAffineMap) := by
  ext L
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨p', ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨line[ℝ, q, p], ⟨p, hp, rfl⟩, map_line_affineEquiv e q p⟩
  · rintro ⟨L0, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨e p, ⟨p, hp, rfl⟩, (map_line_affineEquiv e q p).symm⟩

lemma disjoint_image_of_inj {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {s t : Finset α} (hd : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left]
  intro y hys hyt
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hys
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hyt
  exact Finset.disjoint_left.mp hd ha (hf hba ▸ hb)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3.H2 := by
  intro h1 h2 η hη
  obtain ⟨d, c, hc, N, hcap⟩ := h2 η hη
  refine ⟨d, c, hc, N, ?_⟩
  intro S W hSN hWS hSnc hWsz q1 q2 q3 hq1 hq2 hq3 hqnc hweb hstars
  dsimp only
  intro hd12 hd23 hd31 hp1 hp2 hp3 _ _ _
  obtain ⟨e, L4, he1, he2, he3, hS'nc, hweb', hL4mem, hL4sz⟩ :=
    h1 η hη S W hWS hSnc hWsz q1 q2 q3 hq1 hq2 hq3 hqnc hweb hstars
  let S' := S.image e
  let W' := W.image e
  have hS'_card : S'.card = S.card := Finset.card_image_of_injective S e.injective
  have hW'_card : W'.card = W.card := Finset.card_image_of_injective W e.injective
  have he00 : (0 : ℝ²) ∈ S' := he1 ▸ Finset.mem_image_of_mem e hq1
  have he10 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ S' :=
    he2 ▸ Finset.mem_image_of_mem e hq2
  have he01 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ S' :=
    he3 ▸ Finset.mem_image_of_mem e hq3
  have hP1_eq : W'.image (fun p => line[ℝ, (0 : ℝ²), p]) =
      (W.image (fun p => line[ℝ, q1, p])).image (fun L => L.map e.toAffineMap) := by
    rw [← he1]; exact pencil_image_eq e W q1
  have hP2_eq : W'.image (fun p => line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p]) =
      (W.image (fun p => line[ℝ, q2, p])).image (fun L => L.map e.toAffineMap) := by
    rw [← he2]; exact pencil_image_eq e W q2
  have hP3_eq : W'.image (fun p => line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p]) =
      (W.image (fun p => line[ℝ, q3, p])).image (fun L => L.map e.toAffineMap) := by
    rw [← he3]; exact pencil_image_eq e W q3
  have hmap_inj := map_affineEquiv_injective e
  have hd12' : Disjoint (W'.image (fun p => line[ℝ, (0 : ℝ²), p]))
      (W'.image (fun p => line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p])) := by
    rw [hP1_eq, hP2_eq]; exact disjoint_image_of_inj hmap_inj hd12
  have hd23' : Disjoint
      (W'.image (fun p => line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p]))
      (W'.image (fun p => line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p])) := by
    rw [hP2_eq, hP3_eq]; exact disjoint_image_of_inj hmap_inj hd23
  have hd31' : Disjoint
      (W'.image (fun p => line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p]))
      (W'.image (fun p => line[ℝ, (0 : ℝ²), p])) := by
    rw [hP3_eq, hP1_eq]; exact disjoint_image_of_inj hmap_inj hd31
  have hp1' : η * S'.card ≤ (W'.image (fun p => line[ℝ, (0 : ℝ²), p])).card := by
    rw [hS'_card, hP1_eq, Finset.card_image_of_injective _ hmap_inj]; exact hp1
  have hp2' : η * S'.card ≤
      (W'.image (fun p => line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p])).card := by
    rw [hS'_card, hP2_eq, Finset.card_image_of_injective _ hmap_inj]; exact hp2
  have hp3' : η * S'.card ≤
      (W'.image (fun p => line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p])).card := by
    rw [hS'_card, hP3_eq, Finset.card_image_of_injective _ hmap_inj]; exact hp3
  obtain ⟨F', hF'0, hF'deg, hcap'⟩ :=
    hcap S' W' (by rw [hS'_card]; exact hSN) (Finset.image_subset_image hWS) hS'nc
      (by rw [hS'_card, hW'_card]; exact hWsz) he00 he10 he01 hweb'
      hd12' hd23' hd31' hp1' hp2' hp3' L4 hL4mem hL4sz
  obtain ⟨F, hF0, hFdeg, hFeval⟩ := exists_affine_pullback_poly e hF'0
  refine ⟨F, hF0, hFdeg.trans hF'deg, ?_⟩
  have hflt : W'.filter (fun q => eval (fun i => q i) F' = 0) =
      (W.filter (fun p => eval (fun i => p i) F = 0)).image e := by
    ext q
    simp only [W', Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hzero⟩
      exact ⟨p, ⟨hp, by rw [hFeval p]; exact hzero⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hzero⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, by rw [← hFeval p]; exact hzero⟩
  have hcard : (W'.filter (fun q => eval (fun i => q i) F' = 0)).card =
      (W.filter (fun p => eval (fun i => p i) F = 0)).card := by
    rw [hflt, Finset.card_image_of_injective _ e.injective]
  rw [hS'_card, hcard] at hcap'
  exact hcap'

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2
