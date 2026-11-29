import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R4
-- Credit: @Dolcruz

/-!
# Bézout Line-Curve Intersection Cap

Proves `OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4.H1`: pulling `G : MvPolynomial (Fin 2) ℝ`
back along the affine line parameterization `t ↦ AffineMap.lineMap a b t` produces a univariate
polynomial `P : Polynomial ℝ` of degree at most `G.totalDegree`. Since `G` does not vanish
identically on `line[ℝ, a, b]`, `P` is nonzero, and the distinct points of `S ∩ line[ℝ, a, b]`
where `G` vanishes map injectively into `P.roots.toFinset`, giving cardinality at most
`P.natDegree ≤ G.totalDegree`.
-/

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma pullback_eval (G : MvPolynomial (Fin 2) ℝ) (a b : ℝ²) (t : ℝ) :
    let φ : Fin 2 → Polynomial ℝ :=
      fun i => Polynomial.C (a i) + Polynomial.C (b i - a i) * Polynomial.X
    Polynomial.eval t (MvPolynomial.aeval φ G) =
      MvPolynomial.eval (fun i => (AffineMap.lineMap a b t) i) G := by
  intro φ
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, aeval_X, eval_X]
    congr 1
    simp only [φ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

private lemma natDegree_linear_le_one (c d : ℝ) :
    (Polynomial.C c + Polynomial.C d * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · refine (Polynomial.natDegree_mul_le).trans ?_
    simp

private lemma pullback_natDegree_le (G : MvPolynomial (Fin 2) ℝ) (a b : ℝ²) :
    let φ : Fin 2 → Polynomial ℝ :=
      fun i => Polynomial.C (a i) + Polynomial.C (b i - a i) * Polynomial.X
    (MvPolynomial.aeval φ G).natDegree ≤ G.totalDegree := by
  intro φ
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine (Polynomial.natDegree_sum_le G.support _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun m hm => ?_⟩
  dsimp only [Function.comp_apply]
  rw [aeval_monomial]
  have h1 : (algebraMap ℝ (Polynomial ℝ) (coeff m G) * m.prod fun i e => φ i ^ e).natDegree ≤
      (m.prod fun i e => φ i ^ e).natDegree := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp
  have h2 : (m.prod fun i e => φ i ^ e).natDegree ≤ Finsupp.degree m := by
    change (∏ i ∈ m.support, φ i ^ m i).natDegree ≤ ∑ i ∈ m.support, m i
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      (φ i ^ m i).natDegree ≤ m i * (φ i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ m i * 1 := Nat.mul_le_mul_left (m i) (natDegree_linear_le_one (a i) (b i - a i))
      _ = m i := mul_one (m i)
  exact (h1.trans h2).trans (MvPolynomial.le_totalDegree hm)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4.H1 := by
  intro G S a b _hab ⟨p0, hp0L, hp0ne⟩
  let φ : Fin 2 → Polynomial ℝ :=
    fun i => Polynomial.C (a i) + Polynomial.C (b i - a i) * Polynomial.X
  let P : Polynomial ℝ := MvPolynomial.aeval φ G
  have hPne : P ≠ 0 := by
    obtain ⟨t0, ht0⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp0L
    intro hP0
    have hev : Polynomial.eval t0 P = 0 := by rw [hP0, Polynomial.eval_zero]
    rw [pullback_eval G a b t0, ht0] at hev
    exact hp0ne hev
  let Z : Finset ℝ² := S.filter (fun p => p ∈ line[ℝ, a, b] ∧ eval (fun i => p i) G = 0)
  have hex : ∀ p ∈ Z, ∃ t : ℝ, AffineMap.lineMap a b t = p := fun p hp =>
    mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp hp).2.1
  let param : ℝ² → ℝ := fun p => if h : p ∈ Z then (hex p h).choose else 0
  have hinj : Set.InjOn param (Z : Set ℝ²) := by
    intro p1 hp1 p2 hp2 heq
    have h1 : p1 ∈ Z := hp1
    have h2 : p2 ∈ Z := hp2
    simp only [param, dif_pos h1, dif_pos h2] at heq
    have hs1 : AffineMap.lineMap a b (hex p1 h1).choose = p1 := (hex p1 h1).choose_spec
    have hs2 : AffineMap.lineMap a b (hex p2 h2).choose = p2 := (hex p2 h2).choose_spec
    rw [← hs1, ← hs2, heq]
  have himg : Z.image param ⊆ P.roots.toFinset := by
    intro t ht
    obtain ⟨p, hpZ, rfl⟩ := Finset.mem_image.mp ht
    simp only [param, dif_pos hpZ, Multiset.mem_toFinset, Polynomial.mem_roots hPne,
      Polynomial.IsRoot.def]
    rw [pullback_eval G a b (hex p hpZ).choose, (hex p hpZ).choose_spec]
    exact (Finset.mem_filter.mp hpZ).2.2
  calc
    Z.card = (Z.image param).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card himg
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ G.totalDegree := pullback_natDegree_le G a b
