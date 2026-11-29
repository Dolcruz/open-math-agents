import Mathlib

namespace Erdos396DegreeTwist

/-- The norm forces the auxiliary degree to divide every field degree of a root. -/
theorem twist_dvd_degree (F : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (q : ℕ) [Fact q.Prime] {M t : ℕ} (hM : 0<M) {a : ℚ} (x : F)
    (val_a : padicValRat q a = -(M:ℤ)) (eq : x^(t*M) = algebraMap ℚ F a) :
    t ∣ Module.finrank ℚ F := by
  have norms := congrArg (Algebra.norm ℚ) eq
  rw [map_pow, Algebra.norm_algebraMap] at norms
  have vals := congrArg (padicValRat q) norms
  simp only [padicValRat.pow, Nat.cast_mul, val_a] at vals
  let v := padicValRat q (Algebra.norm ℚ x)
  have cancel : (M:ℤ)*((t:ℤ)*(-v)) = M*(Module.finrank ℚ F:ℤ) := by
    dsimp [v]
    linarith only [vals]
  have nonzero : (M:ℤ)≠0 := by exact_mod_cast hM.ne'
  have h : (t:ℤ) ∣ (Module.finrank ℚ F:ℤ) :=
    ⟨-v,(mul_left_cancel₀ nonzero cancel).symm⟩
  exact_mod_cast h

/-- The two degree divisibilities force irreducibility after the substitution. -/
theorem full_degree {d t e : ℕ} (h : d.Coprime t) (hd : d∣e) (ht : t∣e)
    (positive : 0<e) (upper : e≤d*t) : e=d*t :=
  le_antisymm upper (Nat.le_of_dvd positive (h.mul_dvd_of_dvd_of_dvd hd ht))

open Polynomial

/-- All irreducible factors of binomial rows lift without splitting under a common twist. -/
theorem irreducible_twist {M t q : ℕ} (hM : 0<M) (ht : 0<t) (hq : q.Prime)
    {a : ℚ} (ha : a≠0) (unit : padicValRat q a=0)
    {f : ℚ[X]} (irr : Irreducible f) (div : f ∣ X^M-C a)
    (cop : f.natDegree.Coprime t) :
    Irreducible (f.comp (C (q:ℚ)*X^t)) := by
  classical
  let _ : Fact q.Prime := ⟨hq⟩
  let G := f.comp (C (q:ℚ)*X^t)
  have q0 : (q:ℚ)≠0 := by exact_mod_cast hq.ne_zero
  have degree : G.natDegree=f.natDegree*t := by
    dsimp [G]
    rw [natDegree_comp, natDegree_C_mul q0, natDegree_X_pow]
  have pos : 0<G.natDegree := degree ▸ Nat.mul_pos irr.natDegree_pos ht
  have G0 : G≠0 := fun he => by simp [he] at pos
  obtain ⟨g,ig,dg⟩ := exists_irreducible_of_natDegree_pos pos
  let _ : Fact (Irreducible g) := ⟨ig⟩
  let F := AdjoinRoot g
  let _ : FiniteDimensional ℚ F := (AdjoinRoot.powerBasis ig.ne_zero).finite
  let x : F := AdjoinRoot.root g
  let y : F := algebraMap ℚ F (q:ℚ)*x^t
  have evalG : aeval x G=0 := (AdjoinRoot.aeval_eq G).trans (AdjoinRoot.mk_eq_zero.mpr dg)
  have evalf : aeval y f=0 := by simpa [G,aeval_comp,y] using evalG
  obtain ⟨b,hb⟩ := div
  have binom : aeval y (X^M-C a)=0 := by rw [hb,map_mul,evalf,zero_mul]
  have relation : y^M=algebraMap ℚ F a := by simpa [sub_eq_zero] using binom
  have qF : algebraMap ℚ F (q:ℚ) ≠ 0 := fun h =>
    q0 ((algebraMap ℚ F).injective (h.trans (map_zero _).symm))
  have xpow : x^(t*M)=algebraMap ℚ F (a/(q:ℚ)^M) := by
    rw [map_div₀,map_pow,eq_div_iff (pow_ne_zero _ qF),
      pow_mul, mul_comm]
    simpa [y,mul_pow] using relation
  have val : padicValRat q (a/(q:ℚ)^M) = -(M:ℤ) := by
    rw [padicValRat.div ha (pow_ne_zero _ q0),padicValRat.pow,padicValRat.self hq.one_lt,unit]
    ring
  have tdiv := twist_dvd_degree F q hM x val xpow
  have dim : Module.finrank ℚ F=g.natDegree :=
    (AdjoinRoot.powerBasis ig.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim ig.ne_zero)
  rw [dim] at tdiv
  have ddiv : f.natDegree ∣ g.natDegree := by
    have hy : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
    have md := minpoly.degree_dvd hy
    have deg := congrArg natDegree (minpoly.Irreducible.eq_minpoly irr evalf)
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr irr.ne_zero)] at deg
    rwa [← deg,dim] at md
  have all := full_degree cop ddiv tdiv ig.natDegree_pos
    ((natDegree_le_of_dvd dg G0).trans_eq degree)
  exact (associated_of_dvd_of_natDegree_le dg G0 (by omega)).irreducible ig

#print axioms twist_dvd_degree
#print axioms full_degree
#print axioms irreducible_twist

end Erdos396DegreeTwist
