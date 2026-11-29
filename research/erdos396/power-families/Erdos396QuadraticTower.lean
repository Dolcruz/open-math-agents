import Mathlib

namespace Erdos396QuadraticTower

open Polynomial IntermediateField

variable {K : Type} [Field K]

/-- A nonsquare norm forces the degree to double after adjoining a square root. -/
theorem irreducible_square_input (f : K[X]) (hm : f.Monic) (hi : Irreducible f)
    (hn : ∀ z : K, z^2 ≠ (-1)^f.natDegree * f.coeff 0) :
    Irreducible (f.comp (X^2)) := by
  apply Polynomial.irreducible_comp hm (monic_X_pow 2) hi
  intro E _ _ x hx
  simp only [Polynomial.map_pow, map_X]
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro b hb
  have hxint : IsIntegral K x := minpoly.ne_zero_iff.mp (hx ▸ hi.ne_zero)
  apply hn (Algebra.norm K b)
  rw [← map_pow, hb, ← adjoin.powerBasis_gen hxint,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  simp [minpoly_gen, hx, adjoin.powerBasis_dim]

/-- For an even-degree irreducible prefix only the value at the new vertex is needed. -/
theorem irreducible_next (f : K[X]) (hm : f.Monic) (hi : Irreducible f)
    (he : Even f.natDegree) (c : K) (hn : ∀ z : K, z^2 ≠ f.eval c) :
    Irreducible (f.comp (X^2 + C c)) := by
  have ht : Irreducible (taylor c f) :=
    (MulEquiv.irreducible_iff (taylorEquiv c).toRingEquiv.toMulEquiv).2 hi
  have htm : (taylor c f).Monic := by
    simpa only [Monic, leadingCoeff_taylor] using hm
  have h := irreducible_square_input (taylor c f) htm ht (by
    simpa [natDegree_taylor, taylor_coeff_zero, he.neg_one_pow] using hn)
  simpa [taylor_apply, comp_assoc] using h

noncomputable def tower (f : K[X]) : List K → K[X]
  | [] => f
  | c :: cs => tower (f.comp (X^2 + C c)) cs

noncomputable def vertices (f : K[X]) : List K → List K
  | [] => []
  | c :: cs => f.eval c :: vertices (f.comp (X^2 + C c)) cs

theorem vertices_length (f : K[X]) (cs : List K) : (vertices f cs).length = cs.length := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih => simp [vertices, ih]

theorem tower_degree (f : K[X]) (cs : List K) :
    (tower f cs).natDegree = f.natDegree * 2^cs.length := by
  induction cs generalizing f with
  | nil => simp [tower]
  | cons c cs ih => simp [tower, ih, natDegree_comp, pow_succ]; ring

/-- The same list of vertex values tests every target shift i. -/
theorem tower_irreducible (f : K[X]) (i : K) (cs : List K)
    (hm : (f-C i).Monic) (hi : Irreducible (f-C i)) (he : Even f.natDegree)
    (hn : ∀ v ∈ vertices f cs, ∀ z : K, z^2 ≠ v-i) :
    Irreducible (tower f cs - C i) := by
  induction cs generalizing f with
  | nil => exact hi
  | cons c cs ih =>
    let g : K[X] := X^2 + C c
    have hg : g.Monic := monic_X_pow_add_C c (by decide : 2≠0)
    have hgdeg : g.natDegree = 2 := by simp [g]
    have eqn : (f-C i).comp g = f.comp g - C i := by rw [sub_comp, C_comp]
    apply ih (f.comp g)
    · exact eqn ▸ hm.comp hg (by omega)
    · rw [← eqn]
      apply irreducible_next _ hm hi (by simpa only [natDegree_sub_C] using he) c
      simpa using hn (f.eval c) (by simp [vertices])
    · rw [natDegree_comp]
      exact he.mul_right _
    · intro v hv
      exact hn v (List.mem_cons_of_mem _ hv)

theorem quadratic_tower_test (a i : K) (cs : List K)
    (first : ∀ z : K, z^2 ≠ i-a)
    (later : ∀ v ∈ vertices (X^2 + C a) cs, ∀ z : K, z^2 ≠ v-i) :
    Irreducible (tower (X^2 + C a) cs - C i) := by
  have eqn : (X^2 + C a - C i : K[X]) = X^2 - C (i-a) := by rw [map_sub]; ring
  apply tower_irreducible _ _ _ (eqn ▸ monic_X_pow_sub_C _ (by decide : 2≠0))
  · rw [eqn]; exact X_pow_sub_C_irreducible_of_prime Nat.prime_two first
  · simp
  · exact later

#print axioms vertices_length
#print axioms tower_degree
#print axioms quadratic_tower_test
/-- Any later nonconstant substitution preserves the prefix degree as a divisor
of the degree of every irreducible factor. -/
theorem prefix_degree_dvd {f g h : ℚ[X]} (hf : Irreducible f)
    (hh : Irreducible h) (hd : h ∣ f.comp g) : f.natDegree ∣ h.natDegree := by
  let _ : Fact (Irreducible h) := ⟨hh⟩
  let E := AdjoinRoot h
  let _ : FiniteDimensional ℚ E := (AdjoinRoot.powerBasis hh.ne_zero).finite
  let y : E := aeval (AdjoinRoot.root h) g
  have ev : aeval y f = 0 := by
    change aeval (aeval (AdjoinRoot.root h) g) f = 0
    rw [← aeval_comp]
    exact (AdjoinRoot.aeval_eq (f.comp g)).trans (AdjoinRoot.mk_eq_zero.mpr hd)
  have div := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := ℚ) y)
  have deg := congrArg natDegree (minpoly.Irreducible.eq_minpoly hf ev)
  rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hf.ne_zero)] at deg
  have dim : Module.finrank ℚ E = h.natDegree :=
    (AdjoinRoot.powerBasis hh.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hh.ne_zero)
  rwa [← deg, dim] at div

/-- A missed row in both square tests retains a multiple of four in every factor degree. -/
theorem quartic_factor_degree (a c i : ℚ) (g h : ℚ[X])
    (first : ∀ z : ℚ, z^2 ≠ i-a) (second : ∀ z : ℚ, z^2 ≠ c^2+a-i)
    (hh : Irreducible h) (hd : h ∣ (tower (X^2 + C a) [c] - C i).comp g) :
    4 ∣ h.natDegree := by
  have hi := quadratic_tower_test a i [c] first (by simpa [vertices] using second)
  have d := prefix_degree_dvd hi hh hd
  simpa [natDegree_sub_C, tower_degree] using d

/-- Three square values provide the affine point used in the twelve rank tests. -/
theorem triple_point {x a b u v w : ℚ} (first : u^2=x) (second : v^2=x-a)
    (third : w^2=x-b) : (u*v*w)^2 = x*(x-a)*(x-b) := by
  rw [mul_pow, mul_pow, first, second, third]

private theorem square_gap {m l : ℕ} (lo : l*l < m) (hi : m < (l+1)*(l+1)) : ¬IsSquare m := by
  rintro ⟨z, rfl⟩
  by_cases h : z ≤ l
  · exact (Nat.not_lt_of_ge (Nat.mul_self_le_mul_self h)) lo
  · exact (Nat.not_lt_of_ge (Nat.mul_self_le_mul_self (show l+1 ≤ z by omega))) hi

theorem excluded_square_sums : ¬IsSquare (434 : ℚ) ∧ ¬IsSquare (266 : ℚ) := by
  constructor
  · change ¬IsSquare ((434 : ℕ) : ℚ)
    rw [Rat.isSquare_natCast_iff]
    exact square_gap (l := 20) (by decide) (by decide)
  · change ¬IsSquare ((266 : ℕ) : ℚ)
    rw [Rat.isSquare_natCast_iff]
    exact square_gap (l := 16) (by decide) (by decide)

#print axioms quartic_factor_degree
#print axioms triple_point
#print axioms excluded_square_sums
#print axioms irreducible_square_input
#print axioms irreducible_next
#print axioms prefix_degree_dvd

end Erdos396QuadraticTower
