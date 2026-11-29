import Mathlib

namespace Erdos396ParameterScale

open Finset

/-- The fraction of binary strings of length j with fewer than b successes. -/
noncomputable def tail (b j : ℕ) : ℝ :=
  ∑ k ∈ range b, (j.choose k : ℝ)*(1/2:ℝ)^j

theorem tail_nonneg (b j : ℕ) : 0 ≤ tail b j :=
  sum_nonneg (fun _ _ => by positivity)

private theorem column (k : ℕ) :
    HasSum (fun j : ℕ => (j.choose k : ℝ)*(1/2:ℝ)^j) 2 := by
  let f := fun j : ℕ => (j.choose k : ℝ)*(1/2:ℝ)^j
  have old := (hasSum_choose_mul_geometric_of_norm_lt_one k
    (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_right ((1/2:ℝ)^k)
  have mass : 1 / (1 - (1/2:ℝ))^(k+1) * (1/2:ℝ)^k = 2 := by
    norm_num [pow_succ]
  rw [mass] at old
  have shifted : HasSum (fun j => f (j+k)) 2 := by
    simpa only [f,pow_add,mul_assoc] using old
  have zero : ∑ j ∈ range k, f j = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [f,Nat.choose_eq_zero_of_lt (mem_range.mp hj)]
  simpa only [zero,add_zero] using (hasSum_nat_add_iff k).mp shifted

theorem tail_mass (b : ℕ) : HasSum (tail b) (2*(b:ℝ)) := by
  have sums := hasSum_sum (s := range b) (fun k _ => column k)
  unfold tail
  simpa [mul_comm] using sums

noncomputable def band (d b j : ℕ) : ℝ :=
  tail b j * Real.log (1+1/((d:ℝ)+j))

/-- Total logarithmic band cost per irreducible factor of multiplicity b. -/
theorem band_budget {d : ℕ} (hd : 0<d) (b : ℕ) :
    Summable (band d b) ∧ (∑' j, band d b j) ≤ (2*b:ℝ)/d := by
  have hD : (0:ℝ)<d := by exact_mod_cast hd
  have nonnegative (j : ℕ) : 0≤band d b j := by
    apply mul_nonneg (tail_nonneg _ _)
    apply Real.log_nonneg
    exact le_add_of_nonneg_right (by positivity)
  have bound (j : ℕ) : band d b j ≤ tail b j * (1/(d:ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (tail_nonneg _ _)
    have h : (0:ℝ)<(d:ℝ)+j := by positivity
    have log_bound := Real.log_le_sub_one_of_pos (x:=1+1/((d:ℝ)+j)) (by positivity)
    calc
      Real.log (1+1/((d:ℝ)+j)) ≤ 1/((d:ℝ)+j) := by linarith
      _ ≤ 1/(d:ℝ) := one_div_le_one_div_of_le hD (le_add_of_nonneg_right (by positivity))
  have major := (tail_mass b).mul_right (1/(d:ℝ))
  have sum := Summable.of_nonneg_of_le nonnegative bound major.summable
  exact ⟨sum,(sum.tsum_le_tsum bound major.summable).trans_eq
    (by rw [major.tsum_eq]; ring)⟩

private noncomputable def logUpper (x : ℝ) := x-x^2/2+x^3/2

private theorem log_from_quadratic {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    (bound : x≤y+y^2/2) : Real.log (1+x) ≤ y := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact (by linarith : 1+x≤1+y+y^2/2).trans (Real.quadratic_le_exp_of_nonneg hy)

theorem eighteen_budget : 18*(∑' j, band 35 1 j) < (99/100:ℝ) := by
  let major := fun j : ℕ => (1/2:ℝ)^j * logUpper (1/(35+(j:ℝ)))
  have first (j : ℕ) (hj : j∈range 8) : band 35 1 j ≤ major j := by
    simp only [band,tail,sum_range_one,Nat.choose_zero_right,Nat.cast_one,one_mul,
      Nat.cast_ofNat,major]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply log_from_quadratic (by positivity)
    all_goals have := mem_range.mp hj
    all_goals interval_cases j <;> norm_num [logUpper]
  have last (j : ℕ) : band 35 1 (j+8) ≤ (1/2:ℝ)^j*(1/(256*43)) := by
    have ha : 0<(35:ℝ)+(j+8) := by positivity
    have hl := Real.log_le_sub_one_of_pos (x:=1+1/((35:ℝ)+(j+8))) (by positivity)
    have bound : Real.log (1+1/((35:ℝ)+(j+8))) ≤ 1/43 := by
      apply (show Real.log (1+1/((35:ℝ)+(j+8))) ≤ 1/((35:ℝ)+(j+8)) by linarith).trans
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    simp only [band,tail,sum_range_one,Nat.choose_zero_right,Nat.cast_one,one_mul,
      Nat.cast_ofNat,Nat.cast_add,pow_add]
    have estimate := mul_le_mul_of_nonneg_left bound
      (by positivity : 0 ≤ (1/2:ℝ)^j*(1/2:ℝ)^8)
    linarith only [estimate]
  have geo := (hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).mul_right
    (1/(256*43):ℝ)
  have sm := (band_budget (d:=35) (by decide) 1).1
  have sl := (summable_nat_add_iff 8).mpr sm
  have totals := sl.tsum_le_tsum last geo.summable
  rw [geo.tsum_eq] at totals
  rw [← sm.sum_add_tsum_nat_add 8]
  have finite := sum_le_sum first
  have value : (∑ j ∈ range 8, major j) + 2/(256*43) < (99/1800:ℝ) := by
    norm_num [major,logUpper,sum_range_succ]
  norm_num at totals
  linarith

open Polynomial

/-- The top coefficient on the progression r+pX has the exact p^d factor. -/
theorem progression_leading (F : ℤ[X]) (r p : ℤ) (hp : p ≠ 0) :
    (F.comp (C r + C p * X)).leadingCoeff = F.leadingCoeff * p^F.natDegree := by
  have deg : (C p * X : ℤ[X]).natDegree = 1 := by rw [natDegree_C_mul hp,natDegree_X]
  have strict : (C r : ℤ[X]).natDegree < (C p*X : ℤ[X]).natDegree := by rw [deg,natDegree_C]; decide
  rw [leadingCoeff_comp, leadingCoeff_add_of_degree_lt (degree_lt_degree strict),leadingCoeff_mul]
  · rw [leadingCoeff_C,leadingCoeff_X,mul_one]
  · rw [natDegree_add_eq_right_of_natDegree_lt strict,deg]
    decide

/-- Lower frequencies add multiples of p to the numerator of the highest frequency. -/
theorem primitive_frequency {p lead h rest : ℤ} (hp : Prime p)
    (hL : ¬p∣lead) (hh : ¬p∣h) : ¬p ∣ lead*(h+p*rest) := by
  intro divides
  rcases hp.dvd_mul.mp divides with h₁|h₂
  · exact hL h₁
  · exact hh ((dvd_add_left (dvd_mul_right p rest)).mp h₂)

#print axioms tail_mass
#print axioms band_budget
#print axioms eighteen_budget
#print axioms progression_leading
#print axioms primitive_frequency

end Erdos396ParameterScale
