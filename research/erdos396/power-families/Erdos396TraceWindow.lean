import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic

namespace Erdos396TraceWindow
open Polynomial Finset

/-- The complete five-row product on the trace torus, with all multiplicities. -/
theorem five_row_identity {K : Type*} [CommRing K] (z y : K) (inv : z*y=1) (m : ℕ) :
    let s := (dickson 1 (1 : K) m).eval (z+y)
    z^(5*m) * ((s+2)*(s+1)*s*(s-1)*(s-2)) =
      (z^(4*m)-1)*(z^(6*m)-1) := by
  dsimp only
  rw [dickson_one_one_eval_add_inv z y inv]
  have h : z^m*y^m=1 := by rw [← mul_pow,inv,one_pow]
  simp only [Nat.mul_comm 5 m,Nat.mul_comm 4 m,Nat.mul_comm 6 m,pow_mul]
  let w := z^m
  let s := w+y^m
  have ws : w*s=w^2+1 := by dsimp [w,s]; linear_combination h
  change w^5*((s+2)*(s+1)*s*(s-1)*(s-2)) = (w^4-1)*(w^6-1)
  calc
    _ = (w*s)^5 - 5*w^2*(w*s)^3 + 4*w^4*(w*s) := by ring
    _ = _ := by rw [ws]; ring

/-- The two factors controlling p-adic changes of the trace as the exponent moves. -/
theorem trace_difference {K : Type*} [CommRing K] (z y : K) (inv : z*y=1) (r h : ℕ) :
    z^(r+h) * ((dickson 1 (1 : K) (r+h)).eval (z+y) -
      (dickson 1 (1 : K) r).eval (z+y)) = (z^h-1)*(z^(2*r+h)-1) := by
  simp only [dickson_one_one_eval_add_inv z y inv, pow_add, two_mul]
  have hr : z^r*y^r=1 := by rw [← mul_pow,inv,one_pow]
  have hh : z^h*y^h=1 := by rw [← mul_pow,inv,one_pow]
  linear_combination (z^h*y^h-z^h)*hr + hh

theorem trace_bound (m : ℕ) {x : ℝ} (hx : |x| ≤ 2) :
    |(dickson 1 (1 : ℝ) m).eval x| ≤ 2 := by
  obtain ⟨l,u⟩ := abs_le.mp hx
  have h : 2 * Real.cos (Real.arccos (x/2)) = x := by
    rw [Real.cos_arccos (by linarith) (by linarith)]
    ring
  rw [dickson_one_one_eq_chebyshev_C, ← h, Chebyshev.C_two_mul_real_cos, abs_mul]
  have hb := Real.abs_cos_le_one ((m : ℤ) * Real.arccos (x/2))
  simpa only [abs_of_pos (by norm_num : (0:ℝ)<2), mul_one] using
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))

/-- The alternation estimate, with uniqueness at equality, in divided-difference form. -/
theorem alternating_radius {s : Finset ℝ} {P Q : ℝ[X]} (hmP : P.Monic) (hmQ : Q.Monic)
    (dP : (s.card : WithBot ℕ) = P.degree + 1)
    (dQ : (s.card : WithBot ℕ) = Q.degree + 1)
    {radius : ℝ}
    (low : ∀ x ∈ s, radius * |(∏ y ∈ s.erase x, (x-y))⁻¹| ≤
      P.eval x / ∏ y ∈ s.erase x, (x-y))
    (bound : ∀ x ∈ s, |Q.eval x| ≤ 2) :
    radius ≤ 2 ∧ (2 ≤ radius → P = Q) := by
  classical
  let w := fun x => (∏ y ∈ s.erase x, (x-y))⁻¹
  have moment (U : ℝ[X]) (mon : U.Monic) (deg : (s.card : WithBot ℕ) = U.degree+1) :
      ∑ x ∈ s, U.eval x * w x = 1 := by
    simpa [w,div_eq_mul_inv,mon.leadingCoeff] using
      (Lagrange.leadingCoeff_eq_sum (v:=id) (P:=U) Function.injective_id.injOn deg).symm
  have hp := moment P hmP dP
  have hq := moment Q hmQ dQ
  have lower (x) (hx : x ∈ s) : radius * |w x| ≤ P.eval x * w x := by
    simpa [w,div_eq_mul_inv] using low x hx
  have upper (x) (hx : x ∈ s) : Q.eval x * w x ≤ 2 * |w x| :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (bound x hx) (abs_nonneg _)))
  have a := sum_le_sum lower
  have b := sum_le_sum upper
  rw [← mul_sum,hp] at a
  rw [← mul_sum,hq] at b
  have positive : 0 < ∑ x ∈ s, |w x| := by linarith
  constructor
  · by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) positive]
  · intro hh
    have each (x) (hx : x ∈ s) : Q.eval x * w x ≤ P.eval x * w x :=
      (upper x hx).trans ((mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans (lower x hx))
    have same := (sum_eq_sum_iff_of_le each).mp (hq.trans hp.symm)
    have v (x) (hx : x∈s) : w x ≠ 0 := by
      apply inv_ne_zero
      exact prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr (ne_of_mem_erase hy).symm
    have eq : ∀ x ∈ s, Q.eval x = P.eval x := fun x hx =>
      mul_right_cancel₀ (v x hx) (same x hx)
    have nzP := hmP.ne_zero
    have nzQ := hmQ.ne_zero
    have ltP : P.degree < (s.card : WithBot ℕ) := by
      rw [dP,degree_eq_natDegree nzP]
      exact_mod_cast Nat.lt_succ_self _
    have ltQ : Q.degree < (s.card : WithBot ℕ) := by
      rw [dQ,degree_eq_natDegree nzQ]
      exact_mod_cast Nat.lt_succ_self _
    apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq _ ltP ltQ
    exact fun x hx => (eq x hx).symm

theorem trace_composition_factor (m h : ℕ) (a : ℤ) :
    (dickson 1 (1 : ℤ) m - C a) ∣
      dickson 1 (1 : ℤ) (h*m) - C ((dickson 1 (1 : ℤ) h).eval a) := by
  rw [dickson_one_one_mul]
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p:=dickson 1 (1 : ℤ) h) (a:=a)
  use q.comp (dickson 1 (1 : ℤ) m)
  simpa using congrArg (fun f : ℤ[X] => f.comp (dickson 1 (1 : ℤ) m)) hq

#print axioms five_row_identity
#print axioms trace_difference
#print axioms trace_bound
#print axioms alternating_radius
#print axioms trace_composition_factor
end Erdos396TraceWindow
