import Mathlib

namespace Erdos396DegreeWeights

open Finset

private theorem linear_le_doubling (k r : ℕ) : k+r+1 ≤ (k+1)*2^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have pos : 0 < (k+1)*2^r := Nat.mul_pos (by omega) (by positivity)
    rw [pow_succ, ← Nat.mul_assoc]
    omega

private theorem piece {D d K : ℕ} (pos : 0<D) (hd : 0<d) (hk : K≤D/d) :
    (1:ℚ)/2^(D/d) ≤ ((d:ℚ)/D)*((K+1:ℚ)/2^K) := by
  have hD : D < (D/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have slope := linear_le_doubling K (D/d-K)
  rw [Nat.add_sub_of_le hk] at slope
  have h : D ≤ d*((K+1)*2^(D/d-K)) := by
    exact hD.le.trans ((Nat.mul_le_mul_right d slope).trans_eq (Nat.mul_comm _ d))
  have exp : (2:ℚ)^(D/d) = 2^K*2^(D/d-K) := by rw [← pow_add,Nat.add_sub_of_le hk]
  have hq : (D:ℚ) ≤ d*((K+1:ℚ)*2^(D/d-K)) := by exact_mod_cast h
  have hDpos : (0:ℚ)<D := by exact_mod_cast pos
  rw [exp]
  field_simp
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hq

/-- A sum of degree-sensitive failure weights over a factorization. -/
theorem degree_weight_budget {ι : Type*} (S : Finset ι) (d : ι → ℕ) {D K : ℕ}
    (hD : 0<D) (total : ∑ i ∈ S, d i = D) (hd : ∀ i ∈ S, 0<d i)
    (small : ∀ i ∈ S, K ≤ D/(d i)) :
    (∑ i ∈ S, (1:ℚ)/2^(D/(d i))) ≤ (K+1:ℚ)/2^K := by
  have dc : (∑ i ∈ S, (d i:ℚ)) = D := by exact_mod_cast total
  calc
    _ ≤ ∑ i ∈ S, (((d i:ℚ)/D)*((K+1:ℚ)/2^K)) :=
      sum_le_sum (fun i hi => piece hD (hd i hi) (small i hi))
    _ = _ := by
      rw [← sum_mul, ← sum_div, dc, div_self (by exact_mod_cast hD.ne'), one_mul]

example : 18*((8+1:ℚ)/2^8) = 81/128 := by norm_num

#print axioms degree_weight_budget

end Erdos396DegreeWeights
