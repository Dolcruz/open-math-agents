import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order

open Finset
namespace DenseIntervalCover.CofactorBias

/-- Valuation of the common divisor after restricting a progression to
a residue class and removing its fixed divisor. -/
theorem normalized_exponent (a d v : ℕ) :
    min a (max d v) - min a v = min a d - v := by omega

/-- Moving all valuation layers up by e contributes exactly e full
initial layers and shifts the remaining layer masses. -/
theorem translated_layers (e k : ℕ) (f : ℕ → ℚ) (first : f 0 = 1) :
    ∑ i ∈ range (e + k), f (i+1-e) = (e : ℚ) + ∑ i ∈ range k, f (i+1) := by
  rw [Finset.sum_range_add]
  have initial : ∑ i ∈ range e, f (i+1-e) = (e : ℚ) := by
    calc
      _ = ∑ _i ∈ range e, (1:ℚ) := by
        apply Finset.sum_congr rfl
        intro i hi
        have := Finset.mem_range.mp hi
        rwa [show i+1-e=0 by omega]
      _ = _ := by simp
  rw [initial]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show e+i+1-e = i+1 by omega]

/-- The total upward bias over any finite truncation past the shift is
at most e, for every nonnegative layer distribution. -/
theorem truncated_bias (e k : ℕ) (f : ℕ → ℚ) (first : f 0 = 1)
    (positive : ∀ i, 0 ≤ f i) :
    ∑ i ∈ range (e+k), f (i+1-e) - ∑ i ∈ range (e+k), f (i+1) ≤ e := by
  rw [translated_layers e k f first, Nat.add_comm e k, Finset.sum_range_add]
  have tail : 0 ≤ ∑ i ∈ range e, f (k+i+1) :=
    Finset.sum_nonneg (fun i _ => positive (k+i+1))
  rw [sub_le_iff_le_add, ← add_assoc]
  exact le_add_of_nonneg_right tail

#print axioms normalized_exponent
#print axioms translated_layers
#print axioms truncated_bias

end DenseIntervalCover.CofactorBias
