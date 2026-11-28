import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open Finset
namespace DenseIntervalCover.CofactorSigns

/-- Count a sign class on the multiples of s using the signed sum
over their distinct quotients. -/
theorem signed_layer (T : Finset ℕ) (s : ℕ) (hs : 0 < s)
    (f : ℕ → ℤ) (sign : ℤ) (valid : ∀ m, f m = 1 ∨ f m = -1)
    (sgn : sign = 1 ∨ sign = -1) (mult : ∀ a b, f (a*b) = f a * f b) :
    2 * (((T.image (fun m => s*m)).filter (fun k => f k = sign)).card : ℤ) =
      (T.card : ℤ) + sign * f s * ∑ m ∈ T, f m := by
  classical
  have inj : Function.Injective (fun m : ℕ => s*m) := fun _ _ eq =>
    Nat.eq_of_mul_eq_mul_left hs eq
  have count : ((T.image (fun m => s*m)).filter (fun k => f k = sign)).card =
      (T.filter (fun m => f (s*m) = sign)).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ inj]
  rw [count, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  have card : (T.card : ℤ) = ∑ _m ∈ T, (1:ℤ) := by simp
  rw [card, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rcases sgn with h | h <;> rcases valid s with h' | h' <;>
    rcases valid m with hm | hm <;> simp [mult,h,h',hm]

#print axioms signed_layer
end DenseIntervalCover.CofactorSigns
