import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace HarmonicFourLines

theorem quadratic_level_has_two_roots {A B C s t u : ℝ} (hA : A ≠ 0) (hst : s ≠ t)
    (hs : A*s^2+B*s+C = 0) (ht : A*t^2+B*t+C = 0) (hu : A*u^2+B*u+C = 0) :
    u = s ∨ u = t := by
  have h : (s-t)*(A*(s+t)+B) = 0 := by linear_combination hs-ht
  have hb := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hst)
  have h' : A*((u-s)*(u-t)) = 0 := by linear_combination hu-hs-(u-s)*hb
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hA) with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

theorem shell_add_sub {ι : Type*} (S : Finset ι) (x y : ι → ℝ) :
    (∑ i ∈ S, (x i + y i)^2) =
      (∑ i ∈ S, x i^2) + (∑ i ∈ S, y i^2) + 2*(∑ i ∈ S, x i*y i) ∧
    (∑ i ∈ S, (x i - y i)^2) =
      (∑ i ∈ S, x i^2) + (∑ i ∈ S, y i^2) - 2*(∑ i ∈ S, x i*y i) := by
  constructor <;>
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;>
    apply Finset.sum_congr rfl <;> intros <;> ring

/-- All signed coordinate sums, with multiplicities. -/
def signs : List ℝ → List ℝ
  | [] => [0]
  | x :: xs => (signs xs).map (· + x) ++ (signs xs).map (· - x)

private theorem shifted_square_sum (l : List ℝ) (a : ℝ) :
    ((l.map (fun z => (z+a)^2)).sum + (l.map (fun z => (z-a)^2)).sum) =
      2*(l.map (fun z => z^2)).sum + 2*(l.length : ℝ)*a^2 := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linear_combination ih

theorem signs_length (l : List ℝ) : (signs l).length = 2^l.length := by
  induction l with
  | nil => simp [signs]
  | cons x xs ih => simp [signs, ih, pow_succ, Nat.mul_two]

theorem signs_second_moment (l : List ℝ) :
    ((signs l).map (fun z => z^2)).sum =
      (2:ℝ)^l.length * (l.map (fun x => x^2)).sum := by
  induction l with
  | nil => simp [signs]
  | cons x xs ih =>
    simp only [signs, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      List.map_cons, List.sum_cons, List.length_cons]
    rw [shifted_square_sum, ih, signs_length, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    ring

end HarmonicFourLines
