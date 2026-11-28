import Mathlib

namespace DenseIntervalCover.ColorEndpoint

/-- The loss at the short end of a sieve interval is summable over
dyadic bins, including the first bin where the length can be one. -/
theorem reciprocal_sqrt_bins (j n : ℕ) :
    ∑ k ∈ Finset.range n, 1 / Real.sqrt ((j : ℝ) + k + 1)
      ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hp : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
    have hj : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt ((j : ℝ) + n + 1) :=
      Real.sqrt_le_sqrt (by have : 0 ≤ (j : ℝ) := Nat.cast_nonneg _; linarith)
    have hstep : 1 / Real.sqrt ((n : ℝ) + 1) ≤
        2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) := by
      apply (div_le_iff₀ hp).2
      nlinarith [Real.sq_sqrt h0, Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by linarith),
        sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n)]
    have hterm := one_div_le_one_div_of_le hp hj
    linarith

#print axioms reciprocal_sqrt_bins

end DenseIntervalCover.ColorEndpoint
