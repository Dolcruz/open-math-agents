import Mathlib

namespace DenseIntervalCover.PrimeCutoff

/-- Each step failing the radical-size test forces geometric growth in the
sum of the logarithms of the prime bases. -/
theorem suffix_growth (W : ℕ → ℝ) (i m : ℕ)
    (small : ∀ j < m, 10*W (i+j+1) ≤ 51*(W (i+j+1)-W (i+j))) :
    (51/41 : ℝ)^m * W i ≤ W (i+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prior := ih (fun j hj => small j (Nat.lt_succ_of_lt hj))
    have last := small m (Nat.lt_succ_self m)
    calc
      _ = (51/41 : ℝ)*((51/41)^m*W i) := by rw [pow_succ]; ring
      _ ≤ (51/41 : ℝ)*W (i+m) := by gcongr
      _ ≤ _ := by change (51/41 : ℝ)*W (i+m) ≤ W (i+m+1); linarith

private theorem alternating_cons (x : ℝ) (s : List ℝ) :
    (x :: s).alternatingSum = x - s.alternatingSum := by
  induction s generalizing x with
  | nil => simp [List.alternatingSum]
  | cons y ys ih =>
    change x + -y + ys.alternatingSum = x - (y :: ys).alternatingSum
    rw [ih]
    ring

/-- For the descending logs of distinct primes, alternating the bases
between the two factors creates a log imbalance at most the largest log. -/
theorem alternating_bounds (s : List ℝ) (z : ℝ) (hz : 0 ≤ z)
    (ord : s.Pairwise (· ≥ ·)) (bound : ∀ x ∈ s, 0 ≤ x ∧ x ≤ z) :
    0 ≤ s.alternatingSum ∧ s.alternatingSum ≤ z := by
  induction s generalizing z with
  | nil => simpa [List.alternatingSum] using hz
  | cons a s ih =>
    obtain ⟨ahead, tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨az, cap⟩ := bound a (by simp)
    obtain ⟨lo, hi⟩ := ih a az tail (fun x hx =>
      ⟨(bound x (by simp [hx])).1, ahead x hx⟩)
    rw [alternating_cons]
    constructor <;> linarith

theorem cutoff_constant : 32 * 41^16 < (51 : ℕ)^16 := by decide

#print axioms suffix_growth
#print axioms alternating_bounds
#print axioms cutoff_constant

end DenseIntervalCover.PrimeCutoff
