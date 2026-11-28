import Mathlib

open Finset
namespace DenseIntervalCover.DegreeMarks

/-- Probability of at least one success with unequal independent rates. -/
def marked : List ℚ → ℚ
  | [] => 0
  | r :: rs => r + (1-r)*marked rs

/-- Sum of products of rates over unordered positions of a list. -/
def pairSum : List ℚ → ℚ
  | [] => 0
  | r :: rs => r*rs.sum + pairSum rs

theorem bonferroni (rates : List ℚ)
    (valid : ∀ a ∈ rates, 0 ≤ a ∧ a ≤ 1) :
    0 ≤ marked rates ∧ marked rates ≤ 1 ∧ marked rates ≤ rates.sum ∧
       rates.sum - pairSum rates ≤ marked rates := by
  induction rates with
  | nil => simp [marked, pairSum]
  | cons r rs ih =>
    obtain ⟨hr, cap⟩ := valid r (by simp)
    obtain ⟨pos, top, upper, lower⟩ := ih (fun a ha => valid a (by simp [ha]))
    have left := mul_nonneg (sub_nonneg.mpr cap) pos
    have right := mul_le_mul_of_nonneg_left top (sub_nonneg.mpr cap)
    have sub := mul_le_mul_of_nonneg_left upper hr
    have prod := mul_nonneg hr pos
    simp only [marked,pairSum,List.sum_cons]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> nlinarith

/-- At a divisor layer, every internal edge has been counted twice in the
degrees, whereas each input contributes at most once. -/
theorem internal_credit {ι : Type*} (edges : Finset ι) (S : Finset ℕ)
    (lo hi len hits : ι → ℕ) (s : ℕ)
    (amount : ∀ i ∈ edges, s*hits i ≤ len i)
    (meets : ∀ i ∈ edges, 0 < hits i → lo i ∈ S ∨ hi i ∈ S) :
    s * (∑ i ∈ edges, hits i) +
      (∑ i ∈ edges, if lo i ∈ S ∧ hi i ∈ S then len i else 0) ≤
      ∑ p ∈ S, ∑ i ∈ edges,
        ((if p = lo i then len i else 0) + (if p = hi i then len i else 0)) := by
  classical
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i mem
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq']
  have cap := amount i mem
  have side := meets i mem
  by_cases hl : lo i ∈ S <;> by_cases hr : hi i ∈ S <;> simp_all

#print axioms bonferroni
#print axioms internal_credit

end DenseIntervalCover.DegreeMarks
