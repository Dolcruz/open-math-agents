import Mathlib

open Finset
namespace DenseIntervalCover

/-- If a finite set of divisors has no common prime, at each prime one
valuation is zero. The product therefore divides a power with one fewer factor. -/
theorem interior_product {a : ℕ} (G : Finset ℕ) (ha : a ≠ 0)
    (div : ∀ g ∈ G, g ∣ a)
    (missing : ∀ p, p.Prime → ∃ g ∈ G, ¬ p ∣ g) :
    (∏ g ∈ G, g) ∣ a^(G.card-1) := by
  classical
  have nz : ∀ g ∈ G, g ≠ 0 := fun g hg => fun hz => by
    have hd := div g hg
    simp [hz] at hd
    exact ha hd
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr nz) (pow_ne_zero _ ha)).mp
  intro p
  rw [Nat.factorization_prod_apply nz, Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime
  · obtain ⟨g, hg, miss⟩ := missing p hp
    rw [← sum_erase_add G _ hg, Nat.factorization_eq_zero_of_not_dvd miss, add_zero]
    calc
      _ ≤ ∑ _ ∈ G.erase g, a.factorization p := by
        apply sum_le_sum
        intro j hj
        have h := mem_of_mem_erase hj
        exact (Nat.factorization_le_iff_dvd (nz j h) ha).mpr (div j h) p
      _ = _ := by simp [card_erase_of_mem hg]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem interior_size {a d : ℕ} (G : Finset ℕ) (ha : a ≠ 0)
    (div : ∀ g ∈ G, g ∣ a) (lo : ∀ g ∈ G, d ≤ g)
    (missing : ∀ p, p.Prime → ∃ g ∈ G, ¬ p ∣ g) :
    d^G.card ≤ a^(G.card-1) := by
  calc
    _ = ∏ _ ∈ G, d := by simp
    _ ≤ ∏ g ∈ G, g := prod_le_prod' lo
    _ ≤ _ := Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero ha) _) (interior_product G ha div missing)

#print axioms interior_product
#print axioms interior_size

end DenseIntervalCover
