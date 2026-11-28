import Row396P16

namespace Erdos396EightOffsets

open Finset

def carryCount (n p : ℕ) : ℕ :=
  ((Ico 1 (Nat.log p (n+n)+1)).filter (fun a => p^a ≤ n%p^a+n%p^a)).card

def paid (n m : ℕ) : Prop := ∀ p : ℕ, m.factorization p ≤ carryCount n p

theorem base (n : ℕ) : paid n 1 := by simp [paid]

theorem extend {n p e m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (cop : ¬ p ∣ m)
    (cnt : e ≤ carryCount n p) (tail : paid n m) : paid n (p^e*m) := by
  intro l
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm, Finsupp.add_apply]
  by_cases same : p = l
  · subst l
    rwa [Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd cop, add_zero]
  · simpa [Nat.factorization_pow, hp.factorization, Finsupp.smul_apply, same,
      Ne.symm same] using tail l

def endpoint : ℕ := 328278021300891165862885118195109565124843157483306347356692479999


end Erdos396EightOffsets
