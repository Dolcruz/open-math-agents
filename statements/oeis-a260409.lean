import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# OEIS A260409: exactly one prime in each balanced pair

Sources: https://oeis.org/A260409 and https://oeis.org/A260310.
A260409 consists of the greater coordinates of the pairs enumerated in
A260310, and A260408 consists of their lesser coordinates.

The source conjecture says that the greater coordinate is composite if
and only if the lesser coordinate is prime. The definitions below use
the actual enumeration in A260310: 2 <= x < y; equality of the total
prime-divisor and inverse-prime-divisor sums; and exclusion of pairs
whose coordinates are individually balanced. Both sums use distinct
prime divisors. Integer division is exact in every summand.

The additional ordering of prime-divisor sums in A260310's prose is
inconsistent with its data, e.g. the displayed pair (480, 487), and is
absent from its enumeration program. We use the program and listed data.
Since both coordinates exceed 1, nonprime is equivalent to composite.
-/

namespace OMA.S_oeis_a260409
open Finset

/-- A008472: sum of the distinct prime divisors. -/
def primeSum (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p

/-- A069359: n times the sum of reciprocals of its distinct prime divisors. -/
def inverseSum (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n / p

/-- The pairs in the enumeration defining A260310. -/
def ListedPair (x y : ℕ) : Prop :=
  1 < x ∧ x < y ∧ primeSum x + primeSum y = inverseSum x + inverseSum y ∧
    primeSum y ≠ inverseSum y

theorem main : ∀ x y : ℕ, ListedPair x y → (¬ y.Prime ↔ x.Prime) := by
  sorry

end OMA.S_oeis_a260409
