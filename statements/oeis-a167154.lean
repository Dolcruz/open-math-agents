import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Set.Defs

/-!
# OEIS A167154: parity changes in the omitted digit-sum sequence

Sources: https://oeis.org/A167154, https://oeis.org/A167153,
https://oeis.org/A167152 and the linked 2009 discussion by Eric Angelini
and M. F. Hasler, https://www.cetteadressecomportecinquantesignes.com/Digitsum.htm.

A167152 is the lexicographically earliest injective sequence of positive
integers satisfying the displayed decimal digit-sum equation. A167153
lists the positive integers it omits. The A167154 conjecture says that a
change of parity between consecutive entries of that complement has
difference three. The quantified consecutive-pair formulation below is
independent of any conjectured formula or executable approximation.
-/

namespace OMA.S_oeis_a167154

def ds (n : ℕ) : ℕ := (Nat.digits 10 n).sum

def Valid (f : ℕ → ℕ) : Prop :=
  (∀ n, 0 < n → 0 < f n) ∧
  (∀ i j, 0 < i → 0 < j → f i = f j → i = j) ∧
  ∀ n, 0 < n → f n = ds (f (f n))

def IsLexEarliest (f : ℕ → ℕ) : Prop :=
  Valid f ∧ ∀ g, Valid g → ∀ n, 0 < n →
    (∀ i, 0 < i → i < n → g i = f i) → f n ≤ g n

def Omitted (b : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ i, 0 < i → b i ≠ n

/-- At a parity change between consecutive omitted positive integers,
their difference is three. -/
theorem main :
    ∀ {b : ℕ → ℕ}, IsLexEarliest b → ∀ {x y : ℕ},
      Omitted b x → Omitted b y → x < y →
      (∀ k, x < k → k < y → ¬Omitted b k) →
      x % 2 ≠ y % 2 → y = x + 3 := by
  sorry

end OMA.S_oeis_a167154
