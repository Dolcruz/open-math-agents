import Mathlib.Data.Nat.Digits.Defs

/-!
# OEIS A389364: the last two terms with new digit patterns

Source: https://oeis.org/A389364, conjecture by Karl-Heinz Hofmann.
Digit-sum division and its stopping rule are those of OEIS A385105 and A389235.

chain n d means that exactly d divisions by the decimal digit sum lead
from n to a two-digit terminal number whose digit sum is 10. Such a terminal
number is one of 19, 28, 37, 46, 55, 64, 73, 82, 91, and none is Harshad.
The positive-depth condition in IsTerm requires the starting number itself
to be Harshad. The length equation is precisely A389235(n)+2=A055642(n).

The main statement identifies the two largest terms that are not obtained
by appending zeros to an earlier term. The conclusion gives a single-zero
predecessor, which can be iterated. Multiplication by 10 preserves membership
in this particular sequence, so single-zero and arbitrary-zero predecessors
give the same notion of a new term.

Every term is positive. The convention for the digit length of zero therefore
does not affect this definition or its agreement with the source sequence.
-/

namespace OMA.S_oeis_a389364

def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

def digitLength (n : ℕ) : ℕ := (Nat.digits 10 n).length

def chain : ℕ → ℕ → Prop
  | n, 0 => 10 ≤ n ∧ n < 100 ∧ digitSum n = 10
  | n, d + 1 => 1 < digitSum n ∧ digitSum n ∣ n ∧ chain (n / digitSum n) d

def IsTerm (n : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ chain n d ∧ digitLength n = d + 2

theorem main :
    IsTerm 9723402 ∧ IsTerm 74401740 ∧
    (¬ ∃ m : ℕ, IsTerm m ∧ 9723402 = 10 * m) ∧
    (¬ ∃ m : ℕ, IsTerm m ∧ 74401740 = 10 * m) ∧
    (∀ n : ℕ, IsTerm n → 9723402 < n → n ≠ 74401740 →
      ∃ m : ℕ, IsTerm m ∧ n = 10 * m) := by sorry

end OMA.S_oeis_a389364

