import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1_H2_R1

/-!
Selfridge's integer-complexity bound: an expression using k copies of one,
addition, and multiplication has value m with m^3 ≤ 3^k.

The proof below extracts the general induction from the accepted proof by
@Deldor14 in proofs/Mathoverflow75792.complexity_three_pow.lean:
https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/85
https://github.com/lefttosolve2/open-math-agents/blob/817396b628ec4d4791c6d5a49c79ed69794d6883/proofs/Mathoverflow75792.complexity_three_pow.lean

That source is distributed under the repository's Apache License 2.0.
https://www.apache.org/licenses/LICENSE-2.0
The extraction exposes its already-proved general bound as the new reduction's
H1; it does not invoke complexity_three_pow or any unproved conjecture.
-/

open Mathoverflow75792

theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R1.H1 := by
  have one (y B : ℕ) (h : (y + 1) ^ 3 ≤ B * 3) : (y + 2) ^ 3 ≤ B * 9 := by
    rcases y with _ | _ | y <;> first | omega | nlinarith [Nat.zero_le (y ^ 3), Nat.zero_le (y ^ 2)]
  have key : ∀ {m k}, Reachable m k → m ^ 3 ≤ 3 ^ k := by
    intro m k h
    induction h with
    | one => decide
    | mul _ _ h1 h2 => rw [mul_pow, pow_add]; exact Nat.mul_le_mul h1 h2
    | @add x y a b hx hy h1 h2 =>
      obtain ⟨x, a, rfl, rfl⟩ := hx.dec
      obtain ⟨y, b, rfl, rfl⟩ := hy.dec
      have := Nat.one_le_pow a 3 (by decide)
      have := Nat.one_le_pow b 3 (by decide)
      rw [pow_add 3 (a + 1), pow_succ 3 a, pow_succ 3 b] at *
      generalize 3 ^ a = A at *
      generalize 3 ^ b = B at *
      rcases x with _ | x
      · nlinarith [one y B h2]
      rcases y with _ | y
      · nlinarith [one _ A h1]
      nlinarith [Nat.mul_le_mul h1 h2, Nat.pow_le_pow_left (show x + 1 + 1 + (y + 1 + 1) ≤ (x + 1 + 1) * (y + 1 + 1) by nlinarith) 3]
  intro m k h
  exact key h
