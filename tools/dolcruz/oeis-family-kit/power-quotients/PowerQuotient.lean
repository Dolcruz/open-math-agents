import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.NormNum

/-!
Reusable exact certificates for proposed minima of power quotients.
A witness gives a smaller admissible value; no exhaustive search is needed.
-/

namespace PowerQuotientCertificate

noncomputable def leastInput (exponent n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ q : ℕ, 1 < q ∧ m ^ exponent + 1 = q * (n ^ exponent + 1)}

theorem witness_le (exponent n m q : ℕ)
    (hq : 1 < q) (heq : m ^ exponent + 1 = q * (n ^ exponent + 1)) :
    leastInput exponent n ≤ m := by
  exact Nat.sInf_le ⟨q, hq, heq⟩

theorem refutes_minimum (exponent n m q candidate : ℕ)
    (hq : 1 < q) (heq : m ^ exponent + 1 = q * (n ^ exponent + 1))
    (hlt : m < candidate) : leastInput exponent n ≠ candidate := by
  intro h
  have hle := witness_le exponent n m q hq heq
  rw [h] at hle
  exact (not_le_of_gt hlt) hle

theorem refutes_universal_formula (exponent n m q : ℕ) (candidate : ℕ → ℕ)
    (hn : 1 < n) (hq : 1 < q)
    (heq : m ^ exponent + 1 = q * (n ^ exponent + 1))
    (hlt : m < candidate n) :
    ¬ (∀ t : ℕ, 1 < t → leastInput exponent t = candidate t) := by
  intro h
  exact refutes_minimum exponent n m q (candidate n) hq heq hlt (h n hn)

end PowerQuotientCertificate
