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


namespace GeneratedPowerQuotient

theorem exact_identity : (118 : ℕ) ^ 5 + 1 =
    2941697 * ((6 : ℕ) ^ 5 + 1) := by norm_num

theorem smaller_admissible_input :
    PowerQuotientCertificate.leastInput 5 6 ≤ 118 := by
  exact PowerQuotientCertificate.witness_le 5 6 118 2941697
    (by norm_num) exact_identity

theorem refutation :
    ¬ (∀ t : ℕ, 1 < t →
      PowerQuotientCertificate.leastInput 5 t = t ^ 3) := by
  exact PowerQuotientCertificate.refutes_universal_formula
    5 6 118 2941697 (fun t => t ^ 3)
    (by norm_num) (by norm_num) exact_identity (by norm_num)

end GeneratedPowerQuotient
