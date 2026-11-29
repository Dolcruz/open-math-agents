import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

namespace Erdos396TraceWitness

private def value : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: tail => p^e * value tail

private def carries (n p : ℕ) : ℕ :=
  ((Finset.Ico 1 (Nat.log p (n+n)+1)).filter (fun j => p^j ≤ n%p^j+n%p^j)).card

private def primes : List (ℕ × ℕ) → Prop
  | [] => True
  | (p,_) :: tail => p.Prime ∧ primes tail

private def checked (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,e) :: tail =>
    decide (e ≤ carries n p) &&
      decide ((p^e).Coprime (value tail)) && checked n tail

private theorem dvd_of_checked (n : ℕ) (f : List (ℕ × ℕ)) :
    primes f → checked n f = true → value f ∣ n.centralBinom := by
  induction f with
  | nil => simp [value]
  | cons pe tail ih =>
    obtain ⟨p,e⟩ := pe
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, value]
    rintro ⟨hp,hps⟩ ⟨⟨he,hcop⟩,ht⟩
    apply hcop.mul_dvd_of_dvd_of_dvd _ (ih hps ht)
    apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose hp (show n ≤ n+n by omega) (Nat.lt_succ_self _)]
    simpa [carries] using he

def n : ℕ := 53971^3 - 3*53971 + 2

private def factors : List (ℕ × ℕ) := [
  (2,7),(3,6),(5,3),(7,2),(11,1),(17,1),(29,1),(31,1),(103,2),(131,2),
  (181,1),(257,2),(643,1),(1741,1),(1861,1),(1999,1),(3943,1),(7489,1),
  (34843,1),(731509,1),(1403411,1),(1774637,1),(2020591,1),(4576717,1)]

theorem six_consecutive : n.descFactorial 6 ∣ n.centralBinom := by
  rw [show n.descFactorial 6 = value factors by decide +kernel]
  exact dvd_of_checked n factors (by norm_num [primes, factors]) (by decide +kernel)

#print axioms six_consecutive
end Erdos396TraceWitness
