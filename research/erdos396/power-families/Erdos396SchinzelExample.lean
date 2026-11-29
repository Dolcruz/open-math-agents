import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

namespace Erdos396SchinzelExample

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

def t : ℕ := 61391
def n : ℕ := (t^2 - 1)/840

private def factors : List (ℕ × ℕ) :=
  [(2,3),(3,1),(5,1),(37,1),(1097,1),(83,1),(1279,1),(877,1),(487,1),(409,1)]

theorem three_consecutive : n.descFactorial 3 ∣ n.centralBinom := by
  rw [show n.descFactorial 3 = value factors by decide +kernel]
  exact dvd_of_checked n factors (by norm_num [primes, factors]) (by decide +kernel)

theorem phase_margins : ([56,740,48,70,126,150] : List ℕ).map (fun h => h^2 % 840) =
    [616,760,624,700,756,660] := by decide

#print axioms three_consecutive
#print axioms phase_margins
end Erdos396SchinzelExample
