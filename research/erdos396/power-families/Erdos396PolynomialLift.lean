import Mathlib

namespace Erdos396PolynomialLift

open Finset

/-- A negative residue forces all the upper cuts of a fixed prime-power modulus. -/
theorem negative_tail_pays {p n debt h k : ℕ} (hp : p.Prime) (hd : 0<debt)
    (con : p^h ∣ n+debt) (hk : k≤h) (small : 2*debt ≤ p^(h-k+1)) :
    p^k ∣ n.centralBinom := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mpr
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
    Nat.factorization_choose hp (show n≤n+n by omega) (Nat.lt_succ_self _)]
  simp only [Nat.add_sub_cancel_left]
  calc
    k = (Ico (h-k+1) (h+1)).card := by rw [Nat.card_Ico]; omega
    _ ≤ _ := by
      apply card_le_card
      intro a ha
      obtain ⟨lo,hi⟩ := mem_Ico.mp ha
      have half := small.trans (Nat.pow_le_pow_right hp.one_lt.le lo)
      have zero := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p (show a≤h by omega)).trans con)
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show debt<p^a by omega)] at zero
      have carry : p^a≤2*(n%p^a) := by
        by_contra! low
        rw [Nat.mod_eq_of_lt (show n%p^a+debt<p^a by omega)] at zero
        omega
      have big : p^a≤n+n := by have := Nat.mod_le n (p^a); omega
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,Nat.lt_succ_of_le
        (Nat.le_log_of_pow_le hp.one_lt big)⟩,by simpa [two_mul] using carry⟩

/-- The integer affine congruence pays b times the exponent in the original row. -/
theorem planted_prime_power {p n x e K b debt : ℕ} (hp : p.Prime) (hd : 0<debt)
    (div : p^e ∣ x) (con : x^K ∣ n+debt) (hb : b≤K)
    (small : 2*debt ≤ p^((K-b)*e+1)) : p^(b*e) ∣ n.centralBinom := by
  apply negative_tail_pays hp hd (h:=K*e)
  · rw [Nat.mul_comm K e,pow_mul]
    exact (pow_dvd_pow_of_dvd div K).trans con
  · exact Nat.mul_le_mul_right e hb
  · rwa [← Nat.sub_mul]

open Polynomial

/-- A simple root gives the invertible affine map on each next base-p digit. -/
theorem next_digit (F : ℤ[X]) (x t p : ℤ) {h : ℕ} (hh : 0<h) :
    F.eval (x+t*p^h) ≡ F.eval x+t*F.derivative.eval x*p^h [ZMOD p^(h+1)] := by
  obtain ⟨c,hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add F x (t*p^h)
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(c*t^2*p^(h-1)), ?_⟩
  rw [← hc]
  have prod : p^(h+1)*p^(h-1)=p^h*p^h := by rw [← pow_add,← pow_add]; congr 1; omega
  linear_combination c*t^2*prod

private theorem valuation_at_1684 {p : ℕ} (hp : p.Prime) :
    (1684:ℕ).centralBinom.factorization p =
    ((Ico 1 (Nat.log p 3368+1)).filter
      (fun a => p^a≤1684%p^a+1684%p^a)).card := by
  rw [Nat.centralBinom_eq_two_mul_choose,show 2*1684=3368 by decide,
    Nat.factorization_choose hp (by decide : 1684≤3368) (Nat.lt_succ_self _)]

/-- At T=5 the two inherited factors divide, while the new prime 421 fails. -/
theorem example_inherited_but_not_full :
    12 ∣ (1684:ℕ).centralBinom ∧ ¬1684*1683 ∣ (1684:ℕ).centralBinom := by
  have p2 : Nat.Prime 2 := by decide
  have p3 : Nat.Prime 3 := by decide
  have p421 : Nat.Prime 421 := by norm_num
  have two : 2^2 ∣ (1684:ℕ).centralBinom := by
    apply (p2.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
    rw [valuation_at_1684 p2]
    decide
  have three : 3^1 ∣ (1684:ℕ).centralBinom := by
    apply (p3.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
    rw [valuation_at_1684 p3]
    decide
  refine ⟨(by decide : Nat.Coprime (2^2) (3^1)).mul_dvd_of_dvd_of_dvd two three, ?_⟩
  intro full
  have dvd := (by decide : 421∣1684*1683).trans full
  have nonzero := p421.factorization_pos_of_dvd (Nat.centralBinom_pos _).ne' dvd
  rw [valuation_at_1684 p421] at nonzero
  exact (by decide : ¬ 0<((Ico 1 (Nat.log 421 3368+1)).filter
    (fun a => 421^a≤1684%421^a+1684%421^a)).card) nonzero

#print axioms negative_tail_pays
#print axioms planted_prime_power
#print axioms next_digit
#print axioms example_inherited_but_not_full

end Erdos396PolynomialLift
