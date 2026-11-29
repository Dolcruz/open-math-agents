import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

namespace Erdos396WindowCapacity
open Nat Finset

private theorem mulVal {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (a*b).factorization p = a.factorization p + b.factorization p := by
  simp [Nat.factorization_mul ha hb]

theorem binary_supply (n : ℕ) : n.centralBinom.factorization 2 = (Nat.digits 2 n).sum := by
  have hfac := Nat.add_choose_mul_factorial_mul_factorial n n
  change (n+n).choose n * n.factorial * n.factorial = (n+n).factorial at hfac
  rw [← two_mul] at hfac
  change n.centralBinom * n.factorial * n.factorial = (2*n).factorial at hfac
  have h := congrArg (fun a : ℕ => a.factorization 2) hfac
  simp only [mulVal (Nat.mul_ne_zero (Nat.centralBinom_ne_zero n) n.factorial_ne_zero)
    n.factorial_ne_zero, mulVal (Nat.centralBinom_ne_zero n) n.factorial_ne_zero,
    Nat.factorization_factorial_mul Nat.prime_two] at h
  have hL := Nat.sub_one_mul_factorization_factorial (n:=n) Nat.prime_two
  have hd := Nat.digit_sum_le 2 n
  omega

theorem binary_demand {n l : ℕ} (hl : l ≤ n) :
    (n.descFactorial l).factorization 2 + (Nat.digits 2 n).sum =
      l + (Nat.digits 2 (n-l)).sum := by
  have hf := Nat.factorial_mul_descFactorial hl
  have pos : n.descFactorial l ≠ 0 := fun h => by rw [h, Nat.mul_zero] at hf; exact n.factorial_ne_zero hf.symm
  have hv := congrArg (fun a : ℕ => a.factorization 2) hf
  simp only [mulVal (n-l).factorial_ne_zero pos] at hv
  have a := Nat.sub_one_mul_factorization_factorial (n:=n) Nat.prime_two
  have b := Nat.sub_one_mul_factorization_factorial (n:=n-l) Nat.prime_two
  have ha := Nat.digit_sum_le 2 n
  have hb := Nat.digit_sum_le 2 (n-l)
  omega

theorem binary_test {n l : ℕ} (b : ℕ) (hl : l ≤ n) :
    b*(n.descFactorial l).factorization 2 ≤ n.centralBinom.factorization 2 ↔
      b*(l+(Nat.digits 2 (n-l)).sum) ≤ (b+1)*(Nat.digits 2 n).sum := by
  rw [binary_supply, ← binary_demand hl, Nat.mul_add, Nat.add_mul, one_mul]
  omega

/-- Moving a multiple of p fewer than p/2 positions preserves its binomial valuation. -/
theorem intrinsic_transfer {p x : ℕ} (hx : p ∣ x) (i : ℕ) (hi : 2*i<p) :
    (x+i).centralBinom.factorization p = x.centralBinom.factorization p := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : ¬ p ∣ x+i+1 := by
      rw [Nat.add_assoc, Nat.dvd_add_right hx]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have h2 : ¬ p ∣ 2*(x+i)+1 := by
      rw [Nat.mul_add, Nat.add_assoc, Nat.dvd_add_right (dvd_mul_of_dvd_right hx 2)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have h3 : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hv := congrArg (fun a : ℕ => a.factorization p) (Nat.succ_mul_centralBinom_succ (x+i))
    simp only [mulVal (Nat.succ_ne_zero _) (Nat.centralBinom_ne_zero _),
      mulVal (Nat.mul_ne_zero (by decide : (2:ℕ) ≠ 0) (Nat.succ_ne_zero _)) (Nat.centralBinom_ne_zero _),
      mulVal (by decide : (2:ℕ) ≠ 0) (Nat.succ_ne_zero _), Nat.factorization_eq_zero_of_not_dvd h1,
      Nat.factorization_eq_zero_of_not_dvd h2, Nat.factorization_eq_zero_of_not_dvd h3, zero_add] at hv
    exact hv.trans (ih (by omega))

theorem dvd_of_square_cut {p n : ℕ} (hp : p.Prime) (hc : p^2 ≤ 2*(n%p^2)) :
    p ∣ n.centralBinom := by
  have hpos : p^2 ≤ n+n := by have := Nat.mod_le n (p^2); omega
  have hlog : 2 ≤ Nat.log p (n+n) := Nat.le_log_of_pow_le hp.one_lt hpos
  have one : 1 ≤ n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
      Nat.factorization_choose hp (show n≤n+n by omega) (Nat.lt_succ_self _)]
    simp only [Nat.add_sub_cancel_left]
    apply Finset.card_pos.mpr
    exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by decide, by omega⟩, by omega⟩⟩
  simpa using (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mpr one

/-- Each side of the balanced prime matching gets a carry at its square. -/
theorem balanced_edge {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp1 : 3*p^2 ≤ 2*n) (hp2 : n < 2*p^2) (hq1 : n < q^2) (hq2 : q^2 ≤ 2*n) :
    p*q ∣ n.centralBinom := by
  apply ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd
  · apply dvd_of_square_cut hp
    have hd : p^2 ≤ n := by omega
    rw [Nat.mod_eq_sub_mod hd, Nat.mod_eq_of_lt (by omega)]
    omega
  · apply dvd_of_square_cut hq
    rwa [Nat.mod_eq_of_lt hq1]

/-- A prime exceeding both the available shift and the square-root scale cannot be paid. -/
theorem oversize_obstruction {p x i : ℕ} (hp : p.Prime) (hx : p ∣ x)
    (hi : 2*i < p) (hg : 2*x < p^2) : ¬ p ∣ (x+i).centralBinom := by
  have hz : x.centralBinom.factorization p = 0 := by
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
      Nat.factorization_choose hp (show x≤x+x by omega) (Nat.lt_succ_self _)]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hj,hcut⟩ := Finset.mem_filter.mp hj
    have hi1 := (Finset.mem_Ico.mp hj).1
    have hi2 := (Finset.mem_Ico.mp hj).2
    have hlog : Nat.log p (x+x) < 2 := Nat.log_lt_of_lt_pow' (by omega) (by omega)
    have : j = 1 := by omega
    subst j
    simp [Nat.mod_eq_zero_of_dvd hx] at hcut
    omega
  intro h
  have hv := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero (x+i)) h
  rw [intrinsic_transfer hx i hi,hz] at hv
  omega

private theorem square_only {p m : ℕ} (hp : p.Prime) (hm : p ∣ m) (size : 2*m < p^3) :
    p ∣ m.centralBinom ↔ p^2 ≤ 2*(m%p^2) := by
  refine ⟨?_, dvd_of_square_cut hp⟩
  intro h
  have hv := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero m) h
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
    Nat.factorization_choose hp (show m≤m+m by omega) (Nat.lt_succ_self _)] at hv
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hv
  obtain ⟨hj,cut⟩ := Finset.mem_filter.mp hj
  have ⟨a,b⟩ := Finset.mem_Ico.mp hj
  have lt3 : Nat.log p (m+m) < 3 := Nat.log_lt_of_lt_pow' (by omega) (by omega)
  rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
  · have positive := hp.pos
    simp [Nat.mod_eq_zero_of_dvd hm] at cut
    omega
  · simpa [two_mul] using cut

/-- Exact ratio criterion for simultaneously paying two distinct primes at their product. -/
theorem balanced_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hlt : p < q) :
    p*q ∣ (p*q).centralBinom ↔ 3*p ≤ 2*q ∧ q ≤ 2*p := by
  have cop := (Nat.coprime_primes hp hq).mpr hlt.ne
  have hq0 : q ∣ p*q := dvd_mul_left _ _
  have hp0 : p ∣ p*q := dvd_mul_right _ _
  have qtest := square_only hq hq0 (by nlinarith [Nat.mul_le_mul_right (q*q) (show 2≤q by omega), Nat.mul_lt_mul_of_pos_right hlt hq.pos])
  have qmod : p*q % q^2 = p*q := Nat.mod_eq_of_lt (by nlinarith [Nat.mul_lt_mul_of_pos_right hlt hq.pos])
  rw [qmod] at qtest
  have qupper : q ∣ (p*q).centralBinom ↔ q ≤ 2*p := by
    rw [qtest, pow_two, ← Nat.mul_assoc]
    exact mul_le_mul_iff_of_pos_right hq.pos
  by_cases large : q ≤ 2*p
  · have psize : 2*(p*q) < p^3 := by
      nlinarith [Nat.mul_le_mul_left p large, Nat.mul_le_mul_right (p*p) hp5,
        Nat.mul_pos hp.pos hp.pos]
    have ptest := square_only hp hp0 psize
    have prodlt : p*q < 2*p^2 := by
      have hne : q ≠ 2*p := by
        rintro rfl
        have := (Nat.dvd_prime hq).mp (show p ∣ 2*p from dvd_mul_left _ _)
        omega
      nlinarith [Nat.mul_lt_mul_of_pos_left (show q<2*p by omega) hp.pos]
    have pd : p^2 ≤ p*q := by nlinarith [Nat.mul_le_mul_left p hlt.le]
    rw [Nat.mod_eq_sub_mod pd, Nat.mod_eq_of_lt (by omega)] at ptest
    have pcrit : p^2 ≤ 2*(p*q-p^2) ↔ 3*p ≤ 2*q := by
      have h := Nat.sub_add_cancel pd
      have eq : (3*p)*p ≤ (2*q)*p ↔ 3*p ≤ 2*q := mul_le_mul_iff_of_pos_right hp.pos
      constructor
      · intro ht
        apply eq.mp
        nlinarith
      · intro ht
        have := eq.mpr ht
        nlinarith
    rw [pcrit] at ptest
    exact ⟨fun h => ⟨ptest.mp (hp0.trans h),large⟩,
      fun h => cop.mul_dvd_of_dvd_of_dvd (ptest.mpr h.1) (qupper.mpr large)⟩
  · exact ⟨fun h => (large (qupper.mp (hq0.trans h))).elim,fun h => (large h.2).elim⟩

#print axioms balanced_iff
#print axioms oversize_obstruction
#print axioms binary_supply
#print axioms binary_demand
#print axioms binary_test
#print axioms intrinsic_transfer
#print axioms balanced_edge
end Erdos396WindowCapacity
