import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

namespace Erdos396PrimeProducts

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

open Finset

theorem cuts_pay {p n a : ℕ} (hp : p.Prime) (slots : Finset ℕ)
    (active : ∀ j ∈ slots, 0 < j ∧ p^j ≤ 2*(n%p^j)) (many : a ≤ slots.card) :
    p^a ∣ n.centralBinom := by
  apply (hp.pow_dvd_iff_le_factorization n.centralBinom_ne_zero).mpr
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
      Nat.factorization_choose hp (show n≤n+n by omega) (Nat.lt_succ_self _)]
  apply many.trans (Finset.card_le_card ?_)
  intro j hj
  obtain ⟨hpos,hcut⟩ := active j hj
  have hsize : p^j ≤ n+n := by have := Nat.mod_le n (p^j); omega
  have hlog := Nat.le_log_of_pow_le hp.one_lt hsize
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hpos,by omega⟩,by simpa [two_mul] using hcut⟩

theorem product_pays {n e : ℕ} (bases : Finset ℕ)
    (hp : ∀ p ∈ bases, Nat.Prime p)
    (supply : ∀ p ∈ bases, p^e ∣ n.centralBinom) :
    (∏ p ∈ bases, p)^e ∣ n.centralBinom := by
  induction bases using Finset.induction_on with
  | empty => simp
  | @insert i s hnot ih =>
    rw [prod_insert hnot,mul_pow]
    have cop : i.Coprime (∏ j ∈ s, j) := Nat.coprime_prod_right_iff.mpr (fun j hj =>
      (Nat.coprime_primes (hp i (mem_insert_self ..)) (hp j (mem_insert_of_mem hj))).mpr
        (fun he => hnot (he ▸ hj)))
    exact ((cop.pow_left e).pow_right e).mul_dvd_of_dvd_of_dvd
      (supply i (mem_insert_self ..))
      (ih (fun j hj => hp j (mem_insert_of_mem hj)) (fun j hj => supply j (mem_insert_of_mem hj)))

theorem entire_row {n c d b : ℕ} (bases : Finset ℕ) (slots : ℕ → Finset ℕ)
    (pr : ∀ p ∈ bases, Nat.Prime p)
    (cuts : ∀ p ∈ bases, ∀ j ∈ slots p, 0 < j ∧ p^j ≤ 2*(n%p^j))
    (many : ∀ p ∈ bases, d*b ≤ (slots p).card)
    (fixed : c^b ∣ n.centralBinom) (cop : c.Coprime (∏ p ∈ bases, p)) :
    (c*(∏ p ∈ bases, p)^d)^b ∣ n.centralBinom := by
  rw [mul_pow,← pow_mul]
  exact ((cop.pow_left b).pow_right (d*b)).mul_dvd_of_dvd_of_dvd fixed
    (product_pays bases pr (fun p hp => cuts_pay (pr p hp) (slots p) (cuts p hp) (many p hp)))

/-- The initial e cuts are unavailable at a prime power in a downward shift. -/
theorem necessary_size {p n i e a v : ℕ} (hp : p.Prime) (small : 2*i<p)
    (row : n=p^e*v+i) (ha : 0<a) (paid : p^a ∣ n.centralBinom) :
    p^(e+a) ≤ 2*n := by
  have count := (hp.pow_dvd_iff_le_factorization n.centralBinom_ne_zero).mp paid
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
      Nat.factorization_choose hp (show n≤n+n by omega) (Nat.lt_succ_self _)] at count
  have sub : (Ico 1 (Nat.log p (n+n)+1)).filter
       (fun j => p^j ≤ n%p^j+(n+n-n)%p^j) ⊆ Ico (e+1) (Nat.log p (n+n)+1) := by
    intro j hj
    obtain ⟨hj,hc⟩ := mem_filter.mp hj
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hj
    apply mem_Ico.mpr
    refine ⟨?_,hhi⟩
    by_contra! h
    have hjp : p ≤ p^j := by
      simpa using Nat.pow_le_pow_right hp.pos hlo
    have hd : p^j ∣ p^e*v := dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    have hm : n%p^j=i := by
      rw [row,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)]
    simp only [Nat.add_sub_cancel_left,hm] at hc
    omega
  have hb := count.trans (card_le_card sub)
  simp only [Nat.card_Ico] at hb
  have hlog : e+a ≤ Nat.log p (n+n) := by omega
  have hn : n+n ≠ 0 := by
    intro hz
    simp [hz] at hlog
    omega
  simpa only [two_mul] using (Nat.pow_le_of_le_log hn hlog)

theorem support_bound {n i b c : ℕ} (bases : Finset ℕ) (exp : ℕ → ℕ) (hb : 0<b)
    (hp : ∀ p ∈ bases, p.Prime ∧ 2*i<p ∧ 0<exp p)
    (row : n=c*(∏ p ∈ bases, p^exp p)+i)
    (paid : (n-i)^b ∣ n.centralBinom) :
    (n-i)^(b+1) ≤ c^(b+1)*(2*n)^bases.card := by
  have split : n-i=c*(∏ p ∈ bases, p^exp p) := by omega
  have bound (p : ℕ) (h : p ∈ bases) : (p^exp p)^(b+1) ≤ 2*n := by
    obtain ⟨pr,small,pos⟩ := hp p h
    have dv : p^exp p ∣ n-i := by
      rw [split]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q^exp q) h) c
    have cut : p^(exp p*b) ∣ n.centralBinom := by
      rw [pow_mul]
      exact (pow_dvd_pow_of_dvd dv b).trans paid
    obtain ⟨w,hw⟩ := dv
    have hn : n=p^exp p*w+i := by omega
    have hbound := necessary_size pr small hn (Nat.mul_pos pos hb) cut
    simpa only [← pow_mul,Nat.mul_add,Nat.mul_one,Nat.add_comm (exp p*b)] using hbound
  rw [split,mul_pow,← Finset.prod_pow]
  apply Nat.mul_le_mul_left
  simpa using Finset.prod_le_prod (s := bases) (g := fun _ => 2*n)
    (fun p _ => Nat.zero_le ((p^exp p)^(b+1))) bound

theorem minimal_three_prime_example :
    let N := ((349*443*467 : ℕ)^2)
    N^2 ∣ N.centralBinom := by
  let N := ((349*443*467 : ℕ)^2)
  let fs : List (ℕ × ℕ) := [(349,4),(443,4),(467,4)]
  change N^2 ∣ N.centralBinom
  rw [show N^2=value fs by decide +kernel]
  exact dvd_of_checked N fs (by norm_num [fs,primes]) (by decide +kernel)

def x : ℕ := 51435 * 37 * 53 * 67 * 71
def n : ℕ := x^2

/-- Exact second-cut asymmetry for the s=1, h=70 quadratic branch. -/
theorem second_cuts {p q d a c N : ℕ} (pp : 0<p) (gap : 0<d)
    (ratio : q<2*p) (step : q=p+6*d)
    (psq : p^2=6*a+1) (qsq : q^2=6*c+1)
    (row : 6*N=p*q*(35*p*q+1)) :
    2*(N%p^2)<p^2 ∧ q^2≤2*(N%q^2) := by
  have left : N = p^2*(35*c+6)+p*d := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<6)
    calc
      6*N = 35*q^2*p^2+p*q := by rw [row]; ring
      _ = 6*(p^2*(35*c+6)+p*d) := by rw [qsq,step]; ring
  have right : N = q^2*(35*a+5)+q*(p+5*d) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<6)
    calc
      6*N = 35*p^2*q^2+p*q := by rw [row]; ring
      _ = 6*(q^2*(35*a+5)+q*(p+5*d)) := by rw [psq,step]; ring
  have pos : 0<q := by omega
  have smp := Nat.mul_lt_mul_of_pos_left (show d<p by omega) pp
  have smq := Nat.mul_lt_mul_of_pos_left (show p+5*d<q by omega) pos
  constructor
  · rw [left,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by simpa [pow_two] using smp)]
    have h := Nat.mul_lt_mul_of_pos_left (show 2*d<p by omega) pp
    nlinarith only [h]
  · rw [right,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by simpa [pow_two] using smq)]
    have h := Nat.mul_le_mul_left q (show q≤2*(p+5*d) by omega)
    nlinarith only [h]

private theorem factorization_eq_carries (N p : ℕ) (hp : p.Prime) :
    N.centralBinom.factorization p = carries N p := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
    Nat.factorization_choose hp (show N≤N+N by omega) (Nat.lt_succ_self _)]
  simp [carries]

theorem near_pair_values :
    [(1033,1039,6719679254367),(1609,1627,39976428610093),
      (1409,1427,23582331096893),(1039,1051,6955900042704)].map
      (fun (p,q,N) => (Nat.factorization (Nat.centralBinom N) p,
                         Nat.factorization (Nat.centralBinom N) q)) =
      [(1,2),(1,3),(2,2),(2,3)] := by
  simp only [List.map_cons,List.map_nil]
  repeat rw [factorization_eq_carries _ _ (by norm_num)]
  decide +kernel

private def factors : List (ℕ × ℕ) := [
  (2,12),(3,16),(5,4),(7,2),(13,2),(19,2),(37,4),(41,2),(47,2),(53,4),
  (67,4),(71,4),(127,4),(241,2),(457,2),(2389,2),(8543,2),(16903,2),
  (27919,2),(42463,2),(328639,2),(16790671,2)]

theorem three_rows_squared : (n.descFactorial 3)^2 ∣ n.centralBinom := by
  rw [show (n.descFactorial 3)^2 = value factors by decide +kernel]
  exact dvd_of_checked n factors (by norm_num [primes,factors]) (by decide +kernel)

theorem four_large_bases :
    ∀ p ∈ ([37,53,67,71] : List ℕ),
      4 ≤ ((Icc 3 7).filter (fun j => p^j ≤ 2*(n%p^j))).card := by decide +kernel

#print axioms cuts_pay
#print axioms product_pays
#print axioms entire_row
#print axioms three_rows_squared
#print axioms four_large_bases
#print axioms second_cuts
#print axioms near_pair_values
#print axioms necessary_size
#print axioms support_bound
#print axioms minimal_three_prime_example
end Erdos396PrimeProducts
