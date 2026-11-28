import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! If an odd perfect number at most 10^1500 avoids 3, 5, and 7, then it is
divisible by 11^6 * 13^4 * 17^2 * 19^4 * 23^4. Five divisor-sum certificates force the
five primes. The product of the certified cofactors divides the part of the
candidate supported outside the table and outside the primes up to 32768.
All bounds use integer arithmetic. -/

open Nat ArithmeticFunction Finset

namespace SmallPrimeLedger
structure LucasRow where
  prime : ℕ
  base : ℕ
  factors : List ℕ

def lucasOK (known : List ℕ) (r : LucasRow) : Bool :=
  decide (r.factors.prod = r.prime-1) &&
  decide (npowBinRec (r.prime-1) (r.base : ZMod r.prime) = 1) &&
  r.factors.all (fun q => decide (q ∈ known ∧
    npowBinRec ((r.prime-1)/q) (r.base : ZMod r.prime) ≠ 1))

lemma binpow {M : Type*} [Monoid M] (k : ℕ) (x : M) : npowBinRec k x = x^k := by
  induction k with
  | zero => rw [npowBinRec_zero, pow_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

lemma prime_mem_of_dvd_list {q : ℕ} (hq : q.Prime) (xs : List ℕ)
    (hxs : ∀ x ∈ xs, Nat.Prime x) (hd : q ∣ xs.prod) : q ∈ xs := by
  induction xs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons a xs ih =>
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hxs a (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hxs x (by simp [hx])) h))

lemma lucasOK_sound {known : List ℕ} (prev : ∀ p ∈ known, Nat.Prime p)
    {r : LucasRow} (ok : lucasOK known r = true) : r.prime.Prime := by
  simp only [lucasOK, Bool.and_eq_true, decide_eq_true_eq, binpow] at ok
  apply lucas_primality r.prime (r.base : ZMod r.prime) ok.1.2
  intro q hq hd
  have allp (x : ℕ) (hx : x ∈ r.factors) := of_decide_eq_true (List.all_eq_true.mp ok.2 x hx)
  rw [← ok.1.1] at hd
  exact (allp q (prime_mem_of_dvd_list hq r.factors (fun x hx => prev x (allp x hx).1) hd)).2

def chainOK (known : List ℕ) : List LucasRow → Bool
  | [] => true
  | r :: tail => lucasOK known r && chainOK (r.prime :: known) tail

theorem chain_sound (rs : List LucasRow) (known : List ℕ) (prev : ∀ p ∈ known, Nat.Prime p)
    (ok : chainOK known rs = true) : ∀ p ∈ rs.map LucasRow.prime, Nat.Prime p := by
  induction rs generalizing known with
  | nil => simp
  | cons r rs ih =>
    rw [chainOK, Bool.and_eq_true] at ok
    have hr := lucasOK_sound prev ok.1
    intro p hp
    simp only [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | ht
    · exact hr
    · apply ih (r.prime :: known) _ ok.2 p ht
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact hr
      · exact prev x h

end SmallPrimeLedger


namespace PrimeFlow

def share (p : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  ((xs.filter (fun x => x.1 == p)).map Prod.snd).sum

lemma distributed (s : Finset ℕ) (xs : List (ℕ × ℕ)) :
    (∑ p ∈ s, share p xs) ≤ (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp [share]
  | cons x xs ih =>
    have step (p : ℕ) : share p (x :: xs) = (if x.1 = p then x.2 else 0) + share p xs := by
      by_cases h : x.1 = p <;> simp [share, h]
    simp only [step, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    by_cases h : x.1 ∈ s <;> simp [h]

def charge (s : Finset ℕ) (incoming : ℕ → List (ℕ × ℕ)) (p : ℕ) :=
  ∑ q ∈ s, share p (incoming q)

lemma balanced (s : Finset ℕ) (incoming : ℕ → List (ℕ × ℕ)) :
    (∑ p ∈ s, charge s incoming p) ≤ ∑ q ∈ s, ((incoming q).map Prod.snd).sum := by
  unfold charge
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun q _ => distributed s (incoming q)

lemma key_budget (ks : List ℕ) (w : ℕ → ℕ) :
    (∑ p ∈ ks.toFinset, w p) ≤ (ks.map w).sum := by
  induction ks with
  | nil => simp
  | cons p ks ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : p ∈ ks.toFinset
    · rw [Finset.insert_eq_of_mem h]
      omega
    · rw [Finset.sum_insert h]
      omega

end PrimeFlow

namespace RatioBound

def value : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (value bs)

lemma value_bits (h : ℕ) : value h.bits = h := by
  induction h using Nat.binaryRec' with
  | zero => simp [value]
  | bit b n h ih => simp [Nat.bits_append_bit _ _ h, value, ih]

def roundUp (x y : ℕ) := x / y + 1

lemma rounded (x : ℕ) {y : ℕ} (hy : 0 < y) : x ≤ roundUp x y * y := by
  have hr := Nat.mod_lt x hy
  have hd := Nat.mod_add_div x y
  unfold roundUp
  rw [Nat.add_mul, one_mul, Nat.mul_comm (x/y) y]
  omega

/-- A fixed-point upper bound for D times a rational power, rounded upwards at each step. -/
def upper (D a b : ℕ) : List Bool → ℕ
  | [] => D
  | digit :: bs =>
    let square := roundUp ((upper D a b bs)^2) D
    if digit then roundUp (square*a) b else square

lemma upper_sound {D a b : ℕ} (hD : 0 < D) (hb : 0 < b) (bs : List Bool) :
    D*a^value bs ≤ upper D a b bs * b^value bs := by
  induction bs with
  | nil => simp [value, upper]
  | cons digit bs ih =>
    let r := upper D a b bs
    let s := roundUp (r^2) D
    have sq : D*a^(2*value bs) ≤ s*b^(2*value bs) := by
      apply Nat.le_of_mul_le_mul_left (c := D) _ hD
      calc
        _ = (D*a^value bs)^2 := by rw [Nat.mul_comm 2 _, pow_mul]; ring
        _ ≤ (r*b^value bs)^2 := Nat.pow_le_pow_left ih 2
        _ = r^2*(b^value bs)^2 := mul_pow ..
        _ ≤ (s*D)*(b^value bs)^2 := Nat.mul_le_mul_right _ (rounded _ hD)
        _ = _ := by rw [Nat.mul_comm 2 _, pow_mul]; ring
    cases digit with
    | false => simpa [upper, value, Nat.bit, s, r] using sq
    | true =>
      change D*a^(2*value bs+1) ≤ roundUp (s*a) b * b^(2*value bs+1)
      rw [pow_succ, pow_succ, ← Nat.mul_assoc]
      calc
        _ ≤ s*b^(2*value bs)*a := Nat.mul_le_mul_right a sq
        _ = s*a*b^(2*value bs) := by ac_rfl
        _ ≤ (roundUp (s*a) b * b)*b^(2*value bs) := Nat.mul_le_mul_right _ (rounded _ hb)
        _ = _ := by ac_rfl

def denominator : ℕ := 2^256

lemma sound (a b h X Y : ℕ) (hb : 0 < b)
    (check : X*upper denominator a b h.bits ≤ Y*denominator) : X*a^h ≤ Y*b^h := by
  have hi := upper_sound (D := denominator) (a := a) (by decide) hb h.bits
  rw [value_bits] at hi
  apply Nat.le_of_mul_le_mul_right (c := denominator) _ (by decide)
  calc
    _ = X*(denominator*a^h) := by ac_rfl
    _ ≤ X*(upper denominator a b h.bits*b^h) := Nat.mul_le_mul_left X hi
    _ = (X*upper denominator a b h.bits)*b^h := by ac_rfl
    _ ≤ (Y*denominator)*b^h := Nat.mul_le_mul_right _ check
    _ = _ := by ac_rfl

end RatioBound

namespace OddPerfectTail

theorem monotone_ratio {B p h C : ℕ} (hB : 2 ≤ B) (hp : B ≤ p)
    (initial : B^h ≤ C*(B-1)^h) : p^h ≤ C*(p-1)^h := by
  have cross : p*(B-1) ≤ B*(p-1) := by
    have a : B-1+1 = B := by omega
    have b : p-1+1 = p := by omega
    nlinarith only [congrArg (p*·) a, congrArg (B*·) b, hp]
  apply Nat.le_of_mul_le_mul_right (c := (B-1)^h) _ (pow_pos (by omega) _)
  calc
    _ = (p*(B-1))^h := (mul_pow ..).symm
    _ ≤ (B*(p-1))^h := Nat.pow_le_pow_left cross h
    _ = B^h*(p-1)^h := mul_pow ..
    _ ≤ (C*(B-1)^h)*(p-1)^h := Nat.mul_le_mul_right _ initial
    _ = _ := by ac_rfl

/-- Above the cutoff, an exponent at least two already pays for the squared
cutoff. At exponent one the prime has even divisor sum and receives the bonus. -/
theorem outside_bound {p e h B A s v : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) (hB : 2 ≤ B) (hlarge : B ≤ p) (paid : B ≤ 2^A)
    (initial : B^h ≤ B^2*(B-1)^h)
    (bonus : (if 2 ∣ sigma 1 (p^e) then A else 0) ≤ v) :
    (p^e)^s * p^h ≤ 2^v * (p^e)^(s+1) * (p-1)^h := by
  have cost : B^2 ≤ 2^v*p^e := by
    by_cases h : e=1
    · subst e
      have evenSum : 2 ∣ sigma 1 (p^1) := by
        rw [sigma_one_apply_prime_pow hp]
        obtain ⟨j,hj⟩ := hp.odd_of_ne_two hp2
        simp [Finset.sum_range_succ]
        omega
      rw [if_pos evenSum] at bonus
      simpa only [pow_two, pow_one] using
        Nat.mul_le_mul (paid.trans (Nat.pow_le_pow_right (by decide) bonus)) hlarge
    · have he2 : 2 ≤ e := by omega
      exact (Nat.pow_le_pow_left hlarge 2).trans ((Nat.pow_le_pow_right hp.pos he2).trans
        (Nat.le_mul_of_pos_left _ (by positivity)))
  calc
    _ ≤ (p^e)^s * (B^2*(p-1)^h) := Nat.mul_le_mul_left _ (monotone_ratio hB hlarge initial)
    _ ≤ (p^e)^s * ((2^v*p^e)*(p-1)^h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cost)
    _ = _ := by rw [pow_succ]; ac_rfl

end OddPerfectTail


namespace OddPerfectResidual

def outside (n E p : ℕ) := if p ∣ E then 1 else p ^ n.factorization p

theorem residual_divides {n E : ℕ} (hn : n ≠ 0) (htwo : 2 ∣ E)
    (hs : sigma 1 n = 2*n) (c : ℕ → ℕ)
    (h : ∀ p ∈ n.primeFactors, c p ∣ sigma 1 (p^n.factorization p) ∧ (c p).Coprime E) :
    (∏ p ∈ n.primeFactors, c p) ∣ ∏ p ∈ n.primeFactors, outside n E p := by
  let inside (p : ℕ) := if p ∣ E then p^n.factorization p else 1
  have hsplit : (∏ p ∈ n.primeFactors, inside p) * (∏ p ∈ n.primeFactors, outside n E p) = n := by
    calc
      _ = ∏ p ∈ n.primeFactors, p^n.factorization p := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro p _
        by_cases hp : p ∣ E <;> simp [inside, outside, hp]
      _ = n := Nat.prod_factorization_pow_eq_self hn
  have hf : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p) :=
    isMultiplicative_sigma.multiplicative_factorization _ hn
  have htot : (∏ p ∈ n.primeFactors, c p) ∣ 2*n := by
    rw [← hs, hf]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => (h p hp).1)
  have hcop : (∏ p ∈ n.primeFactors, c p).Coprime E :=
    Nat.Coprime.prod_left fun p hp => (h p hp).2
  have hdn := (hcop.coprime_dvd_right htwo).dvd_of_dvd_mul_left htot
  have hinside : (∏ p ∈ n.primeFactors, c p).Coprime (∏ p ∈ n.primeFactors, inside p) := by
    apply Nat.Coprime.prod_right
    intro p _
    by_cases hp : p ∣ E
    · simpa [inside,hp] using (hcop.coprime_dvd_right hp).pow_right (n.factorization p)
    · simp [inside,hp]
  exact hinside.dvd_of_dvd_mul_left (hsplit.symm ▸ hdn)

theorem residual_budget {n E : ℕ} (hn : n ≠ 0) (htwo : 2 ∣ E) (hs : sigma 1 n = 2*n)
    (c gain : ℕ → ℕ)
    (h : ∀ p ∈ n.primeFactors, c p ∣ sigma 1 (p^n.factorization p) ∧
      (c p).Coprime E ∧ 2^(gain p) ≤ (c p)^31) :
    2^(∑ p ∈ n.primeFactors, gain p) ≤ (∏ p ∈ n.primeFactors, outside n E p)^31 := by
  have hd := residual_divides hn htwo hs c (fun p hp => ⟨(h p hp).1, (h p hp).2.1⟩)
  have hpos : 0 < ∏ p ∈ n.primeFactors, outside n E p := by
    apply Finset.prod_pos
    intro p hp
    have hpp := (Nat.prime_of_mem_primeFactors hp).pos
    unfold outside
    split_ifs <;> positivity
  calc
    _ = ∏ p ∈ n.primeFactors, 2^(gain p) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ p ∈ n.primeFactors, (c p)^31 := Finset.prod_le_prod' (fun p hp => (h p hp).2.2)
    _ = (∏ p ∈ n.primeFactors, c p)^31 := Finset.prod_pow _ _ _
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_of_dvd hpos hd) 31

lemma weighted_component {p e h X Y : ℕ} (hp : p.Prime)
    (bound : X*p^h ≤ Y*(p-1)^h) :
    X*(sigma 1 (p^e))^h ≤ Y*(p^e)^h := by
  have hs : sigma 1 (p^e) * (p-1) ≤ p^e*p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le, pow_succ]
    omega
  refine Nat.le_of_mul_le_mul_right (c := (p-1)^h) ?_ (pow_pos (by have := hp.two_le; omega) _)
  calc
    _ = X * (sigma 1 (p^e) * (p-1))^h := by rw [mul_pow, mul_assoc]
    _ ≤ X * (p^e*p)^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs h)
    _ = (X*p^h)*(p^e)^h := by rw [mul_pow]; ring
    _ ≤ (Y*(p-1)^h)*(p^e)^h := Nat.mul_le_mul_right _ bound
    _ = _ := by ac_rfl

theorem combine {n E k : ℕ} (hn : n ≠ 0) (w charge refund gain : ℕ → ℕ)
    (balanced : ∑ p ∈ n.primeFactors, charge p ≤ ∑ p ∈ n.primeFactors, refund p)
    (paid : 2^(∑ p ∈ n.primeFactors, gain p) ≤ (∏ p ∈ n.primeFactors, outside n E p)^31)
    (localBound : ∀ p ∈ n.primeFactors,
      (2^(refund p)*(outside n E p)^31)*p^(32*k) ≤
        (2^(w p+charge p+gain p)*(p^n.factorization p)^32)*(p-1)^(32*k)) :
    (sigma 1 n)^(32*k) ≤ 2^(∑ p ∈ n.primeFactors, w p)*n^32*n^(32*k) := by
  have hsize : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := prod_factorization_pow_eq_self hn
  have hsig : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p) :=
    isMultiplicative_sigma.multiplicative_factorization _ hn
  have hm := Finset.prod_le_prod' (s := n.primeFactors)
    (fun p hp => weighted_component (e := n.factorization p) (prime_of_mem_primeFactors hp) (localBound p hp))
  simp only [pow_add, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow, hsize, ← hsig] at hm
  have compare := Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0 < 2) balanced) paid
  let scale : ℕ := (2^(∑ p ∈ n.primeFactors, charge p))*(2^(∑ p ∈ n.primeFactors, gain p))
  apply Nat.le_of_mul_le_mul_left (c := scale) _ (by dsimp [scale]; positivity)
  calc
    _ ≤ _ := Nat.mul_le_mul_right ((sigma 1 n)^(32*k)) compare
    _ ≤ _ := hm.trans_eq (by dsimp [scale]; ac_rfl)

end OddPerfectResidual

namespace ResidualBound

open Nat ArithmeticFunction Finset SmallPrimeLedger

lemma tail_bound {p t k : ℕ} (ht : 2 ≤ t) (hp : t ≤ p)
    (h : t ^ k ≤ t * (t - 1) ^ k) : p ^ k ≤ p * (p - 1) ^ k := by
  have hcross : p * (t - 1) ≤ t * (p - 1) := by
    have ht' : t - 1 + 1 = t := by omega
    have hp' : p - 1 + 1 = p := by omega
    nlinarith only [congrArg (p * ·) ht', congrArg (t * ·) hp', hp]
  refine Nat.le_of_mul_le_mul_right (c := (t - 1) ^ k) ?_ (pow_pos (by omega) _)
  calc
    _ = (p * (t - 1)) ^ k := (mul_pow ..).symm
    _ ≤ (t * (p - 1)) ^ k := Nat.pow_le_pow_left hcross _
    _ = t ^ k * (p - 1) ^ k := mul_pow ..
    _ ≤ (t * (t - 1) ^ k) * (p - 1) ^ k := Nat.mul_le_mul_right _ h
    _ ≤ (p * (t - 1) ^ k) * (p - 1) ^ k := by gcongr
    _ = _ := by ac_rfl

def sieve (p : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59].all
    (fun d => decide (d ≤ 1 ∨ p ≤ d ∨ ¬ d ∣ p))

lemma sieve_prime {p : ℕ} (hp : p.Prime) : sieve p = true := by
  apply List.all_eq_true.mpr
  intro d _
  apply decide_eq_true
  by_cases hd : d ∣ p
  · rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  · exact Or.inr (Or.inr hd)


lemma factor_divisor_sum {n p : ℕ} (hn : n ≠ 0) (hp : Nat.Prime p) :
    sigma 1 (p ^ n.factorization p) ∣ sigma 1 n := by
  have hc := (coprime_ordCompl hp hn).pow_left (n.factorization p)
  have hm := isMultiplicative_sigma (k := 1) |>.map_mul_of_coprime hc
  rw [ordProj_mul_ordCompl_eq_self n p] at hm
  rw [hm]
  exact Nat.dvd_mul_right _ _

lemma at_most_one_even {n : ℕ} (hn : n ≠ 0) (h4 : ¬ 4 ∣ sigma 1 n) :
    (n.primeFactors.filter fun p => 2 ∣ sigma 1 (p ^ n.factorization p)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp, hp2⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq, hq2⟩ := Finset.mem_filter.mp hq
  by_contra hne
  apply h4
  have hf : sigma 1 n = ∏ r ∈ n.primeFactors, sigma 1 (r ^ n.factorization r) :=
    isMultiplicative_sigma.multiplicative_factorization _ hn
  rw [hf]
  have hsub : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  simpa [hne] using Nat.mul_dvd_mul hp2 hq2



structure ExponentCase where
  witnesses : List ℕ
  part : ℕ
  gain : ℕ

def trivialCase : ExponentCase := ⟨[], 1, 0⟩

structure Row where
  weight : ℕ
  threshold : ℕ
  cases : List (ℕ × ExponentCase)
  incoming : List (ℕ × ℕ)

abbrev Table := Array (List (ℕ × Row))
def emptyRow : Row := ⟨0,1,[],[]⟩
def bucket (t : Table) (p : ℕ) := t[p%64]?.getD []
def found (t : Table) (p : ℕ) := (bucket t p).find? (fun a => a.1 == p)
def row (t : Table) (p : ℕ) := ((found t p).map Prod.snd).getD emptyRow
def keys (t : Table) := t.toList.flatMap fun bs => bs.map Prod.fst
def weight (t : Table) (p : ℕ) := (row t p).weight
def incoming (t : Table) (p : ℕ) := (row t p).incoming
def refund (t : Table) (p : ℕ) := ((incoming t p).map Prod.snd).sum
def geometric (p e : ℕ) := ∑ j ∈ range (e+1), p^j

lemma key_of_found {t : Table} {p : ℕ} {item : ℕ × Row} (h : found t p = some item) :
    p ∈ keys t := by
  have hm := List.mem_of_find?_eq_some h
  have test : (item.1 == p) = true := List.find?_some (p := fun a : ℕ × Row => a.1 == p) h
  have he : item.1 = p := beq_iff_eq.mp test
  unfold bucket at hm
  cases hb : t[p%64]? with
  | none => simp [hb] at hm
  | some bs =>
    simp only [hb, Option.getD_some] at hm
    obtain ⟨hidx, hx⟩ := Array.getElem?_eq_some_iff.mp hb
    exact List.mem_flatMap.mpr ⟨bs, Array.mem_toList_iff.mpr (hx ▸ Array.getElem_mem hidx),
      List.mem_map.mpr ⟨item, hm, he⟩⟩

lemma missing {t : Table} {p : ℕ} (h : p ∉ keys t) : row t p = emptyRow := by
  unfold row
  cases hx : found t p with
  | none => rfl
  | some x => exact (h (key_of_found hx)).elim

def smallOK (t : Table) (F p : ℕ) : Bool :=
  if 2 < p ∧ sieve p = true ∧ p.Coprime F then (found t p).isSome else true

def fits (k p refund weight e : ℕ) : Bool :=
  decide (npowBinRec refund 2 * RatioBound.upper RatioBound.denominator p (p-1) (32*k).bits ≤
    (npowBinRec weight 2 * (p^e)^32) * RatioBound.denominator)

lemma fits_sound {k p r w e : ℕ} (hp : p.Prime) (h : fits k p r w e = true) :
    2^r * p^(32*k) ≤ 2^w * (p^e)^32 * (p-1)^(32*k) := by
  simp only [fits, decide_eq_true_eq, binpow] at h
  exact RatioBound.sound p (p-1) (32*k) _ _ (by have := hp.two_le; omega) h

def selected (r : Row) (e : ℕ) : ExponentCase :=
  if e < r.threshold then ((r.cases.find? (fun a => a.1 == e)).map Prod.snd).getD trivialCase
  else trivialCase

def valid (d : ExponentCase) (s E : ℕ) : Prop :=
  d.part ∣ s ∧ d.part.Coprime E ∧ 2^d.gain ≤ d.part^31

lemma valid_trivial (s E : ℕ) : valid trivialCase s E := by simp [valid, trivialCase]

def caseOK (t : Table) (known : ℕ → Bool) (F k A E p e : ℕ) : Bool :=
  let s := geometric p e
  if e = 0 ∨ ¬ s.Coprime F ∨ 4 ∣ s then true else
    let d := selected (row t p) e
    d.witnesses.all (fun q => decide (known q = true ∧ 2 < q ∧ q ∣ s)) &&
      (decide (d.part ∣ s ∧ d.part ∣ E ∧ npowBinRec d.gain 2 ≤ d.part^31) &&
       fits k p (refund t p) (((weight t p + (if 2 ∣ s then A else 0)) +
          ∑ q ∈ d.witnesses.toFinset, PrimeFlow.share p (incoming t q)) + d.gain) e)

def rowOK (t : Table) (known : ℕ → Bool) (F k A E p : ℕ) : Bool :=
  fits k p (refund t p) (weight t p) (row t p).threshold &&
    (List.range (row t p).threshold).all (caseOK t known F k A E p)

lemma upgrade {p e a k w v h : ℕ} (hp : p.Prime) (bound : h ≤ 2^w * (p^a)^32 * (p-1)^k)
    (hw : w ≤ v) (he : a ≤ e) : h ≤ 2^v * (p^e)^32 * (p-1)^k :=
  bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hw)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.pos he) 32)))

theorem local_bound {t : Table} {known : ℕ → Bool} {F k A T E C n p : ℕ}
    (primes : ∀ q, known q = true → Nat.Prime q) (hT : 2 ≤ T) (htail : T^k ≤ T*(T-1)^k)
    (cover : (List.range T).all (smallOK t F) = true)
    (rows : (keys t).all (rowOK t known F k A C) = true) (hC : C.Coprime E)
    (hn : n.Perfect) (hp : p.Prime) (h2 : p ≠ 2) (hc : p.Coprime F) (he : 0 < n.factorization p)
    (hs : sigma 1 n = 2*n) (hcσ : (sigma 1 n).Coprime F) (h4 : ¬ 4 ∣ sigma 1 n) :
    2^(refund t p)*p^(32*k) ≤
      2^(((weight t p + (if 2 ∣ sigma 1 (p^n.factorization p) then A else 0)) +
           PrimeFlow.charge n.primeFactors (incoming t) p) + (selected (row t p) (n.factorization p)).gain) *
        (p^n.factorization p)^32 * (p-1)^(32*k) ∧
      valid (selected (row t p) (n.factorization p)) (sigma 1 (p^n.factorization p)) E := by
  by_cases hkey : p ∈ keys t
  · have hr := List.all_eq_true.mp rows p hkey
    simp only [rowOK, Bool.and_eq_true] at hr
    by_cases hth : (row t p).threshold ≤ n.factorization p
    · exact ⟨upgrade hp (fits_sound hp hr.1) (by omega) hth, by
        simpa only [selected, if_neg (not_lt.mpr hth)] using valid_trivial _ _⟩
    have hh := List.all_eq_true.mp hr.2 _ (List.mem_range.mpr (not_le.mp hth))
    have hgeom : geometric p (n.factorization p) = sigma 1 (p^n.factorization p) :=
      (sigma_one_apply_prime_pow hp).symm
    have hdiv := factor_divisor_sum hn.2.ne' hp
    have good : ¬ (n.factorization p = 0 ∨ ¬ (sigma 1 (p^n.factorization p)).Coprime F ∨
        4 ∣ sigma 1 (p^n.factorization p)) :=
      not_or.mpr ⟨he.ne', not_or.mpr ⟨not_not_intro (hcσ.coprime_dvd_left hdiv),
        fun hd => h4 (hd.trans hdiv)⟩⟩
    simp only [caseOK, hgeom, if_neg good, Bool.and_eq_true, decide_eq_true_eq, binpow] at hh
    have hsub : (selected (row t p) (n.factorization p)).witnesses.toFinset ⊆ n.primeFactors := by
      intro q hq
      obtain ⟨hknown, hbig, hf⟩ := of_decide_eq_true (List.all_eq_true.mp hh.1 q (List.mem_toFinset.mp hq))
      have hqp := primes q hknown
      have hq2 : q ∣ 2*n := hs ▸ (hf.trans hdiv)
      have hqn := (hqp.dvd_mul.mp hq2).resolve_left
        (fun h => not_le_of_gt hbig (Nat.le_of_dvd (by decide : 0 < 2) h))
      exact (Nat.mem_primeFactors_of_ne_zero hn.2.ne').mpr ⟨hqp,hqn⟩
    exact ⟨upgrade hp (fits_sound hp hh.2.2) (Nat.add_le_add_right (Nat.add_le_add_left
      (Finset.sum_le_sum_of_subset hsub) _) _) le_rfl, ⟨hh.2.1.1, hC.coprime_dvd_left hh.2.1.2.1, hh.2.1.2.2⟩⟩
  · have ht : T ≤ p := by
      by_contra! hsmall
      have hv := List.all_eq_true.mp cover p (List.mem_range.mpr hsmall)
      have h3 : 2 < p := by have := hp.two_le; omega
      rw [smallOK, if_pos ⟨h3,sieve_prime hp,hc⟩] at hv
      cases hopt : found t p with
      | none => simp [hopt] at hv
      | some x => exact hkey (key_of_found hopt)
    have hz : refund t p = 0 := by simp [refund, incoming, missing hkey, emptyRow]
    refine ⟨?_, ?_⟩
    · rw [hz, pow_zero, one_mul]
      have hlow : p^(32*k) ≤ 2^0*(p^1)^32*(p-1)^(32*k) := by
        have h := Nat.pow_le_pow_left (tail_bound hT ht htail) 32
        simpa only [mul_pow, ← pow_mul, Nat.mul_comm k 32, pow_zero, one_mul, pow_one] using h
      exact upgrade hp hlow (by omega) he
    · have ht' : ¬ n.factorization p < 1 := by omega
      simpa [missing hkey, selected, emptyRow, ht'] using valid_trivial (sigma 1 (p^n.factorization p)) E

theorem cover_bound {t : Table} {known : ℕ → Bool} {F k A T W B E C n : ℕ}
    (primes : ∀ q, known q = true → Nat.Prime q) (hodd : Nat.Coprime 2 F)
    (hT : 2 ≤ T) (htail : T^k ≤ T*(T-1)^k)
    (cover : (List.range T).all (smallOK t F) = true)
    (rows : (keys t).all (rowOK t known F k A C) = true) (hC : C.Coprime E)
    (hB : 2 ≤ B) (bigTail : B^(32*k) ≤ B^2*(B-1)^(32*k)) (specialTail : B ≤ 2^A)
    (smallDiv : ∀ p, 0 < p → p ≤ B → p ∣ E) (keyDiv : ∀ p ∈ keys t, p ∣ E)
    (budget : ((keys t).map (weight t)).sum = W)
    (limit : 2^(W+A)*(10^1500)^32 < 2^(32*k)) (ho : Odd n) (hn : n.Perfect) (hsize : n ≤ 10^1500) :
    ¬ n.Coprime F := by
  intro hc
  have hn0 := hn.2.ne'
  have hs : sigma 1 n = 2*n := by
    rw [sigma_one_apply, (perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn]
  have h4 : ¬ 4 ∣ sigma 1 n := by rw [hs]; obtain ⟨a,ha⟩ := ho; omega
  let bonus (p : ℕ) : ℕ := if 2 ∣ sigma 1 (p^n.factorization p) then A else 0
  have hbonus : (∑ p ∈ n.primeFactors, bonus p) ≤ A := by
    simp only [bonus, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact (Nat.mul_le_mul_right A (at_most_one_even hn0 h4)).trans_eq (Nat.one_mul A)
  have hw : (∑ p ∈ n.primeFactors, weight t p) ≤ W := by
    calc
      _ = ∑ p ∈ n.primeFactors.filter (· ∈ keys t), weight t p := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        split_ifs with hm
        · rfl
        · simp [weight, missing hm, emptyRow]
      _ ≤ ∑ p ∈ (keys t).toFinset, weight t p := by
        apply Finset.sum_le_sum_of_subset
        intro p hp
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2
      _ ≤ W := (PrimeFlow.key_budget (keys t) (weight t)).trans_eq budget
  have hweights : (∑ p ∈ n.primeFactors, (weight t p + bonus p)) ≤ W+A := by
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add hw hbonus
  have hcomp (p : ℕ) (hm : p ∈ n.primeFactors) := by
    have hp := Nat.prime_of_mem_primeFactors hm
    have hd := Nat.dvd_of_mem_primeFactors hm
    have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨a, ha⟩ := ho; omega
    exact local_bound primes hT htail cover rows hC hn hp hp2 (hc.coprime_dvd_left hd)
      (hp.factorization_pos_of_dvd hn0 hd) hs (hs ▸ hodd.mul_left hc) h4
  let data (p : ℕ) := selected (row t p) (n.factorization p)
  have paid := OddPerfectResidual.residual_budget hn0 (smallDiv 2 (by decide) hB) hs
    (fun p => (data p).part) (fun p => (data p).gain) (fun p hm => (hcomp p hm).2)
  have hall := OddPerfectResidual.combine (E := E) (k := k) hn0
    (fun p => weight t p + bonus p) (PrimeFlow.charge n.primeFactors (incoming t))
    (refund t) (fun p => (data p).gain) (PrimeFlow.balanced _ _) paid (by
      intro p hm
      by_cases hd : p ∣ E
      · simpa only [OddPerfectResidual.outside, if_pos hd, one_pow, mul_one] using
          (hcomp p hm).1
      · have hp := Nat.prime_of_mem_primeFactors hm
        have hkey : p ∉ keys t := fun h => hd (keyDiv p h)
        have hz : refund t p = 0 := by simp [refund, incoming, missing hkey, emptyRow]
        have hlarge : B ≤ p := by
          by_contra! h
          exact hd (smallDiv p hp.pos h.le)
        simp only [OddPerfectResidual.outside, if_neg hd, hz, pow_zero, one_mul]
        have hp2 : p ≠ 2 := by
          rintro rfl
          have h2 := Nat.dvd_of_mem_primeFactors hm
          obtain ⟨a, ha⟩ := ho
          omega
        apply OddPerfectTail.outside_bound (s := 31) (A := A) hp hp2
          (hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hm)) hB hlarge specialTail bigTail
        dsimp only [bonus]
        omega)
  rw [hs, mul_pow] at hall
  have hle := Nat.le_of_mul_le_mul_right hall (pow_pos hn.2 _)
  exact (not_le_of_gt limit) (hle.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) hweights) (Nat.pow_le_pow_left hsize 32)))

end ResidualBound

namespace LucasBook

open SmallPrimeLedger

abbrev Book := Array (List LucasRow)

def bucket (book : Book) (q : ℕ) := book[q%64]?.getD []

def seen (book : Book) (q : ℕ) := (bucket book q).any (fun r => r.prime == q)

def valid (book : Book) (r : LucasRow) : Bool :=
  lucasOK r.factors r &&
    r.factors.all (fun q => decide (q = 2 ∨ (q < r.prime ∧ seen book q = true)))

theorem sound {book : Book} (ok : book.toList.all (fun bs => bs.all (valid book)) = true) :
    ∀ q, seen book q = true → Nat.Prime q := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    obtain ⟨r, hr, he⟩ := List.any_eq_true.mp hq
    have eq := beq_iff_eq.mp he
    obtain ⟨bs, hm, hmem⟩ : ∃ bs ∈ book.toList, r ∈ bs := by
      unfold bucket at hr
      cases hx : book[q%64]? with
      | none => simp [hx] at hr
      | some bs =>
        obtain ⟨hi, hi'⟩ := Array.getElem?_eq_some_iff.mp hx
        exact ⟨bs, Array.mem_toList_iff.mpr (hi' ▸ Array.getElem_mem hi), by simpa [hx] using hr⟩
    have hv := List.all_eq_true.mp (List.all_eq_true.mp ok bs hm) r hmem
    simp only [valid, Bool.and_eq_true] at hv
    rw [← eq]
    apply lucasOK_sound (known := r.factors) _ hv.1
    intro p hp
    rcases of_decide_eq_true (List.all_eq_true.mp hv.2 p hp) with h | ⟨h,hs⟩
    · exact h ▸ Nat.prime_two
    · exact ih p (eq ▸ h) hs

end LucasBook

namespace ResidualSupport

lemma coprime_of_inverse {c E u : ℕ} (h : E*u % c = 1) : c.Coprime E := by
  have hd : Nat.gcd c E ∣ E*u % c :=
    (Nat.dvd_mod_iff (Nat.gcd_dvd_left c E)).mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_right c E) u)
  exact Nat.dvd_one.mp (h ▸ hd)

end ResidualSupport

lemma ResidualBound.all_keys {t : ResidualBound.Table} {P : ℕ → Bool}
    (h : t.toList.all (fun bs => bs.all fun x => P x.1) = true) : (ResidualBound.keys t).all P = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨bs, hbs, hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact List.all_eq_true.mp (List.all_eq_true.mp h bs hbs) x hx

def fromLimbs (limbs : List ℕ) := limbs.foldr (fun x acc => x + 2^256 * acc) 0

namespace OddPerfectCertificates

open SmallPrimeLedger ResidualBound

private def lucasPage0 : List LucasRow := [
  ]

private def lucasPage1 : List LucasRow := [
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨449, 3, [2, 2, 2, 2, 2, 2, 7]⟩,
  ⟨577, 5, [2, 2, 2, 2, 2, 2, 3, 3]⟩,
  ⟨641, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩,
  ⟨769, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨1217, 3, [2, 2, 2, 2, 2, 2, 19]⟩,
  ⟨1409, 3, [2, 2, 2, 2, 2, 2, 2, 11]⟩,
  ⟨1601, 3, [2, 2, 2, 2, 2, 2, 5, 5]⟩,
  ⟨2689, 19, [2, 2, 2, 2, 2, 2, 2, 3, 7]⟩,
  ⟨2753, 3, [2, 2, 2, 2, 2, 2, 43]⟩,
  ⟨3137, 3, [2, 2, 2, 2, 2, 2, 7, 7]⟩,
  ⟨5441, 3, [2, 2, 2, 2, 2, 2, 5, 17]⟩,
  ⟨6529, 7, [2, 2, 2, 2, 2, 2, 2, 3, 17]⟩,
  ⟨7937, 3, [2, 2, 2, 2, 2, 2, 2, 2, 31]⟩,
  ⟨9601, 13, [2, 2, 2, 2, 2, 2, 2, 3, 5, 5]⟩,
  ⟨11777, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 23]⟩,
  ⟨13441, 11, [2, 2, 2, 2, 2, 2, 2, 3, 5, 7]⟩,
  ⟨14593, 5, [2, 2, 2, 2, 2, 2, 2, 2, 3, 19]⟩,
  ⟨14657, 3, [2, 2, 2, 2, 2, 2, 229]⟩,
  ⟨20161, 13, [2, 2, 2, 2, 2, 2, 3, 3, 5, 7]⟩,
  ⟨23873, 3, [2, 2, 2, 2, 2, 2, 373]⟩,
  ⟨26497, 5, [2, 2, 2, 2, 2, 2, 2, 3, 3, 23]⟩,
  ⟨26561, 3, [2, 2, 2, 2, 2, 2, 5, 83]⟩,
  ⟨26881, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7]⟩,
  ⟨27457, 7, [2, 2, 2, 2, 2, 2, 3, 11, 13]⟩,
  ⟨29569, 17, [2, 2, 2, 2, 2, 2, 2, 3, 7, 11]⟩,
  ⟨35201, 3, [2, 2, 2, 2, 2, 2, 2, 5, 5, 11]⟩,
  ⟨36097, 5, [2, 2, 2, 2, 2, 2, 2, 2, 3, 47]⟩,
  ⟨37057, 5, [2, 2, 2, 2, 2, 2, 3, 193]⟩,
  ⟨40897, 5, [2, 2, 2, 2, 2, 2, 3, 3, 71]⟩,
  ⟨62081, 6, [2, 2, 2, 2, 2, 2, 2, 5, 97]⟩,
  ⟨62273, 3, [2, 2, 2, 2, 2, 2, 7, 139]⟩,
  ⟨88129, 11, [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 17]⟩,
  ⟨93377, 3, [2, 2, 2, 2, 2, 2, 1459]⟩,
  ⟨127873, 15, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 37]⟩,
  ⟨147073, 5, [2, 2, 2, 2, 2, 2, 2, 3, 383]⟩,
  ⟨151169, 3, [2, 2, 2, 2, 2, 2, 2, 1181]⟩,
  ⟨394817, 3, [2, 2, 2, 2, 2, 2, 31, 199]⟩,
  ⟨704321, 3, [2, 2, 2, 2, 2, 2, 5, 31, 71]⟩,
  ⟨1127809, 17, [2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 89]⟩,
  ⟨1383937, 5, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 53]⟩,
  ⟨1707521, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 23, 29]⟩,
  ⟨9170881, 19, [2, 2, 2, 2, 2, 2, 3, 5, 41, 233]⟩,
  ⟨16599041, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 1621]⟩,
  ⟨49103233, 5, [2, 2, 2, 2, 2, 2, 2, 3, 127873]⟩,
  ⟨128674369, 7, [2, 2, 2, 2, 2, 2, 3, 3, 127, 1759]⟩,
  ⟨262209281, 3, [2, 2, 2, 2, 2, 2, 2, 2, 5, 127, 1613]⟩,
  ⟨16912503169, 17, [2, 2, 2, 2, 2, 2, 2, 3, 11, 811, 4937]⟩,
  ⟨52753304641, 19, [2, 2, 2, 2, 2, 2, 3, 5, 89, 479, 1289]⟩,
  ⟨197766983233, 10, [2, 2, 2, 2, 2, 2, 3, 3, 7, 13, 3773027]⟩,
  ⟨4296301150081, 7, [2, 2, 2, 2, 2, 2, 2, 3, 5, 29, 31, 113, 22027]⟩,
  ⟨11681692691969, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 1755062003]⟩,
  ⟨24674378796673, 5, [2, 2, 2, 2, 2, 2, 2, 3, 11, 41, 977, 145829]⟩,
  ⟨1132454163544897, 5, [2, 2, 2, 2, 2, 2, 3, 109, 373, 4549, 31891]⟩,
  ⟨1651113709150307137, 5, [2, 2, 2, 2, 2, 2, 3, 7, 17, 73, 103, 157, 199, 283, 1087]⟩,
  ⟨381890583129299203178561, 3, [2, 2, 2, 2, 2, 2, 5, 11, 58193, 39626941, 47047331]⟩,
  ⟨751670559138758105956097, 3, [2, 2, 2, 2, 2, 2, 2, 2, 13, 17, 31, 37, 409, 1129, 25085030513]⟩]

private def lucasPage2 : List LucasRow := [
  ]

private def lucasPage3 : List LucasRow := [
  ⟨3, 2, [2]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨643, 11, [2, 3, 107]⟩,
  ⟨1091, 2, [2, 5, 109]⟩,
  ⟨1283, 2, [2, 641]⟩,
  ⟨1987, 2, [2, 3, 331]⟩,
  ⟨2819, 2, [2, 1409]⟩,
  ⟨3011, 2, [2, 5, 7, 43]⟩,
  ⟨5443, 2, [2, 3, 907]⟩,
  ⟨6211, 2, [2, 3, 3, 3, 5, 23]⟩,
  ⟨9283, 2, [2, 3, 7, 13, 17]⟩,
  ⟨9923, 2, [2, 11, 11, 41]⟩,
  ⟨10243, 7, [2, 3, 3, 569]⟩,
  ⟨10627, 5, [2, 3, 7, 11, 23]⟩,
  ⟨10883, 2, [2, 5441]⟩,
  ⟨11779, 2, [2, 3, 13, 151]⟩,
  ⟨11971, 10, [2, 3, 3, 5, 7, 19]⟩,
  ⟨13763, 2, [2, 7, 983]⟩,
  ⟨14083, 3, [2, 3, 2347]⟩,
  ⟨23747, 2, [2, 31, 383]⟩,
  ⟨26371, 3, [2, 3, 3, 5, 293]⟩,
  ⟨29251, 2, [2, 3, 3, 5, 5, 5, 13]⟩,
  ⟨37379, 2, [2, 11, 1699]⟩,
  ⟨66947, 2, [2, 11, 17, 179]⟩,
  ⟨78787, 2, [2, 3, 3, 3, 1459]⟩,
  ⟨92419, 2, [2, 3, 73, 211]⟩,
  ⟨104707, 2, [2, 3, 3, 3, 7, 277]⟩,
  ⟨1482307, 3, [2, 3, 7, 29, 1217]⟩,
  ⟨1871491, 3, [2, 3, 5, 62383]⟩,
  ⟨2934467, 2, [2, 61, 67, 359]⟩,
  ⟨3044803, 5, [2, 3, 17, 29851]⟩,
  ⟨3482179, 7, [2, 3, 7, 17, 4877]⟩,
  ⟨5874179, 2, [2, 61, 89, 541]⟩,
  ⟨21472771, 13, [2, 3, 5, 11, 31, 2099]⟩,
  ⟨45869891, 2, [2, 5, 11, 11, 167, 227]⟩,
  ⟨58735811, 6, [2, 5, 7, 7, 119869]⟩,
  ⟨141914947, 2, [2, 3, 17, 1391323]⟩,
  ⟨256967299, 2, [2, 3, 3, 7, 2039423]⟩,
  ⟨745603139, 2, [2, 7, 53257367]⟩,
  ⟨1888399939, 2, [2, 3, 887, 354829]⟩,
  ⟨17615988547, 5, [2, 3, 13, 137, 401, 4111]⟩,
  ⟨802198966531, 2, [2, 3, 5, 13, 61, 61, 552787]⟩,
  ⟨1812169199976451, 19, [2, 3, 5, 5, 7, 19, 349, 2143, 121453]⟩,
  ⟨59097442119890627, 2, [2, 1073243, 27532181491]⟩,
  ⟨1132476710598889987, 2, [2, 3, 11, 11, 59, 6211, 13217, 322067]⟩,
  ⟨13627953404099290499, 2, [2, 11, 547, 1132454163544897]⟩,
  ⟨2346320474383711003267, 2, [2, 3, 11, 23, 71, 101, 137, 881, 5591, 319411]⟩,
  ⟨62808687065057200355608963, 2, [2, 3, 13, 13, 29, 9283, 230088764338664069]⟩]

private def lucasPage4 : List LucasRow := [
  ]

private def lucasPage5 : List LucasRow := [
  ⟨5, 2, [2, 2]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨389, 2, [2, 2, 97]⟩,
  ⟨709, 2, [2, 2, 3, 59]⟩,
  ⟨773, 2, [2, 2, 193]⟩,
  ⟨1093, 5, [2, 2, 3, 7, 13]⟩,
  ⟨1733, 2, [2, 2, 433]⟩,
  ⟨1861, 2, [2, 2, 3, 5, 31]⟩,
  ⟨2053, 2, [2, 2, 3, 3, 3, 19]⟩,
  ⟨2309, 2, [2, 2, 577]⟩,
  ⟨2693, 2, [2, 2, 673]⟩,
  ⟨3461, 2, [2, 2, 5, 173]⟩,
  ⟨4549, 6, [2, 2, 3, 379]⟩,
  ⟨6917, 2, [2, 2, 7, 13, 19]⟩,
  ⟨7621, 2, [2, 2, 3, 5, 127]⟩,
  ⟨10949, 2, [2, 2, 7, 17, 23]⟩,
  ⟨12421, 7, [2, 2, 3, 3, 3, 5, 23]⟩,
  ⟨15493, 5, [2, 2, 3, 1291]⟩,
  ⟨60293, 2, [2, 2, 15073]⟩,
  ⟨117701, 2, [2, 2, 5, 5, 11, 107]⟩,
  ⟨148933, 6, [2, 2, 3, 3, 3, 7, 197]⟩,
  ⟨1198661, 2, [2, 2, 5, 73, 821]⟩,
  ⟨1353733, 5, [2, 2, 3, 97, 1163]⟩,
  ⟨2479237, 2, [2, 2, 3, 206603]⟩,
  ⟨3852677, 3, [2, 2, 17, 53, 1069]⟩,
  ⟨5535749, 2, [2, 2, 1383937]⟩,
  ⟨43435141, 2, [2, 2, 3, 5, 7, 19, 5443]⟩,
  ⟨65946053, 2, [2, 2, 31, 531823]⟩,
  ⟨196412933, 2, [2, 2, 49103233]⟩,
  ⟨203773061, 10, [2, 2, 5, 37, 509, 541]⟩,
  ⟨363858181, 6, [2, 2, 3, 5, 7, 866329]⟩,
  ⟨1394714501, 2, [2, 2, 5, 5, 5, 97, 149, 193]⟩,
  ⟨2913546949, 10, [2, 2, 3, 13, 18676583]⟩,
  ⟨3616235784389, 2, [2, 2, 83, 6379, 1707521]⟩,
  ⟨15798461357509, 6, [2, 2, 3, 17, 77443438027]⟩,
  ⟨230088764338664069, 2, [2, 2, 17, 17, 97, 2051945602849]⟩,
  ⟨120547934639675608922684101, 2, [2, 2, 3, 3, 5, 5, 7, 13, 17, 31, 73, 103, 149, 653, 7351, 519349]⟩]

private def lucasPage6 : List LucasRow := [
  ]

private def lucasPage7 : List LucasRow := [
  ⟨7, 3, [2, 3]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨263, 5, [2, 131]⟩,
  ⟨647, 5, [2, 17, 19]⟩,
  ⟨839, 11, [2, 419]⟩,
  ⟨967, 5, [2, 3, 7, 23]⟩,
  ⟨1031, 14, [2, 5, 103]⟩,
  ⟨1607, 5, [2, 11, 73]⟩,
  ⟨2311, 3, [2, 3, 5, 7, 11]⟩,
  ⟨2887, 5, [2, 3, 13, 37]⟩,
  ⟨3911, 13, [2, 5, 17, 23]⟩,
  ⟨4231, 3, [2, 3, 3, 5, 47]⟩,
  ⟨4423, 3, [2, 3, 11, 67]⟩,
  ⟨4999, 3, [2, 3, 7, 7, 17]⟩,
  ⟨8647, 3, [2, 3, 11, 131]⟩,
  ⟨20359, 11, [2, 3, 3, 3, 13, 29]⟩,
  ⟨45319, 3, [2, 3, 7, 13, 83]⟩,
  ⟨67271, 14, [2, 5, 7, 31, 31]⟩,
  ⟨74887, 3, [2, 3, 7, 1783]⟩,
  ⟨75527, 5, [2, 11, 3433]⟩,
  ⟨87943, 3, [2, 3, 14657]⟩,
  ⟨196039, 3, [2, 3, 3, 10891]⟩,
  ⟨242119, 6, [2, 3, 3, 13451]⟩,
  ⟨257351, 23, [2, 5, 5, 5147]⟩,
  ⟨263047, 3, [2, 3, 7, 6263]⟩,
  ⟨492103, 23, [2, 3, 3, 3, 13, 701]⟩,
  ⟨2398471, 3, [2, 3, 5, 31, 2579]⟩,
  ⟨5694151, 6, [2, 3, 5, 5, 7, 11, 17, 29]⟩,
  ⟨5741831, 7, [2, 5, 574183]⟩,
  ⟨5778439, 3, [2, 3, 37, 26029]⟩,
  ⟨12865927, 5, [2, 3, 19, 112859]⟩,
  ⟨18263431, 3, [2, 3, 3, 5, 307, 661]⟩,
  ⟨22199431, 7, [2, 3, 5, 11, 67271]⟩,
  ⟨99594247, 3, [2, 3, 16599041]⟩,
  ⟨123518407, 3, [2, 3, 11, 1871491]⟩,
  ⟨182634311, 13, [2, 5, 18263431]⟩,
  ⟨251101831, 6, [2, 3, 5, 7, 1195723]⟩,
  ⟨713406215047, 3, [2, 3, 7, 16985862263]⟩,
  ⟨2439757997191, 12, [2, 3, 3, 5, 29, 934773179]⟩,
  ⟨10768274427527, 5, [2, 7, 11, 42019, 1664101]⟩,
  ⟨5762327206359623, 5, [2, 53, 73, 101, 127, 223, 260339]⟩,
  ⟨178250690949465223, 5, [2, 3, 3, 3, 11, 53, 131, 2011, 3851, 5581]⟩,
  ⟨228025037356421836807, 5, [2, 3, 3, 11, 6317, 12073, 15100497917]⟩]

private def lucasPage8 : List LucasRow := [
  ]

private def lucasPage9 : List LucasRow := [
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨457, 13, [2, 2, 2, 3, 19]⟩,
  ⟨521, 3, [2, 2, 2, 5, 13]⟩,
  ⟨1097, 3, [2, 2, 2, 137]⟩,
  ⟨1289, 6, [2, 2, 2, 7, 23]⟩,
  ⟨1609, 7, [2, 2, 2, 3, 67]⟩,
  ⟨1801, 11, [2, 2, 2, 3, 3, 5, 5]⟩,
  ⟨2377, 5, [2, 2, 2, 3, 3, 3, 11]⟩,
  ⟨4937, 3, [2, 2, 2, 617]⟩,
  ⟨5449, 7, [2, 2, 2, 3, 227]⟩,
  ⟨5897, 3, [2, 2, 2, 11, 67]⟩,
  ⟨14281, 19, [2, 2, 2, 3, 5, 7, 17]⟩,
  ⟨20233, 5, [2, 2, 2, 3, 3, 281]⟩,
  ⟨23753, 3, [2, 2, 2, 2969]⟩,
  ⟨35401, 13, [2, 2, 2, 3, 5, 5, 59]⟩,
  ⟨44041, 11, [2, 2, 2, 3, 5, 367]⟩,
  ⟨54601, 22, [2, 2, 2, 3, 5, 5, 7, 13]⟩,
  ⟨63113, 3, [2, 2, 2, 7, 7, 7, 23]⟩,
  ⟨92041, 7, [2, 2, 2, 3, 5, 13, 59]⟩,
  ⟨161033, 3, [2, 2, 2, 20129]⟩,
  ⟨219721, 7, [2, 2, 2, 3, 5, 1831]⟩,
  ⟨379721, 3, [2, 2, 2, 5, 11, 863]⟩,
  ⟨1269193, 10, [2, 2, 2, 3, 52883]⟩,
  ⟨1438537, 5, [2, 2, 2, 3, 11, 5449]⟩,
  ⟨1793161, 14, [2, 2, 2, 3, 3, 5, 17, 293]⟩,
  ⟨5926729, 11, [2, 2, 2, 3, 246947]⟩,
  ⟨19587401, 3, [2, 2, 2, 5, 5, 7, 17, 823]⟩,
  ⟨40338889, 7, [2, 2, 2, 3, 1680787]⟩,
  ⟨21453682057, 5, [2, 2, 2, 3, 71, 12590189]⟩,
  ⟨606819449156338057, 5, [2, 2, 2, 3, 19, 29, 58907, 778986167]⟩,
  ⟨1050148826719336195721, 3, [2, 2, 2, 5, 11, 53, 71, 4567, 138877837403]⟩,
  ⟨26552618219228090162977481, 3, [2, 2, 2, 5, 23, 137, 5741831, 36690070892477]⟩,
  ⟨493880259161822173380849353, 3, [2, 2, 2, 103, 107, 7607, 84241453, 8741207159]⟩]

private def lucasPage10 : List LucasRow := [
  ]

private def lucasPage11 : List LucasRow := [
  ⟨11, 2, [2, 5]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨331, 3, [2, 3, 5, 11]⟩,
  ⟨523, 2, [2, 3, 3, 29]⟩,
  ⟨587, 2, [2, 293]⟩,
  ⟨907, 2, [2, 3, 151]⟩,
  ⟨1163, 5, [2, 7, 83]⟩,
  ⟨1291, 2, [2, 3, 5, 43]⟩,
  ⟨1483, 2, [2, 3, 13, 19]⟩,
  ⟨2699, 2, [2, 19, 71]⟩,
  ⟨3019, 2, [2, 3, 503]⟩,
  ⟨3467, 2, [2, 1733]⟩,
  ⟨3851, 2, [2, 5, 5, 7, 11]⟩,
  ⟨5323, 5, [2, 3, 887]⟩,
  ⟨7883, 2, [2, 7, 563]⟩,
  ⟨8011, 14, [2, 3, 3, 5, 89]⟩,
  ⟨8971, 2, [2, 3, 5, 13, 23]⟩,
  ⟨10891, 2, [2, 3, 3, 5, 11, 11]⟩,
  ⟨11467, 5, [2, 3, 3, 7, 7, 13]⟩,
  ⟨13003, 5, [2, 3, 11, 197]⟩,
  ⟨13451, 2, [2, 5, 5, 269]⟩,
  ⟨17419, 3, [2, 3, 2903]⟩,
  ⟨22027, 3, [2, 3, 3671]⟩,
  ⟨66571, 7, [2, 3, 5, 7, 317]⟩,
  ⟨88523, 2, [2, 7, 6323]⟩,
  ⟨120587, 2, [2, 60293]⟩,
  ⟨145931, 2, [2, 5, 14593]⟩,
  ⟨166027, 2, [2, 3, 7, 59, 67]⟩,
  ⟨183307, 2, [2, 3, 137, 223]⟩,
  ⟨206603, 2, [2, 11, 9391]⟩,
  ⟨467531, 6, [2, 5, 7, 6679]⟩,
  ⟨735307, 5, [2, 3, 11, 13, 857]⟩,
  ⟨1195723, 2, [2, 3, 3, 3, 3, 11, 11, 61]⟩,
  ⟨5524811, 6, [2, 5, 552481]⟩,
  ⟨7908811, 2, [2, 3, 5, 7, 13, 2897]⟩,
  ⟨14255627, 5, [2, 7, 11, 92569]⟩,
  ⟨95483851, 12, [2, 3, 5, 5, 7, 7, 11, 1181]⟩,
  ⟨131892107, 2, [2, 65946053]⟩,
  ⟨13294159051, 2, [2, 3, 5, 5, 173, 467, 1097]⟩,
  ⟨75137056459, 11, [2, 3, 43, 73, 3989437]⟩,
  ⟨77443438027, 3, [2, 3, 3671, 3516001]⟩,
  ⟨215227848907, 2, [2, 3, 3, 7, 1708157531]⟩,
  ⟨1590233913227, 2, [2, 7, 113588136659]⟩,
  ⟨7232471568779, 2, [2, 3616235784389]⟩,
  ⟨99995282631947, 2, [2, 13, 17, 4639, 48767767]⟩]

private def lucasPage12 : List LucasRow := [
  ]

private def lucasPage13 : List LucasRow := [
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨397, 5, [2, 2, 3, 3, 11]⟩,
  ⟨461, 2, [2, 2, 5, 23]⟩,
  ⟨653, 2, [2, 2, 163]⟩,
  ⟨1229, 2, [2, 2, 307]⟩,
  ⟨1613, 3, [2, 2, 13, 31]⟩,
  ⟨1741, 2, [2, 2, 3, 5, 29]⟩,
  ⟨2957, 2, [2, 2, 739]⟩,
  ⟨4877, 2, [2, 2, 23, 53]⟩,
  ⟨5581, 6, [2, 2, 3, 3, 5, 31]⟩,
  ⟨17293, 7, [2, 2, 3, 11, 131]⟩,
  ⟨19853, 2, [2, 2, 7, 709]⟩,
  ⟨25229, 2, [2, 2, 7, 17, 53]⟩,
  ⟨27277, 6, [2, 2, 3, 2273]⟩,
  ⟨29453, 2, [2, 2, 37, 199]⟩,
  ⟨51853, 11, [2, 2, 3, 29, 149]⟩,
  ⟨67021, 7, [2, 2, 3, 5, 1117]⟩,
  ⟨144013, 2, [2, 2, 3, 11, 1091]⟩,
  ⟨235789, 2, [2, 2, 3, 7, 7, 401]⟩,
  ⟨354829, 2, [2, 2, 3, 29569]⟩,
  ⟨522061, 6, [2, 2, 3, 5, 7, 11, 113]⟩,
  ⟨644557, 6, [2, 2, 3, 11, 19, 257]⟩,
  ⟨788173, 2, [2, 2, 3, 7, 11, 853]⟩,
  ⟨1191373, 6, [2, 2, 3, 7, 13, 1091]⟩,
  ⟨1318861, 6, [2, 2, 3, 3, 5, 17, 431]⟩,
  ⟨1366861, 6, [2, 2, 3, 5, 11, 19, 109]⟩,
  ⟨1567117, 6, [2, 2, 3, 3, 101, 431]⟩,
  ⟨5336717, 3, [2, 2, 7, 11, 17327]⟩,
  ⟨8407757, 2, [2, 2, 7, 300277]⟩,
  ⟨43355341, 2, [2, 2, 3, 3, 5, 7, 19, 1811]⟩,
  ⟨48063373, 5, [2, 2, 3, 7, 572183]⟩,
  ⟨108365261, 2, [2, 2, 5, 227, 23869]⟩,
  ⟨1210653581, 2, [2, 2, 5, 61, 389, 2551]⟩,
  ⟨70671349069, 2, [2, 2, 3, 859, 6855971]⟩,
  ⟨282666675661, 2, [2, 2, 3, 5, 31, 31, 43, 173, 659]⟩,
  ⟨7150653381392141, 2, [2, 2, 5, 277, 1307, 987552913]⟩,
  ⟨81042426245204504653, 2, [2, 2, 3, 11, 13, 67, 704888374953941]⟩,
  ⟨4532707776990342372167053, 2, [2, 2, 3, 3, 3, 7, 11, 545058655241743911997]⟩]

private def lucasPage14 : List LucasRow := [
  ]

private def lucasPage15 : List LucasRow := [
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨271, 6, [2, 3, 3, 3, 5]⟩,
  ⟨463, 3, [2, 3, 7, 11]⟩,
  ⟨911, 17, [2, 5, 7, 13]⟩,
  ⟨1039, 3, [2, 3, 173]⟩,
  ⟨1103, 5, [2, 19, 29]⟩,
  ⟨1231, 3, [2, 3, 5, 41]⟩,
  ⟨3343, 5, [2, 3, 557]⟩,
  ⟨4111, 12, [2, 3, 5, 137]⟩,
  ⟨4751, 19, [2, 5, 5, 5, 19]⟩,
  ⟨5519, 13, [2, 31, 89]⟩,
  ⟨6287, 7, [2, 7, 449]⟩,
  ⟨8527, 5, [2, 3, 7, 7, 29]⟩,
  ⟨9103, 6, [2, 3, 37, 41]⟩,
  ⟨30223, 3, [2, 3, 3, 23, 73]⟩,
  ⟨44111, 7, [2, 5, 11, 401]⟩,
  ⟨189967, 3, [2, 3, 7, 4523]⟩,
  ⟨266447, 5, [2, 127, 1049]⟩,
  ⟨510031, 7, [2, 3, 3, 3, 5, 1889]⟩,
  ⟨864079, 3, [2, 3, 144013]⟩,
  ⟨3144079, 12, [2, 3, 3, 7, 24953]⟩,
  ⟨14751887, 5, [2, 17, 137, 3167]⟩,
  ⟨55918991, 7, [2, 5, 5591899]⟩,
  ⟨947963087, 5, [2, 7, 19, 83, 42937]⟩,
  ⟨4338835663, 7, [2, 3, 7, 107, 263, 3671]⟩,
  ⟨56422630543, 3, [2, 3, 10883, 864079]⟩,
  ⟨1799285027599, 3, [2, 3, 3, 389, 256967299]⟩,
  ⟨7810535962511, 7, [2, 5, 781053596251]⟩,
  ⟨119632792496207, 5, [2, 11, 1117, 4868266969]⟩,
  ⟨143554218709131407, 5, [2, 11, 2557, 23549, 108365261]⟩]

private def lucasPage16 : List LucasRow := [
  ]

private def lucasPage17 : List LucasRow := [
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨337, 10, [2, 2, 2, 2, 3, 7]⟩,
  ⟨401, 3, [2, 2, 2, 2, 5, 5]⟩,
  ⟨593, 3, [2, 2, 2, 2, 37]⟩,
  ⟨977, 3, [2, 2, 2, 2, 61]⟩,
  ⟨1553, 3, [2, 2, 2, 2, 97]⟩,
  ⟨2129, 3, [2, 2, 2, 2, 7, 19]⟩,
  ⟨2833, 5, [2, 2, 2, 2, 3, 59]⟩,
  ⟨2897, 3, [2, 2, 2, 2, 181]⟩,
  ⟨4177, 5, [2, 2, 2, 2, 3, 3, 29]⟩,
  ⟨15761, 3, [2, 2, 2, 2, 5, 197]⟩,
  ⟨30097, 10, [2, 2, 2, 2, 3, 3, 11, 19]⟩,
  ⟨50513, 3, [2, 2, 2, 2, 7, 11, 41]⟩,
  ⟨58193, 3, [2, 2, 2, 2, 3637]⟩,
  ⟨155921, 3, [2, 2, 2, 2, 5, 1949]⟩,
  ⟨183569, 3, [2, 2, 2, 2, 7, 11, 149]⟩,
  ⟨212561, 3, [2, 2, 2, 2, 5, 2657]⟩,
  ⟨292561, 7, [2, 2, 2, 2, 3, 5, 23, 53]⟩,
  ⟨628561, 7, [2, 2, 2, 2, 3, 3, 3, 3, 5, 97]⟩,
  ⟨637841, 21, [2, 2, 2, 2, 5, 7, 17, 67]⟩,
  ⟨761681, 3, [2, 2, 2, 2, 5, 9521]⟩,
  ⟨1149457, 15, [2, 2, 2, 2, 3, 7, 11, 311]⟩,
  ⟨2395537, 10, [2, 2, 2, 2, 3, 11, 13, 349]⟩,
  ⟨21869777, 3, [2, 2, 2, 2, 1366861]⟩,
  ⟨111457937, 3, [2, 2, 2, 2, 577, 12073]⟩,
  ⟨987552913, 5, [2, 2, 2, 2, 3, 61, 337279]⟩,
  ⟨13080080081, 3, [2, 2, 2, 2, 5, 71, 1433, 1607]⟩,
  ⟨37226181521, 15, [2, 2, 2, 2, 5, 11, 173, 439, 557]⟩,
  ⟨64141071121, 17, [2, 2, 2, 2, 3, 3, 5, 7, 503, 25301]⟩,
  ⟨219857721169, 13, [2, 2, 2, 2, 3, 607, 7545913]⟩,
  ⟨1855860368209, 19, [2, 2, 2, 2, 3, 7, 7, 11, 71732389]⟩,
  ⟨7506586171153, 5, [2, 2, 2, 2, 3, 3, 52129070633]⟩,
  ⟨8224356155341457, 3, [2, 2, 2, 2, 13, 5874179, 6731183]⟩,
  ⟨52198426022458982993, 3, [2, 2, 2, 2, 11, 17, 232189, 75137056459]⟩,
  ⟨20390887542170848365521, 31, [2, 2, 2, 2, 5, 11, 13, 199, 8956885626634417]⟩,
  ⟨62065212901958868055012327674641, 3, [2, 2, 2, 2, 5, 7, 7, 17, 97, 233, 941, 189977, 230512752775793]⟩]

private def lucasPage18 : List LucasRow := [
  ]

private def lucasPage19 : List LucasRow := [
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨467, 2, [2, 233]⟩,
  ⟨659, 2, [2, 7, 47]⟩,
  ⟨1171, 2, [2, 3, 3, 5, 13]⟩,
  ⟨1427, 2, [2, 23, 31]⟩,
  ⟨1747, 2, [2, 3, 3, 97]⟩,
  ⟨1811, 6, [2, 5, 181]⟩,
  ⟨2003, 5, [2, 7, 11, 13]⟩,
  ⟨2579, 2, [2, 1289]⟩,
  ⟨3347, 2, [2, 7, 239]⟩,
  ⟨4051, 10, [2, 3, 3, 3, 3, 5, 5]⟩,
  ⟨4691, 2, [2, 5, 7, 67]⟩,
  ⟨6163, 3, [2, 3, 13, 79]⟩,
  ⟨20051, 2, [2, 5, 5, 401]⟩,
  ⟨31891, 2, [2, 3, 5, 1063]⟩,
  ⟨38803, 5, [2, 3, 29, 223]⟩,
  ⟨38867, 2, [2, 19433]⟩,
  ⟨42899, 2, [2, 89, 241]⟩,
  ⟨47507, 2, [2, 23753]⟩,
  ⟨52883, 2, [2, 137, 193]⟩,
  ⟨166867, 2, [2, 3, 7, 29, 137]⟩,
  ⟨193811, 2, [2, 5, 19381]⟩,
  ⟨316243, 5, [2, 3, 3, 17569]⟩,
  ⟨322067, 2, [2, 161033]⟩,
  ⟨552787, 5, [2, 3, 13, 19, 373]⟩,
  ⟨627091, 2, [2, 3, 5, 20903]⟩,
  ⟨1080851, 2, [2, 5, 5, 21617]⟩,
  ⟨1680787, 2, [2, 3, 3, 93377]⟩,
  ⟨5408467, 2, [2, 3, 7, 131, 983]⟩,
  ⟨6038099, 2, [2, 11, 23, 11933]⟩,
  ⟨130298323, 2, [2, 3, 7, 11, 139, 2029]⟩,
  ⟨530405459, 2, [2, 11, 24109339]⟩,
  ⟨581024467, 17, [2, 3, 3, 11, 2934467]⟩,
  ⟨1214826131, 2, [2, 5, 7, 7, 2479237]⟩,
  ⟨38568967187, 2, [2, 53, 363858181]⟩,
  ⟨113588136659, 2, [2, 19, 19, 1009, 155921]⟩,
  ⟨2157039208787, 2, [2, 7, 11, 12959, 1080851]⟩,
  ⟨2380770923825363, 2, [2, 65497, 101027, 179899]⟩,
  ⟨17933033601040531, 12, [2, 3, 5, 7, 4008619, 21302947]⟩,
  ⟨354584652719343763, 2, [2, 3, 59097442119890627]⟩,
  ⟨548604002128702866067, 3, [2, 3, 3, 3, 3, 7, 7, 19, 53, 2861, 55663, 430957]⟩,
  ⟨9685006281551157807362016979, 2, [2, 3, 3, 17, 13294159051, 2380770923825363]⟩]

private def lucasPage20 : List LucasRow := [
  ]

private def lucasPage21 : List LucasRow := [
  ⟨149, 2, [2, 2, 37]⟩,
  ⟨277, 5, [2, 2, 3, 23]⟩,
  ⟨661, 2, [2, 2, 3, 5, 11]⟩,
  ⟨853, 2, [2, 2, 3, 71]⟩,
  ⟨1109, 2, [2, 2, 277]⟩,
  ⟨1301, 2, [2, 2, 5, 5, 13]⟩,
  ⟨1493, 2, [2, 2, 373]⟩,
  ⟨1621, 2, [2, 2, 3, 3, 3, 3, 5]⟩,
  ⟨2069, 2, [2, 2, 11, 47]⟩,
  ⟨2837, 2, [2, 2, 709]⟩,
  ⟨3541, 7, [2, 2, 3, 5, 59]⟩,
  ⟨6037, 5, [2, 2, 3, 503]⟩,
  ⟨6101, 2, [2, 2, 5, 5, 61]⟩,
  ⟨12373, 2, [2, 2, 3, 1031]⟩,
  ⟨25301, 3, [2, 2, 5, 5, 11, 23]⟩,
  ⟨51157, 5, [2, 2, 3, 3, 7, 7, 29]⟩,
  ⟨67733, 2, [2, 2, 7, 41, 59]⟩,
  ⟨117973, 5, [2, 2, 3, 3, 29, 113]⟩,
  ⟨128341, 2, [2, 2, 3, 3, 5, 23, 31]⟩,
  ⟨211093, 14, [2, 2, 3, 7, 7, 359]⟩,
  ⟨684757, 5, [2, 2, 3, 3, 23, 827]⟩,
  ⟨1571029, 2, [2, 2, 3, 89, 1471]⟩,
  ⟨1768661, 2, [2, 2, 5, 191, 463]⟩,
  ⟨7613141, 3, [2, 2, 5, 380657]⟩,
  ⟨9170197, 5, [2, 2, 3, 7, 109169]⟩,
  ⟨11229013, 2, [2, 2, 3, 3, 379, 823]⟩,
  ⟨11552213, 2, [2, 2, 7, 31, 13309]⟩,
  ⟨28792661, 2, [2, 2, 5, 13, 37, 41, 73]⟩,
  ⟨85581973, 5, [2, 2, 3, 3, 7, 479, 709]⟩,
  ⟨604842197, 2, [2, 2, 7, 131, 269, 613]⟩,
  ⟨2229158741, 3, [2, 2, 5, 111457937]⟩,
  ⟨43713558101, 2, [2, 2, 5, 5, 229, 457, 4177]⟩,
  ⟨145159381141, 2, [2, 2, 3, 5, 103, 617, 38069]⟩,
  ⟨169861439317, 2, [2, 2, 3, 991, 14283673]⟩,
  ⟨1208179545301, 2, [2, 2, 3, 3, 5, 5, 7, 13, 14751887]⟩,
  ⟨704888374953941, 2, [2, 2, 5, 47, 251, 563, 5306527]⟩,
  ⟨3124914562747294549, 2, [2, 2, 3, 7, 11, 1171579, 2886653113]⟩,
  ⟨63371133947133537493, 5, [2, 2, 3, 11, 60307567, 7960598843]⟩,
  ⟨30674838646241970503072021, 2, [2, 2, 5, 17, 743, 3343, 111869, 324689634013]⟩]

private def lucasPage22 : List LucasRow := [
  ]

private def lucasPage23 : List LucasRow := [
  ⟨23, 5, [2, 11]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨599, 7, [2, 13, 23]⟩,
  ⟨727, 5, [2, 3, 11, 11]⟩,
  ⟨919, 7, [2, 3, 3, 3, 17]⟩,
  ⟨983, 5, [2, 491]⟩,
  ⟨1303, 6, [2, 3, 7, 31]⟩,
  ⟨1559, 19, [2, 19, 41]⟩,
  ⟨1879, 6, [2, 3, 313]⟩,
  ⟨2647, 3, [2, 3, 3, 3, 7, 7]⟩,
  ⟨2903, 5, [2, 1451]⟩,
  ⟨3671, 13, [2, 5, 367]⟩,
  ⟨4567, 3, [2, 3, 761]⟩,
  ⟨5591, 11, [2, 5, 13, 43]⟩,
  ⟨6679, 7, [2, 3, 3, 7, 53]⟩,
  ⟨8087, 5, [2, 13, 311]⟩,
  ⟨8663, 5, [2, 61, 71]⟩,
  ⟨9431, 7, [2, 5, 23, 41]⟩,
  ⟨12503, 5, [2, 7, 19, 47]⟩,
  ⟨30103, 3, [2, 3, 29, 173]⟩,
  ⟨52951, 3, [2, 3, 5, 5, 353]⟩,
  ⟨98519, 7, [2, 7, 31, 227]⟩,
  ⟨142039, 3, [2, 3, 3, 13, 607]⟩,
  ⟨572183, 5, [2, 13, 59, 373]⟩,
  ⟨935063, 5, [2, 467531]⟩,
  ⟨1423319, 14, [2, 13, 13, 4211]⟩,
  ⟨2922391, 17, [2, 3, 3, 5, 19, 1709]⟩,
  ⟨3365591, 23, [2, 5, 23, 14633]⟩,
  ⟨11510231, 13, [2, 5, 379, 3037]⟩,
  ⟨17396887, 6, [2, 3, 13, 223037]⟩,
  ⟨25646167, 3, [2, 3, 3, 3, 7, 13, 17, 307]⟩,
  ⟨48767767, 5, [2, 3, 8127961]⟩,
  ⟨53257367, 5, [2, 1531, 17393]⟩,
  ⟨127473943, 5, [2, 3, 317, 67021]⟩,
  ⟨208097431, 6, [2, 3, 5, 131, 52951]⟩,
  ⟨3664405207, 3, [2, 3, 3, 7, 11, 2643871]⟩,
  ⟨6114099671, 7, [2, 5, 7, 73, 157, 7621]⟩,
  ⟨1274564409623, 5, [2, 7, 102451, 888623]⟩,
  ⟨62246266355102810647, 3, [2, 3, 17, 79, 101, 179, 47527, 8990239]⟩,
  ⟨142543030393176192727, 3, [2, 3, 67, 354584652719343763]⟩,
  ⟨26550464126812634441687, 5, [2, 11, 29, 43, 967794128702071679]⟩,
  ⟨398341412240537151131351, 11, [2, 5, 5, 11, 23, 229, 251101831, 547620341]⟩,
  ⟨8859813646194068340402291825431, 11, [2, 5, 17, 1699, 30674838646241970503072021]⟩]

private def lucasPage24 : List LucasRow := [
  ]

private def lucasPage25 : List LucasRow := [
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨281, 3, [2, 2, 2, 5, 7]⟩,
  ⟨409, 21, [2, 2, 2, 3, 17]⟩,
  ⟨857, 3, [2, 2, 2, 107]⟩,
  ⟨1049, 3, [2, 2, 2, 131]⟩,
  ⟨1433, 3, [2, 2, 2, 179]⟩,
  ⟨2137, 10, [2, 2, 2, 3, 89]⟩,
  ⟨2393, 3, [2, 2, 2, 13, 23]⟩,
  ⟨2969, 3, [2, 2, 2, 7, 53]⟩,
  ⟨3673, 5, [2, 2, 2, 3, 3, 3, 17]⟩,
  ⟨5209, 17, [2, 2, 2, 3, 7, 31]⟩,
  ⟨7001, 3, [2, 2, 2, 5, 5, 5, 7]⟩,
  ⟨7321, 7, [2, 2, 2, 3, 5, 61]⟩,
  ⟨8537, 3, [2, 2, 2, 11, 97]⟩,
  ⟨13913, 3, [2, 2, 2, 37, 47]⟩,
  ⟨28057, 5, [2, 2, 2, 3, 7, 167]⟩,
  ⟨65497, 7, [2, 2, 2, 3, 2729]⟩,
  ⟨92569, 31, [2, 2, 2, 3, 7, 19, 29]⟩,
  ⟨104281, 26, [2, 2, 2, 3, 5, 11, 79]⟩,
  ⟨162457, 10, [2, 2, 2, 3, 7, 967]⟩,
  ⟨175897, 10, [2, 2, 2, 3, 3, 7, 349]⟩,
  ⟨189977, 3, [2, 2, 2, 23747]⟩,
  ⟨236377, 10, [2, 2, 2, 3, 3, 7, 7, 67]⟩,
  ⟨402137, 5, [2, 2, 2, 7, 43, 167]⟩,
  ⟨552793, 5, [2, 2, 2, 3, 31, 743]⟩,
  ⟨866329, 11, [2, 2, 2, 3, 36097]⟩,
  ⟨1167449, 3, [2, 2, 2, 145931]⟩,
  ⟨1197017, 3, [2, 2, 2, 149627]⟩,
  ⟨6718489, 19, [2, 2, 2, 3, 7, 7, 29, 197]⟩,
  ⟨8127961, 17, [2, 2, 2, 3, 5, 67733]⟩,
  ⟨14283673, 5, [2, 2, 2, 3, 13, 17, 2693]⟩,
  ⟨19485337, 5, [2, 2, 2, 3, 13, 19, 19, 173]⟩,
  ⟨48037081, 17, [2, 2, 2, 3, 5, 7, 13, 53, 83]⟩,
  ⟨232096537, 5, [2, 2, 2, 3, 3, 3, 7, 7, 21929]⟩,
  ⟨1706822489, 15, [2, 2, 2, 7, 7, 613, 7103]⟩,
  ⟨4868266969, 7, [2, 2, 2, 3, 3, 3, 22538273]⟩,
  ⟨11411291417, 3, [2, 2, 2, 7, 203773061]⟩,
  ⟨100648118041, 17, [2, 2, 2, 3, 5, 29, 47, 563, 1093]⟩,
  ⟨32147832919817717593, 22, [2, 2, 2, 3, 7, 7, 61, 223, 829, 1063, 1279, 1783]⟩,
  ⟨571124447842652766617, 3, [2, 2, 2, 7613141, 9377280150247]⟩,
  ⟨1809873235795386729241, 23, [2, 2, 2, 3, 3, 5, 7, 13, 59, 163, 1741, 3541, 931837]⟩,
  ⟨62779574892815645663533519513, 5, [2, 2, 2, 3, 3, 3, 7, 13, 17, 17, 37, 43, 109, 251, 1471, 1609, 9601, 11173]⟩,
  ⟨2096940470909067558575566985954393, 5, [2, 2, 2, 7, 673, 282666675661, 196837753163384369]⟩]

private def lucasPage26 : List LucasRow := [
  ]

private def lucasPage27 : List LucasRow := [
  ⟨283, 3, [2, 3, 47]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨859, 2, [2, 3, 11, 13]⟩,
  ⟨1051, 7, [2, 3, 5, 5, 7]⟩,
  ⟨1307, 2, [2, 653]⟩,
  ⟨1499, 2, [2, 7, 107]⟩,
  ⟨2011, 3, [2, 3, 5, 67]⟩,
  ⟨2203, 5, [2, 3, 367]⟩,
  ⟨2843, 2, [2, 7, 7, 29]⟩,
  ⟨2971, 10, [2, 3, 3, 3, 5, 11]⟩,
  ⟨3803, 2, [2, 1901]⟩,
  ⟨3931, 2, [2, 3, 5, 131]⟩,
  ⟨5147, 2, [2, 31, 83]⟩,
  ⟨6427, 3, [2, 3, 3, 3, 7, 17]⟩,
  ⟨29851, 2, [2, 3, 5, 5, 199]⟩,
  ⟨32603, 2, [2, 16301]⟩,
  ⟨37339, 3, [2, 3, 7, 7, 127]⟩,
  ⟨41051, 2, [2, 5, 5, 821]⟩,
  ⟨58907, 2, [2, 29453]⟩,
  ⟨94427, 2, [2, 31, 1523]⟩,
  ⟨112859, 2, [2, 73, 773]⟩,
  ⟨148123, 2, [2, 3, 3, 3, 13, 211]⟩,
  ⟨319387, 2, [2, 3, 53231]⟩,
  ⟨412891, 3, [2, 3, 5, 13763]⟩,
  ⟨877531, 2, [2, 3, 5, 29251]⟩,
  ⟨1073243, 2, [2, 536621]⟩,
  ⟨1204507, 5, [2, 3, 3, 61, 1097]⟩,
  ⟨1391323, 2, [2, 3, 67, 3461]⟩,
  ⟨4353691, 2, [2, 3, 5, 11, 79, 167]⟩,
  ⟨5076443, 2, [2, 7, 479, 757]⟩,
  ⟨5591899, 2, [2, 3, 3, 13, 23, 1039]⟩,
  ⟨24109339, 2, [2, 3, 11, 365293]⟩,
  ⟨480393499, 2, [2, 3, 13, 2287, 2693]⟩,
  ⟨1361917211, 2, [2, 5, 136191721]⟩,
  ⟨1708157531, 2, [2, 5, 109, 1567117]⟩,
  ⟨26383494491, 2, [2, 5, 15493, 170293]⟩,
  ⟨56651998171, 2, [2, 3, 5, 1888399939]⟩,
  ⟨138877837403, 2, [2, 69438918701]⟩,
  ⟨781053596251, 3, [2, 3, 5, 5, 5, 5, 208280959]⟩,
  ⟨11016462577051, 2, [2, 3, 3, 5, 5, 7, 31, 103, 149, 7351]⟩,
  ⟨576601210794774030777521445754267, 2, [2, 3, 17, 1318861, 1438537, 1655981, 1799285027599]⟩]

private def lucasPage28 : List LucasRow := [
  ]

private def lucasPage29 : List LucasRow := [
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨349, 2, [2, 2, 3, 29]⟩,
  ⟨541, 2, [2, 2, 3, 3, 3, 5]⟩,
  ⟨733, 6, [2, 2, 3, 61]⟩,
  ⟨797, 2, [2, 2, 199]⟩,
  ⟨1117, 2, [2, 2, 3, 3, 31]⟩,
  ⟨1181, 7, [2, 2, 5, 59]⟩,
  ⟨1373, 2, [2, 2, 7, 7, 7]⟩,
  ⟨1693, 2, [2, 2, 3, 3, 47]⟩,
  ⟨1949, 2, [2, 2, 487]⟩,
  ⟨2333, 2, [2, 2, 11, 53]⟩,
  ⟨3037, 2, [2, 2, 3, 11, 23]⟩,
  ⟨4957, 2, [2, 2, 3, 7, 59]⟩,
  ⟨5981, 3, [2, 2, 5, 13, 23]⟩,
  ⟨10589, 2, [2, 2, 2647]⟩,
  ⟨11933, 2, [2, 2, 19, 157]⟩,
  ⟨17117, 3, [2, 2, 11, 389]⟩,
  ⟨30941, 2, [2, 2, 5, 7, 13, 17]⟩,
  ⟨44701, 2, [2, 2, 3, 5, 5, 149]⟩,
  ⟨98269, 2, [2, 2, 3, 19, 431]⟩,
  ⟨233437, 5, [2, 2, 3, 7, 7, 397]⟩,
  ⟨351773, 2, [2, 2, 87943]⟩,
  ⟨993821, 2, [2, 2, 5, 17, 37, 79]⟩,
  ⟨1535837, 2, [2, 2, 599, 641]⟩,
  ⟨1772893, 17, [2, 2, 3, 3, 11, 11, 11, 37]⟩,
  ⟨2197469, 2, [2, 2, 7, 13, 6037]⟩,
  ⟨11078936989, 2, [2, 2, 3, 7, 131892107]⟩,
  ⟨24903325661, 2, [2, 2, 5, 199, 397, 15761]⟩,
  ⟨96427561501, 2, [2, 2, 3, 3, 5, 5, 5, 17, 31, 73, 557]⟩,
  ⟨324689634013, 2, [2, 2, 3, 17, 18787, 84719]⟩,
  ⟨814027235869, 6, [2, 2, 3, 3, 3, 7, 7, 11, 23, 607993]⟩,
  ⟨251059142817757, 14, [2, 2, 3, 3, 3, 7, 13, 43, 251, 1471, 1609]⟩,
  ⟨29785404613009501, 19, [2, 2, 3, 3, 5, 5, 5, 7, 7, 13, 6379, 1628917]⟩,
  ⟨109912203092239643840221, 10, [2, 2, 3, 3, 5, 7, 7, 7, 19, 127, 199, 523, 29989, 236377]⟩,
  ⟨811141785630879065603160541, 17, [2, 2, 3, 5, 36541, 889453, 5336717, 77941349]⟩]

private def lucasPage30 : List LucasRow := [
  ]

private def lucasPage31 : List LucasRow := [
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨479, 13, [2, 239]⟩,
  ⟨607, 3, [2, 3, 101]⟩,
  ⟨863, 5, [2, 431]⟩,
  ⟨991, 6, [2, 3, 3, 5, 11]⟩,
  ⟨1567, 3, [2, 3, 3, 3, 29]⟩,
  ⟨1759, 6, [2, 3, 293]⟩,
  ⟨1951, 3, [2, 3, 5, 5, 13]⟩,
  ⟨2143, 3, [2, 3, 3, 7, 17]⟩,
  ⟨2207, 5, [2, 1103]⟩,
  ⟨2399, 11, [2, 11, 109]⟩,
  ⟨3167, 5, [2, 1583]⟩,
  ⟨4639, 3, [2, 3, 773]⟩,
  ⟨4703, 5, [2, 2351]⟩,
  ⟨4831, 3, [2, 3, 5, 7, 23]⟩,
  ⟨5023, 3, [2, 3, 3, 3, 3, 31]⟩,
  ⟨5279, 7, [2, 7, 13, 29]⟩,
  ⟨10847, 5, [2, 11, 17, 29]⟩,
  ⟨12959, 7, [2, 11, 19, 31]⟩,
  ⟨17183, 5, [2, 11, 11, 71]⟩,
  ⟨20639, 11, [2, 17, 607]⟩,
  ⟨29983, 5, [2, 3, 19, 263]⟩,
  ⟨30431, 11, [2, 5, 17, 179]⟩,
  ⟨70687, 5, [2, 3, 3, 3, 7, 11, 17]⟩,
  ⟨160031, 11, [2, 5, 13, 1231]⟩,
  ⟨264031, 12, [2, 3, 5, 13, 677]⟩,
  ⟨598303, 5, [2, 3, 3, 43, 773]⟩,
  ⟨2643871, 3, [2, 3, 5, 88129]⟩,
  ⟨2993311, 15, [2, 3, 3, 5, 79, 421]⟩,
  ⟨5306527, 5, [2, 3, 3, 3, 98269]⟩,
  ⟨8576671, 3, [2, 3, 5, 17, 67, 251]⟩,
  ⟨8990239, 3, [2, 3, 151, 9923]⟩,
  ⟨43580447, 7, [2, 7, 13, 23, 29, 359]⟩,
  ⟨44236319, 7, [2, 7, 7, 31, 14561]⟩,
  ⟨19481464031, 7, [2, 5, 7, 6287, 44267]⟩,
  ⟨21570026591, 7, [2, 5, 7, 401, 768437]⟩,
  ⟨13625956967612438879, 17, [2, 11, 13, 94951, 319387, 1571029]⟩,
  ⟨434995922491317607327, 5, [2, 3, 977, 3011, 14947, 37379, 44111]⟩]

private def lucasPage32 : List LucasRow := [
  ]

private def lucasPage33 : List LucasRow := [
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨353, 3, [2, 2, 2, 2, 2, 11]⟩,
  ⟨673, 5, [2, 2, 2, 2, 2, 3, 7]⟩,
  ⟨1249, 7, [2, 2, 2, 2, 2, 3, 13]⟩,
  ⟨1889, 3, [2, 2, 2, 2, 2, 59]⟩,
  ⟨2017, 5, [2, 2, 2, 2, 2, 3, 3, 7]⟩,
  ⟨2273, 3, [2, 2, 2, 2, 2, 71]⟩,
  ⟨2657, 3, [2, 2, 2, 2, 2, 83]⟩,
  ⟨3361, 22, [2, 2, 2, 2, 2, 3, 5, 7]⟩,
  ⟨5153, 5, [2, 2, 2, 2, 2, 7, 23]⟩,
  ⟨6689, 3, [2, 2, 2, 2, 2, 11, 19]⟩,
  ⟨8161, 7, [2, 2, 2, 2, 2, 3, 5, 17]⟩,
  ⟨8353, 5, [2, 2, 2, 2, 2, 3, 3, 29]⟩,
  ⟨13217, 3, [2, 2, 2, 2, 2, 7, 59]⟩,
  ⟨13537, 7, [2, 2, 2, 2, 2, 3, 3, 47]⟩,
  ⟨14561, 6, [2, 2, 2, 2, 2, 5, 7, 13]⟩,
  ⟨15073, 5, [2, 2, 2, 2, 2, 3, 157]⟩,
  ⟨17569, 11, [2, 2, 2, 2, 2, 3, 3, 61]⟩,
  ⟨20129, 3, [2, 2, 2, 2, 2, 17, 37]⟩,
  ⟨30241, 11, [2, 2, 2, 2, 2, 3, 3, 3, 5, 7]⟩,
  ⟨84449, 3, [2, 2, 2, 2, 2, 7, 13, 29]⟩,
  ⟨384481, 7, [2, 2, 2, 2, 2, 3, 3, 3, 5, 89]⟩,
  ⟨491489, 3, [2, 2, 2, 2, 2, 15359]⟩,
  ⟨552481, 7, [2, 2, 2, 2, 2, 3, 5, 1151]⟩,
  ⟨660449, 3, [2, 2, 2, 2, 2, 20639]⟩,
  ⟨927137, 3, [2, 2, 2, 2, 2, 7, 4139]⟩,
  ⟨1396513, 11, [2, 2, 2, 2, 2, 3, 3, 13, 373]⟩,
  ⟨1721441, 3, [2, 2, 2, 2, 2, 5, 7, 29, 53]⟩,
  ⟨1806113, 3, [2, 2, 2, 2, 2, 7, 11, 733]⟩,
  ⟨2961121, 13, [2, 2, 2, 2, 2, 3, 5, 31, 199]⟩,
  ⟨3516001, 14, [2, 2, 2, 2, 2, 3, 5, 5, 5, 293]⟩,
  ⟨4216801, 22, [2, 2, 2, 2, 2, 3, 5, 5, 7, 251]⟩,
  ⟨6304673, 3, [2, 2, 2, 2, 2, 11, 17911]⟩,
  ⟨14864609, 3, [2, 2, 2, 2, 2, 11, 11, 11, 349]⟩,
  ⟨22538273, 3, [2, 2, 2, 2, 2, 704321]⟩,
  ⟨39449441, 7, [2, 2, 2, 2, 2, 5, 79, 3121]⟩,
  ⟨917087137, 5, [2, 2, 2, 2, 2, 3, 7, 7, 19, 31, 331]⟩,
  ⟨3276517921, 19, [2, 2, 2, 2, 2, 3, 5, 13, 13, 13, 13, 239]⟩,
  ⟨7384865953, 10, [2, 2, 2, 2, 2, 3, 461, 166867]⟩,
  ⟨15991874273, 3, [2, 2, 2, 2, 2, 11, 31, 83, 17657]⟩,
  ⟨161093043169, 19, [2, 2, 2, 2, 2, 3, 73, 421, 54601]⟩,
  ⟨372649725281, 3, [2, 2, 2, 2, 2, 5, 7, 31, 71, 151169]⟩,
  ⟨2051945602849, 23, [2, 2, 2, 2, 2, 3, 3, 19, 41, 9146099]⟩,
  ⟨6041730265889, 3, [2, 2, 2, 2, 2, 1723, 3361, 32603]⟩,
  ⟨9468940004449, 22, [2, 2, 2, 2, 2, 3, 19, 4603, 1127809]⟩,
  ⟨47499457809697, 5, [2, 2, 2, 2, 2, 3, 67, 7384865953]⟩,
  ⟨23971944503021153, 3, [2, 2, 2, 2, 2, 11, 17, 71, 56422630543]⟩,
  ⟨50544702849929377, 5, [2, 2, 2, 2, 2, 3, 11, 17, 61, 7321, 6304673]⟩,
  ⟨703207451121161180833, 10, [2, 2, 2, 2, 2, 3, 3, 11, 71, 97, 1373, 21881, 1072829]⟩,
  ⟨298001434996696772340986314384801, 11, [2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 17, 107, 229, 3137, 4201, 15601, 161093043169]⟩]

private def lucasPage34 : List LucasRow := [
  ]

private def lucasPage35 : List LucasRow := [
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨227, 2, [2, 113]⟩,
  ⟨419, 2, [2, 11, 19]⟩,
  ⟨547, 2, [2, 3, 7, 13]⟩,
  ⟨739, 3, [2, 3, 3, 41]⟩,
  ⟨1123, 2, [2, 3, 11, 17]⟩,
  ⟨1187, 2, [2, 593]⟩,
  ⟨1699, 3, [2, 3, 283]⟩,
  ⟨2083, 2, [2, 3, 347]⟩,
  ⟨2531, 2, [2, 5, 11, 23]⟩,
  ⟨3491, 2, [2, 5, 349]⟩,
  ⟨5347, 3, [2, 3, 3, 3, 3, 3, 11]⟩,
  ⟨5923, 2, [2, 3, 3, 7, 47]⟩,
  ⟨14947, 2, [2, 3, 47, 53]⟩,
  ⟨15971, 2, [2, 5, 1597]⟩,
  ⟨18787, 2, [2, 3, 31, 101]⟩,
  ⟨32099, 2, [2, 11, 1459]⟩,
  ⟨42019, 2, [2, 3, 47, 149]⟩,
  ⟨101027, 2, [2, 50513]⟩,
  ⟨171043, 2, [2, 3, 29, 983]⟩,
  ⟨196771, 2, [2, 3, 5, 7, 937]⟩,
  ⟨246947, 2, [2, 7, 31, 569]⟩,
  ⟨1084451, 2, [2, 5, 5, 23, 23, 41]⟩,
  ⟨1275683, 2, [2, 637841]⟩,
  ⟨2513123, 2, [2, 661, 1901]⟩,
  ⟨3773027, 2, [2, 1886513]⟩,
  ⟨6855971, 2, [2, 5, 11, 62327]⟩,
  ⟨20241187, 2, [2, 3, 7, 17, 28349]⟩,
  ⟨21302947, 23, [2, 3, 3, 3, 7, 7, 83, 97]⟩,
  ⟨47047331, 2, [2, 5, 11, 17, 139, 181]⟩,
  ⟨47691619, 3, [2, 3, 13, 137, 4463]⟩,
  ⟨86123299, 2, [2, 3, 109, 131687]⟩,
  ⟨326876707, 3, [2, 3, 3, 13, 1396909]⟩,
  ⟨52379047267, 2, [2, 3, 7, 13, 31, 61, 97, 523]⟩,
  ⟨465900166691, 2, [2, 5, 7, 1123, 5926729]⟩,
  ⟨555085255645420259, 2, [2, 11, 2837, 8893601686247]⟩,
  ⟨837197335075000483, 3, [2, 3, 3, 11, 4228269369065659]⟩,
  ⟨25061845458479893445539, 10, [2, 3, 3, 13, 20021, 94427, 56651998171]⟩,
  ⟨3016442826067111579027810742400547, 2, [2, 3, 11, 661, 69143236282655104273318909421]⟩]

private def lucasPage36 : List LucasRow := [
  ]

private def lucasPage37 : List LucasRow := [
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨293, 2, [2, 2, 73]⟩,
  ⟨421, 2, [2, 2, 3, 5, 7]⟩,
  ⟨613, 2, [2, 2, 3, 3, 17]⟩,
  ⟨677, 2, [2, 2, 13, 13]⟩,
  ⟨997, 7, [2, 2, 3, 83]⟩,
  ⟨1381, 2, [2, 2, 3, 5, 23]⟩,
  ⟨8933, 2, [2, 2, 7, 11, 29]⟩,
  ⟨11173, 5, [2, 2, 3, 7, 7, 19]⟩,
  ⟨19301, 2, [2, 2, 5, 5, 193]⟩,
  ⟨29989, 2, [2, 2, 3, 3, 7, 7, 17]⟩,
  ⟨88741, 2, [2, 2, 3, 3, 5, 17, 29]⟩,
  ⟨145829, 2, [2, 2, 36457]⟩,
  ⟨189733, 2, [2, 2, 3, 97, 163]⟩,
  ⟨1664101, 11, [2, 2, 3, 3, 5, 5, 43, 43]⟩,
  ⟨2426789, 2, [2, 2, 7, 13, 59, 113]⟩,
  ⟨5835173, 2, [2, 2, 7, 271, 769]⟩,
  ⟨8522341, 2, [2, 2, 3, 5, 142039]⟩,
  ⟨71732389, 2, [2, 2, 3, 7, 13, 13, 31, 163]⟩,
  ⟨77053541, 2, [2, 2, 5, 3852677]⟩,
  ⟨77941349, 2, [2, 2, 19485337]⟩,
  ⟨351837221, 2, [2, 2, 5, 7, 2513123]⟩,
  ⟨1445413861, 2, [2, 2, 3, 3, 5, 11, 59, 12373]⟩,
  ⟨3158528101, 2, [2, 2, 3, 5, 5, 7, 13, 127, 911]⟩,
  ⟨5718469541, 2, [2, 2, 5, 7, 7, 5835173]⟩,
  ⟨11488911589, 2, [2, 2, 3, 3, 3, 7, 11, 37, 37339]⟩,
  ⟨12936304421, 2, [2, 2, 5, 13, 13, 41, 277, 337]⟩,
  ⟨18871143464293, 2, [2, 2, 3, 7, 19, 41, 67, 163, 26407]⟩,
  ⟨6115909044841454629, 14, [2, 2, 3, 3, 3, 7, 11, 19, 37, 590077, 1772893]⟩,
  ⟨6765811783780036261, 10, [2, 2, 3, 5, 7, 13, 19, 31, 37, 43, 67, 137, 144061]⟩,
  ⟨2664128404134007786366568953129253, 2, [2, 2, 19, 113, 4349, 19319, 516349, 7150653381392141]⟩]

private def lucasPage38 : List LucasRow := [
  ]

private def lucasPage39 : List LucasRow := [
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨167, 5, [2, 83]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨487, 3, [2, 3, 3, 3, 3, 3]⟩,
  ⟨743, 5, [2, 7, 53]⟩,
  ⟨1063, 3, [2, 3, 3, 59]⟩,
  ⟨1831, 3, [2, 3, 5, 61]⟩,
  ⟨2087, 5, [2, 7, 149]⟩,
  ⟨2663, 5, [2, 11, 11, 11]⟩,
  ⟨2791, 6, [2, 3, 3, 5, 31]⟩,
  ⟨4967, 5, [2, 13, 191]⟩,
  ⟨5351, 11, [2, 5, 5, 107]⟩,
  ⟨5479, 3, [2, 3, 11, 83]⟩,
  ⟨6823, 3, [2, 3, 3, 379]⟩,
  ⟨9511, 3, [2, 3, 5, 317]⟩,
  ⟨20903, 5, [2, 7, 1493]⟩,
  ⟨26407, 5, [2, 3, 3, 3, 3, 163]⟩,
  ⟨47527, 3, [2, 3, 89, 89]⟩,
  ⟨93607, 3, [2, 3, 15601]⟩,
  ⟨94951, 6, [2, 3, 3, 5, 5, 211]⟩,
  ⟨126311, 23, [2, 5, 17, 743]⟩,
  ⟨126631, 6, [2, 3, 3, 3, 5, 7, 67]⟩,
  ⟨131687, 5, [2, 65843]⟩,
  ⟨574183, 3, [2, 3, 3, 3, 7, 7, 7, 31]⟩,
  ⟨1395943, 3, [2, 3, 197, 1181]⟩,
  ⟨18676583, 5, [2, 19, 491489]⟩,
  ⟨996625831, 12, [2, 3, 5, 139, 199, 1201]⟩,
  ⟨1676483623, 3, [2, 3, 3, 3, 11, 349, 8087]⟩,
  ⟨28070044711, 3, [2, 3, 5, 935668157]⟩,
  ⟨30152894311, 3, [2, 3, 3, 5, 7, 7, 11, 31, 20051]⟩,
  ⟨8893601686247, 5, [2, 100411, 44285993]⟩,
  ⟨9377280150247, 3, [2, 3, 3, 41, 24107, 527081]⟩,
  ⟨1750258119644519, 7, [2, 11, 11, 7232471568779]⟩,
  ⟨1940350890330343, 3, [2, 3, 3, 7, 19, 59, 61, 97, 353, 6577]⟩,
  ⟨47834644354838156839, 3, [2, 3, 11, 739, 8527, 98519, 1167449]⟩,
  ⟨2519545342349331183143, 5, [2, 23, 42899, 2197469, 581024467]⟩,
  ⟨1782803049176515245950183, 5, [2, 7, 127343074941179660425013]⟩,
  ⟨362759437743508955104646759, 19, [2, 17, 3715757, 2871392081815431791]⟩]

private def lucasPage40 : List LucasRow := [
  ]

private def lucasPage41 : List LucasRow := [
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨617, 3, [2, 2, 2, 7, 11]⟩,
  ⟨937, 5, [2, 2, 2, 3, 3, 13]⟩,
  ⟨1129, 11, [2, 2, 2, 3, 47]⟩,
  ⟨1193, 3, [2, 2, 2, 149]⟩,
  ⟨1321, 13, [2, 2, 2, 3, 5, 11]⟩,
  ⟨2729, 3, [2, 2, 2, 11, 31]⟩,
  ⟨2857, 11, [2, 2, 2, 3, 7, 17]⟩,
  ⟨3049, 11, [2, 2, 2, 3, 127]⟩,
  ⟨3433, 5, [2, 2, 2, 3, 11, 13]⟩,
  ⟨4201, 11, [2, 2, 2, 3, 5, 5, 7]⟩,
  ⟨9833, 3, [2, 2, 2, 1229]⟩,
  ⟨12073, 7, [2, 2, 2, 3, 503]⟩,
  ⟨14633, 3, [2, 2, 2, 31, 59]⟩,
  ⟨15401, 6, [2, 2, 2, 5, 5, 7, 11]⟩,
  ⟨19433, 3, [2, 2, 2, 7, 347]⟩,
  ⟨21929, 3, [2, 2, 2, 2741]⟩,
  ⟨36457, 5, [2, 2, 2, 3, 7, 7, 31]⟩,
  ⟨140521, 7, [2, 2, 2, 3, 5, 1171]⟩,
  ⟨151273, 5, [2, 2, 2, 3, 3, 11, 191]⟩,
  ⟨156841, 14, [2, 2, 2, 3, 5, 1307]⟩,
  ⟨527081, 3, [2, 2, 2, 5, 13177]⟩,
  ⟨2197609, 13, [2, 2, 2, 3, 7, 103, 127]⟩,
  ⟨3500201, 3, [2, 2, 2, 5, 5, 11, 37, 43]⟩,
  ⟨9589289, 3, [2, 2, 2, 1198661]⟩,
  ⟨44285993, 3, [2, 2, 2, 5535749]⟩,
  ⟨87683177, 3, [2, 2, 2, 7, 19, 23, 3583]⟩,
  ⟨89589673, 5, [2, 2, 2, 3, 3, 3, 414767]⟩,
  ⟨136191721, 17, [2, 2, 2, 3, 5, 7, 73, 2221]⟩,
  ⟨201261481, 13, [2, 2, 2, 3, 5, 7, 239597]⟩,
  ⟨534027881, 3, [2, 2, 2, 5, 59, 226283]⟩,
  ⟨52129070633, 3, [2, 2, 2, 107, 7741, 7867]⟩,
  ⟨2891083442729, 3, [2, 2, 2, 13, 37, 251, 2993311]⟩,
  ⟨73467869634582697, 10, [2, 2, 2, 3, 3, 3, 3, 3, 7, 13, 211, 647, 1531, 1987]⟩]

private def lucasPage42 : List LucasRow := [
  ]

private def lucasPage43 : List LucasRow := [
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨491, 2, [2, 5, 7, 7]⟩,
  ⟨619, 2, [2, 3, 103]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨811, 3, [2, 3, 3, 3, 3, 5]⟩,
  ⟨1259, 2, [2, 17, 37]⟩,
  ⟨1451, 2, [2, 5, 5, 29]⟩,
  ⟨1579, 3, [2, 3, 263]⟩,
  ⟨2347, 3, [2, 3, 17, 23]⟩,
  ⟨3499, 2, [2, 3, 11, 53]⟩,
  ⟨4139, 2, [2, 2069]⟩,
  ⟨4523, 5, [2, 7, 17, 19]⟩,
  ⟨4651, 3, [2, 3, 5, 5, 31]⟩,
  ⟨6379, 2, [2, 3, 1063]⟩,
  ⟨7211, 2, [2, 5, 7, 103]⟩,
  ⟨16811, 7, [2, 5, 41, 41]⟩,
  ⟨20011, 12, [2, 3, 5, 23, 29]⟩,
  ⟨24107, 2, [2, 17, 709]⟩,
  ⟨26987, 2, [2, 103, 131]⟩,
  ⟨30187, 5, [2, 3, 3, 3, 13, 43]⟩,
  ⟨44267, 2, [2, 22133]⟩,
  ⟨61291, 3, [2, 3, 3, 3, 5, 227]⟩,
  ⟨95531, 2, [2, 5, 41, 233]⟩,
  ⟨192811, 2, [2, 3, 5, 6427]⟩,
  ⟨226283, 2, [2, 7, 7, 2309]⟩,
  ⟨282091, 3, [2, 3, 5, 9403]⟩,
  ⟨579883, 3, [2, 3, 127, 761]⟩,
  ⟨4008619, 3, [2, 3, 3, 79, 2819]⟩,
  ⟨93853931, 2, [2, 5, 181, 51853]⟩,
  ⟨150332843, 2, [2, 11, 73, 93607]⟩,
  ⟨188686763, 2, [2, 11, 8576671]⟩,
  ⟨202607147, 2, [2, 7, 19, 761681]⟩,
  ⟨13739597803, 2, [2, 3, 3, 7, 71, 1535837]⟩,
  ⟨601479790507, 3, [2, 3, 3, 3, 3, 7, 530405459]⟩,
  ⟨805243954219, 2, [2, 3, 11, 37, 101, 3264829]⟩,
  ⟨4242586390571, 6, [2, 5, 11, 38568967187]⟩,
  ⟨25977783867691, 3, [2, 3, 5, 19, 29, 31, 50695283]⟩,
  ⟨32528030679467, 2, [2, 7, 853, 2723834423]⟩,
  ⟨61852291453291, 2, [2, 3, 5, 13, 131, 1210653581]⟩,
  ⟨579189657172292026411, 3, [2, 3, 5, 11, 23, 1553, 13367, 55219, 66571]⟩,
  ⟨303309617049998388989376043, 3, [2, 3, 7, 29, 1747, 142543030393176192727]⟩,
  ⟨607127818287731321660577427051, 3, [2, 3, 5, 5, 11, 19, 151273, 128020985937141860471]⟩,
  ⟨76245442970561142995885817173227, 2, [2, 3, 13, 23, 74415037, 571124447842652766617]⟩]

private def lucasPage44 : List LucasRow := [
  ]

private def lucasPage45 : List LucasRow := [
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨557, 2, [2, 2, 139]⟩,
  ⟨877, 2, [2, 2, 3, 73]⟩,
  ⟨941, 2, [2, 2, 5, 47]⟩,
  ⟨1069, 6, [2, 2, 3, 89]⟩,
  ⟨1453, 2, [2, 2, 3, 11, 11]⟩,
  ⟨1709, 3, [2, 2, 7, 61]⟩,
  ⟨1901, 2, [2, 2, 5, 5, 19]⟩,
  ⟨2029, 2, [2, 2, 3, 13, 13]⟩,
  ⟨2221, 2, [2, 2, 3, 5, 37]⟩,
  ⟨2861, 2, [2, 2, 5, 11, 13]⟩,
  ⟨4013, 2, [2, 2, 17, 59]⟩,
  ⟨5101, 6, [2, 2, 3, 5, 5, 17]⟩,
  ⟨6317, 2, [2, 2, 1579]⟩,
  ⟨7789, 2, [2, 2, 3, 11, 59]⟩,
  ⟨16301, 2, [2, 2, 5, 5, 163]⟩,
  ⟨19501, 2, [2, 2, 3, 5, 5, 5, 13]⟩,
  ⟨26029, 6, [2, 2, 3, 3, 3, 241]⟩,
  ⟨60589, 2, [2, 2, 3, 3, 3, 3, 11, 17]⟩,
  ⟨69677, 2, [2, 2, 17419]⟩,
  ⟨119981, 2, [2, 2, 5, 7, 857]⟩,
  ⟨121453, 6, [2, 2, 3, 29, 349]⟩,
  ⟨182509, 6, [2, 2, 3, 67, 227]⟩,
  ⟨239597, 3, [2, 2, 7, 43, 199]⟩,
  ⟨365293, 2, [2, 2, 3, 3, 73, 139]⟩,
  ⟨430957, 2, [2, 2, 3, 3, 11971]⟩,
  ⟨536621, 2, [2, 2, 5, 7, 3833]⟩,
  ⟨665069, 2, [2, 2, 23, 7229]⟩,
  ⟨889453, 2, [2, 2, 3, 3, 31, 797]⟩,
  ⟨1396909, 6, [2, 2, 3, 3, 38803]⟩,
  ⟨1655981, 2, [2, 2, 5, 82799]⟩,
  ⟨2454637, 5, [2, 2, 3, 59, 3467]⟩,
  ⟨3409261, 6, [2, 2, 3, 5, 56821]⟩,
  ⟨3715757, 2, [2, 2, 11, 84449]⟩,
  ⟨12590189, 2, [2, 2, 13, 242119]⟩,
  ⟨56277101, 2, [2, 2, 5, 5, 11, 11, 4651]⟩,
  ⟨84241453, 5, [2, 2, 3, 37, 189733]⟩,
  ⟨113229229, 10, [2, 2, 3, 7, 1347967]⟩,
  ⟨217869037, 2, [2, 2, 3, 7, 11, 235789]⟩,
  ⟨5908670381, 2, [2, 2, 5, 139, 277, 7673]⟩,
  ⟨19408913261, 2, [2, 2, 5, 11, 17, 373, 13913]⟩,
  ⟨69438918701, 2, [2, 2, 5, 5, 109, 6370543]⟩,
  ⟨5695679040941, 2, [2, 2, 5, 7, 2137, 3967, 4799]⟩,
  ⟨126867415853933, 2, [2, 2, 13, 2439757997191]⟩,
  ⟨54865148032607481054509, 2, [2, 2, 11, 11, 137, 829, 8537, 20233, 5778439]⟩,
  ⟨654310030787252914425733357, 5, [2, 2, 3, 13, 31, 467, 1722739, 168174800019067]⟩,
  ⟨69143236282655104273318909421, 2, [2, 2, 5, 7, 493880259161822173380849353]⟩,
  ⟨751410597400064602523400427092397, 2, [2, 2, 3, 3, 7, 7, 17, 19, 31, 37, 67, 4423, 128674369, 30152894311]⟩]

private def lucasPage46 : List LucasRow := [
  ]

private def lucasPage47 : List LucasRow := [
  ⟨47, 5, [2, 23]⟩,
  ⟨239, 7, [2, 7, 17]⟩,
  ⟨367, 6, [2, 3, 61]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨751, 3, [2, 3, 5, 5, 5]⟩,
  ⟨1327, 3, [2, 3, 13, 17]⟩,
  ⟨1583, 5, [2, 7, 113]⟩,
  ⟨2287, 19, [2, 3, 3, 127]⟩,
  ⟨2351, 13, [2, 5, 5, 47]⟩,
  ⟨3119, 7, [2, 1559]⟩,
  ⟨3823, 3, [2, 3, 7, 7, 13]⟩,
  ⟨4271, 7, [2, 5, 7, 61]⟩,
  ⟨4463, 5, [2, 23, 97]⟩,
  ⟨8111, 11, [2, 5, 811]⟩,
  ⟨9391, 3, [2, 3, 5, 313]⟩,
  ⟨9967, 3, [2, 3, 11, 151]⟩,
  ⟨11503, 3, [2, 3, 3, 3, 3, 71]⟩,
  ⟨15919, 6, [2, 3, 7, 379]⟩,
  ⟨17327, 5, [2, 8663]⟩,
  ⟨53231, 23, [2, 5, 5323]⟩,
  ⟨53551, 3, [2, 3, 3, 5, 5, 7, 17]⟩,
  ⟨55663, 3, [2, 3, 9277]⟩,
  ⟨62383, 5, [2, 3, 37, 281]⟩,
  ⟨82799, 13, [2, 41399]⟩,
  ⟨84719, 13, [2, 42359]⟩,
  ⟨238639, 3, [2, 3, 31, 1283]⟩,
  ⟨268207, 5, [2, 3, 44701]⟩,
  ⟨414767, 5, [2, 11, 17, 1109]⟩,
  ⟨531823, 3, [2, 3, 151, 587]⟩,
  ⟨888623, 5, [2, 7, 63473]⟩,
  ⟨6370543, 3, [2, 3, 3, 3, 117973]⟩,
  ⟨6731183, 5, [2, 3365591]⟩,
  ⟨60307567, 3, [2, 3, 11, 491, 1861]⟩,
  ⟨398137391, 7, [2, 5, 7, 37, 347, 443]⟩,
  ⟨3703062191, 17, [2, 5, 19, 19, 41, 127, 197]⟩,
  ⟨153436090543, 3, [2, 3, 7, 37, 73, 751, 1801]⟩,
  ⟨507307398127, 3, [2, 3, 101, 5153, 162457]⟩,
  ⟨516879573103, 3, [2, 3, 3, 19, 9103, 166027]⟩,
  ⟨3740221981231, 13, [2, 3, 5, 7, 23, 47, 1399, 11777]⟩,
  ⟨9172517723119, 3, [2, 3, 3, 3, 169861439317]⟩,
  ⟨1189053246917359, 3, [2, 3, 3, 66058513717631]⟩,
  ⟨1890149702927663, 5, [2, 11, 11, 7810535962511]⟩,
  ⟨1990436931425263, 6, [2, 3, 31, 127, 266447, 316243]⟩,
  ⟨2871392081815431791, 7, [2, 5, 7, 11, 5101, 731048936627]⟩,
  ⟨3693170746409441903, 5, [2, 11, 73, 402137, 5718469541]⟩]

private def lucasPage48 : List LucasRow := [
  ]

private def lucasPage49 : List LucasRow := [
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨881, 3, [2, 2, 2, 2, 5, 11]⟩,
  ⟨1009, 11, [2, 2, 2, 2, 3, 3, 7]⟩,
  ⟨1201, 11, [2, 2, 2, 2, 3, 5, 5]⟩,
  ⟨2161, 23, [2, 2, 2, 2, 3, 3, 3, 5]⟩,
  ⟨3121, 7, [2, 2, 2, 2, 3, 5, 13]⟩,
  ⟨6449, 3, [2, 2, 2, 2, 13, 31]⟩,
  ⟨6577, 5, [2, 2, 2, 2, 3, 137]⟩,
  ⟨9521, 3, [2, 2, 2, 2, 5, 7, 17]⟩,
  ⟨10289, 3, [2, 2, 2, 2, 643]⟩,
  ⟨13873, 5, [2, 2, 2, 2, 3, 17, 17]⟩,
  ⟨15601, 23, [2, 2, 2, 2, 3, 5, 5, 13]⟩,
  ⟨17393, 3, [2, 2, 2, 2, 1087]⟩,
  ⟨21617, 3, [2, 2, 2, 2, 7, 193]⟩,
  ⟨32561, 6, [2, 2, 2, 2, 5, 11, 37]⟩,
  ⟨33457, 10, [2, 2, 2, 2, 3, 17, 41]⟩,
  ⟨34033, 7, [2, 2, 2, 2, 3, 709]⟩,
  ⟨49201, 7, [2, 2, 2, 2, 3, 5, 5, 41]⟩,
  ⟨63473, 3, [2, 2, 2, 2, 3967]⟩,
  ⟨109169, 3, [2, 2, 2, 2, 6823]⟩,
  ⟨262321, 13, [2, 2, 2, 2, 3, 5, 1093]⟩,
  ⟨380657, 3, [2, 2, 2, 2, 37, 643]⟩,
  ⟨762737, 3, [2, 2, 2, 2, 13, 19, 193]⟩,
  ⟨830833, 15, [2, 2, 2, 2, 3, 19, 911]⟩,
  ⟨840241, 14, [2, 2, 2, 2, 3, 3, 3, 5, 389]⟩,
  ⟨1749233, 3, [2, 2, 2, 2, 17, 59, 109]⟩,
  ⟨1886513, 3, [2, 2, 2, 2, 157, 751]⟩,
  ⟨13718321, 3, [2, 2, 2, 2, 5, 7, 11, 17, 131]⟩,
  ⟨34770289, 13, [2, 2, 2, 2, 3, 7, 103483]⟩,
  ⟨52274161, 17, [2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 2689]⟩,
  ⟨461955121, 14, [2, 2, 2, 2, 3, 5, 11, 233, 751]⟩,
  ⟨2662289521, 21, [2, 2, 2, 2, 3, 5, 11, 197, 5119]⟩,
  ⟨4802611441, 29, [2, 2, 2, 2, 3, 5, 11, 263, 6917]⟩,
  ⟨16656709681, 14, [2, 2, 2, 2, 3, 3, 5, 13, 359, 4957]⟩,
  ⟨25085030513, 3, [2, 2, 2, 2, 1229, 1275683]⟩,
  ⟨171686630257, 5, [2, 2, 2, 2, 3, 373, 9589289]⟩,
  ⟨5088070890737, 3, [2, 2, 2, 2, 31, 103, 99594247]⟩,
  ⟨230512752775793, 3, [2, 2, 2, 2, 31, 106747, 4353691]⟩,
  ⟨8956885626634417, 5, [2, 2, 2, 2, 3, 1949, 206203, 464311]⟩,
  ⟨196837753163384369, 3, [2, 2, 2, 2, 7, 37, 47499457809697]⟩,
  ⟨141451988078598368963321713, 10, [2, 2, 2, 2, 3, 7, 13, 19, 61, 151, 877, 1093, 22651, 8522341]⟩,
  ⟨400706797255068758036954693985521, 3, [2, 2, 2, 2, 5, 11, 13, 17, 41, 97, 109, 457, 1721441, 6041730265889]⟩,
  ⟨59416196556663663338167408436938801, 7, [2, 2, 2, 2, 3, 5, 5, 17, 149, 653, 7001, 23873, 35201, 5088070890737]⟩]

private def lucasPage50 : List LucasRow := [
  ]

private def lucasPage51 : List LucasRow := [
  ⟨179, 2, [2, 89]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨499, 7, [2, 3, 83]⟩,
  ⟨563, 2, [2, 281]⟩,
  ⟨691, 3, [2, 3, 5, 23]⟩,
  ⟨883, 2, [2, 3, 3, 7, 7]⟩,
  ⟨947, 2, [2, 11, 43]⟩,
  ⟨1459, 3, [2, 3, 3, 3, 3, 3, 3]⟩,
  ⟨1523, 2, [2, 761]⟩,
  ⟨2099, 2, [2, 1049]⟩,
  ⟨2803, 2, [2, 3, 467]⟩,
  ⟨3571, 2, [2, 3, 5, 7, 17]⟩,
  ⟨4019, 2, [2, 7, 7, 41]⟩,
  ⟨4211, 6, [2, 5, 421]⟩,
  ⟨5107, 2, [2, 3, 23, 37]⟩,
  ⟨5171, 2, [2, 5, 11, 47]⟩,
  ⟨6323, 2, [2, 29, 109]⟩,
  ⟨7603, 2, [2, 3, 7, 181]⟩,
  ⟨9203, 2, [2, 43, 107]⟩,
  ⟨55219, 2, [2, 3, 9203]⟩,
  ⟨65843, 2, [2, 7, 4703]⟩,
  ⟨68147, 2, [2, 13, 2621]⟩,
  ⟨102451, 3, [2, 3, 5, 5, 683]⟩,
  ⟨260339, 2, [2, 13, 17, 19, 31]⟩,
  ⟨319411, 2, [2, 3, 3, 3, 5, 7, 13, 13]⟩,
  ⟨1722739, 2, [2, 3, 41, 47, 149]⟩,
  ⟨1876403, 2, [2, 11, 19, 67, 67]⟩,
  ⟨4534771, 13, [2, 3, 5, 71, 2129]⟩,
  ⟨5229043, 26, [2, 3, 7, 13, 61, 157]⟩,
  ⟨9146099, 2, [2, 13, 351773]⟩,
  ⟨10332211, 2, [2, 3, 5, 7, 49201]⟩,
  ⟨20740403, 2, [2, 1879, 5519]⟩,
  ⟨50695283, 2, [2, 11, 67, 163, 211]⟩,
  ⟨160174771, 3, [2, 3, 5, 7, 762737]⟩,
  ⟨1220002291, 3, [2, 3, 3, 3, 5, 13, 347579]⟩,
  ⟨1723610611, 2, [2, 3, 3, 3, 5, 1193, 5351]⟩,
  ⟨1755062003, 2, [2, 877531001]⟩,
  ⟨15954977651, 6, [2, 5, 5, 59, 5408467]⟩,
  ⟨27532181491, 3, [2, 3, 5, 11, 11, 83, 91381]⟩,
  ⟨731048936627, 2, [2, 1861, 196412933]⟩,
  ⟨9619414659135667, 7, [2, 3, 3, 7, 11, 373, 461, 571, 70687]⟩,
  ⟨30223862073379814571187, 2, [2, 3, 7, 13, 1123, 1321, 2791, 5581, 2395537]⟩]

private def lucasPage52 : List LucasRow := [
  ]

private def lucasPage53 : List LucasRow := [
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨373, 2, [2, 2, 3, 31]⟩,
  ⟨757, 2, [2, 2, 3, 3, 3, 7]⟩,
  ⟨821, 2, [2, 2, 5, 41]⟩,
  ⟨1013, 3, [2, 2, 11, 23]⟩,
  ⟨2741, 2, [2, 2, 5, 137]⟩,
  ⟨3637, 2, [2, 2, 3, 3, 101]⟩,
  ⟨5749, 2, [2, 2, 3, 479]⟩,
  ⟨10037, 2, [2, 2, 13, 193]⟩,
  ⟨15797, 2, [2, 2, 11, 359]⟩,
  ⟨19381, 7, [2, 2, 3, 5, 17, 19]⟩,
  ⟨20021, 3, [2, 2, 5, 7, 11, 13]⟩,
  ⟨22133, 2, [2, 2, 11, 503]⟩,
  ⟨38069, 2, [2, 2, 31, 307]⟩,
  ⟨56821, 6, [2, 2, 3, 5, 947]⟩,
  ⟨91381, 17, [2, 2, 3, 5, 1523]⟩,
  ⟨170293, 2, [2, 2, 3, 23, 617]⟩,
  ⟨300277, 2, [2, 2, 3, 3, 19, 439]⟩,
  ⟨519349, 2, [2, 2, 3, 113, 383]⟩,
  ⟨768437, 2, [2, 2, 19, 10111]⟩,
  ⟨1628917, 2, [2, 2, 3, 135743]⟩,
  ⟨2573621, 2, [2, 2, 5, 7, 31, 593]⟩,
  ⟨5132597, 2, [2, 2, 7, 183307]⟩,
  ⟨62060021, 2, [2, 2, 5, 11, 282091]⟩,
  ⟨92882357, 2, [2, 2, 7, 17, 195131]⟩,
  ⟨123210869, 2, [2, 2, 11, 2800247]⟩,
  ⟨133338869, 2, [2, 2, 13, 29, 29, 3049]⟩,
  ⟨192750517, 2, [2, 2, 3, 3, 3, 3, 3, 3, 7, 7, 19, 71]⟩,
  ⟨547620341, 10, [2, 2, 5, 23, 29, 41051]⟩,
  ⟨1205476469, 2, [2, 2, 7, 43052731]⟩,
  ⟨2919196853, 3, [2, 2, 11, 13, 643, 7937]⟩,
  ⟨41284013010997, 15, [2, 2, 3, 7, 17, 211, 5171, 26497]⟩,
  ⟨166379320891863221, 2, [2, 2, 5, 1327, 2753, 47507, 47933]⟩,
  ⟨127343074941179660425013, 2, [2, 2, 5524811, 5762327206359623]⟩,
  ⟨3614552054510785497940517237, 2, [2, 2, 11, 82148910329790579498648119]⟩]

private def lucasPage54 : List LucasRow := [
  ]

private def lucasPage55 : List LucasRow := [
  ⟨311, 17, [2, 5, 31]⟩,
  ⟨439, 15, [2, 3, 73]⟩,
  ⟨503, 5, [2, 251]⟩,
  ⟨631, 3, [2, 3, 3, 5, 7]⟩,
  ⟨823, 3, [2, 3, 137]⟩,
  ⟨887, 5, [2, 443]⟩,
  ⟨1399, 13, [2, 3, 233]⟩,
  ⟨1783, 10, [2, 3, 3, 3, 3, 11]⟩,
  ⟨2551, 6, [2, 3, 5, 5, 17]⟩,
  ⟨3511, 7, [2, 3, 3, 3, 5, 13]⟩,
  ⟨3767, 5, [2, 7, 269]⟩,
  ⟨6263, 5, [2, 31, 101]⟩,
  ⟨7351, 6, [2, 3, 5, 5, 7, 7]⟩,
  ⟨7607, 5, [2, 3803]⟩,
  ⟨11831, 7, [2, 5, 7, 13, 13]⟩,
  ⟨12791, 7, [2, 5, 1279]⟩,
  ⟨13367, 5, [2, 41, 163]⟩,
  ⟨14071, 7, [2, 3, 5, 7, 67]⟩,
  ⟨15607, 3, [2, 3, 3, 3, 17, 17]⟩,
  ⟨17911, 3, [2, 3, 3, 5, 199]⟩,
  ⟨19319, 11, [2, 13, 743]⟩,
  ⟨41399, 7, [2, 7, 2957]⟩,
  ⟨42359, 7, [2, 21179]⟩,
  ⟨60919, 3, [2, 3, 11, 13, 71]⟩,
  ⟨62327, 5, [2, 11, 2833]⟩,
  ⟨464311, 3, [2, 3, 3, 5, 7, 11, 67]⟩,
  ⟨1205047, 3, [2, 3, 3, 66947]⟩,
  ⟨1940599, 3, [2, 3, 3, 3, 3, 3, 3, 11, 11, 11]⟩,
  ⟨2800247, 5, [2, 43, 32561]⟩,
  ⟨2837431, 3, [2, 3, 3, 3, 3, 5, 31, 113]⟩,
  ⟨35864887, 3, [2, 3, 383, 15607]⟩,
  ⟨619256119, 3, [2, 3, 13, 263, 30187]⟩,
  ⟨778986167, 5, [2, 7, 31, 607, 2957]⟩,
  ⟨2723834423, 5, [2, 1361917211]⟩,
  ⟨4499415031, 3, [2, 3, 5, 11, 41, 41, 8111]⟩,
  ⟨4748492087, 5, [2, 13, 182634311]⟩,
  ⟨8741207159, 11, [2, 61, 911, 78649]⟩,
  ⟨16985862263, 5, [2, 8492931131]⟩,
  ⟨23582627392631, 13, [2, 5, 73, 293, 1193, 92419]⟩,
  ⟨93115265278967, 5, [2, 7, 499, 1187, 11229013]⟩,
  ⟨27935336611728311, 17, [2, 5, 19, 71, 16811, 123182329]⟩,
  ⟨128020985937141860471, 17, [2, 5, 1861, 13309, 516879573103]⟩,
  ⟨210988204328838971959, 3, [2, 3, 7, 11, 1913, 11510231, 20740403]⟩,
  ⟨82148910329790579498648119, 7, [2, 1709, 2087, 536791289, 21453682057]⟩,
  ⟨32142180034067960734115528951, 11, [2, 5, 5, 11, 31, 71, 709, 26561, 61291, 103231, 222841]⟩]

private def lucasPage56 : List LucasRow := [
  ]

private def lucasPage57 : List LucasRow := [
  ⟨313, 10, [2, 2, 2, 3, 13]⟩,
  ⟨569, 3, [2, 2, 2, 71]⟩,
  ⟨761, 6, [2, 2, 2, 5, 19]⟩,
  ⟨1913, 3, [2, 2, 2, 239]⟩,
  ⟨3833, 3, [2, 2, 2, 479]⟩,
  ⟨5113, 19, [2, 2, 2, 3, 3, 71]⟩,
  ⟨5881, 31, [2, 2, 2, 3, 5, 7, 7]⟩,
  ⟨7673, 3, [2, 2, 2, 7, 137]⟩,
  ⟨9209, 3, [2, 2, 2, 1151]⟩,
  ⟨11257, 10, [2, 2, 2, 3, 7, 67]⟩,
  ⟨13177, 5, [2, 2, 2, 3, 3, 3, 61]⟩,
  ⟨17657, 3, [2, 2, 2, 2207]⟩,
  ⟨18041, 3, [2, 2, 2, 5, 11, 41]⟩,
  ⟨21881, 3, [2, 2, 2, 5, 547]⟩,
  ⟨24953, 3, [2, 2, 2, 3119]⟩,
  ⟨42937, 5, [2, 2, 2, 3, 1789]⟩,
  ⟨70841, 3, [2, 2, 2, 5, 7, 11, 23]⟩,
  ⟨78649, 11, [2, 2, 2, 3, 29, 113]⟩,
  ⟨110969, 6, [2, 2, 2, 11, 13, 97]⟩,
  ⟨222841, 13, [2, 2, 2, 3, 3, 5, 619]⟩,
  ⟨461561, 3, [2, 2, 2, 5, 11, 1049]⟩,
  ⟨607993, 20, [2, 2, 2, 3, 7, 7, 11, 47]⟩,
  ⟨704761, 19, [2, 2, 2, 3, 5, 7, 839]⟩,
  ⟨2180921, 3, [2, 2, 2, 5, 7, 7789]⟩,
  ⟨3416953, 13, [2, 2, 2, 3, 7, 11, 43, 43]⟩,
  ⟨4113721, 7, [2, 2, 2, 3, 3, 3, 5, 13, 293]⟩,
  ⟨4849081, 11, [2, 2, 2, 3, 5, 17, 2377]⟩,
  ⟨7545913, 5, [2, 2, 2, 3, 11, 101, 283]⟩,
  ⟨14686393, 10, [2, 2, 2, 3, 7, 19, 43, 107]⟩,
  ⟨64012601, 3, [2, 2, 2, 5, 5, 320063]⟩,
  ⟨123182329, 11, [2, 2, 2, 3, 5132597]⟩,
  ⟨536791289, 3, [2, 2, 2, 11, 31, 196771]⟩,
  ⟨877531001, 3, [2, 2, 2, 5, 5, 5, 877531]⟩,
  ⟨2666986681, 11, [2, 2, 2, 3, 5, 19, 227, 5153]⟩,
  ⟨2886653113, 13, [2, 2, 2, 3, 7, 7, 2454637]⟩,
  ⟨15595887414521, 3, [2, 2, 2, 5, 7, 71, 1987, 394817]⟩,
  ⟨18944890940537, 3, [2, 2, 2, 11, 11, 109, 149, 1205047]⟩,
  ⟨40911050578149780601, 7, [2, 2, 2, 3, 5, 5, 11, 13, 37, 43, 139, 631, 3416953]⟩]

private def lucasPage58 : List LucasRow := [
  ]

private def lucasPage59 : List LucasRow := [
  ⟨59, 2, [2, 29]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨379, 2, [2, 3, 3, 3, 7]⟩,
  ⟨443, 2, [2, 13, 17]⟩,
  ⟨571, 3, [2, 3, 5, 19]⟩,
  ⟨827, 2, [2, 7, 59]⟩,
  ⟨1531, 2, [2, 3, 3, 5, 17]⟩,
  ⟨1723, 3, [2, 3, 7, 41]⟩,
  ⟨1787, 2, [2, 19, 47]⟩,
  ⟨3323, 2, [2, 11, 151]⟩,
  ⟨4091, 2, [2, 5, 409]⟩,
  ⟨4603, 2, [2, 3, 13, 59]⟩,
  ⟨7867, 3, [2, 3, 3, 19, 23]⟩,
  ⟨9403, 3, [2, 3, 1567]⟩,
  ⟨21179, 2, [2, 10589]⟩,
  ⟨22651, 3, [2, 3, 5, 5, 151]⟩,
  ⟨27259, 2, [2, 3, 7, 11, 59]⟩,
  ⟨28411, 2, [2, 3, 5, 947]⟩,
  ⟨38971, 2, [2, 3, 3, 5, 433]⟩,
  ⟨100411, 2, [2, 3, 5, 3347]⟩,
  ⟨103483, 2, [2, 3, 3, 5749]⟩,
  ⟨106747, 2, [2, 3, 17791]⟩,
  ⟨149627, 2, [2, 79, 947]⟩,
  ⟨179899, 2, [2, 3, 29983]⟩,
  ⟨195131, 6, [2, 5, 13, 19, 79]⟩,
  ⟨206203, 3, [2, 3, 34367]⟩,
  ⟨301627, 3, [2, 3, 3, 13, 1289]⟩,
  ⟨347579, 2, [2, 7, 11, 37, 61]⟩,
  ⟨517243, 2, [2, 3, 11, 17, 461]⟩,
  ⟨1171579, 2, [2, 3, 19, 43, 239]⟩,
  ⟨1424443, 3, [2, 3, 199, 1193]⟩,
  ⟨5885051, 2, [2, 5, 5, 117701]⟩,
  ⟨43052731, 2, [2, 3, 5, 7, 439, 467]⟩,
  ⟨53306107, 3, [2, 3, 7, 1269193]⟩,
  ⟨568614203, 2, [2, 13, 21869777]⟩,
  ⟨585604027, 2, [2, 3, 3, 3, 7, 61, 109, 233]⟩,
  ⟨934773179, 2, [2, 593, 788173]⟩,
  ⟨1478526139, 2, [2, 3, 3, 419, 196039]⟩,
  ⟨7960598843, 2, [2, 7, 568614203]⟩,
  ⟨8492931131, 2, [2, 5, 1277, 665069]⟩,
  ⟨332144352187, 3, [2, 3, 19, 2913546949]⟩,
  ⟨2141993519227, 2, [2, 3, 3, 11, 17, 71, 101, 88741]⟩,
  ⟨2585122674619, 3, [2, 3, 11, 39168525373]⟩,
  ⟨3937230404603, 5, [2, 11, 17, 17, 619256119]⟩,
  ⟨168174800019067, 2, [2, 3, 53, 1787, 9833, 30097]⟩,
  ⟨4228269369065659, 3, [2, 3, 3, 3, 3, 3, 7, 13873, 89589673]⟩]

private def lucasPage60 : List LucasRow := [
  ]

private def lucasPage61 : List LucasRow := [
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨317, 2, [2, 2, 79]⟩,
  ⟨509, 2, [2, 2, 127]⟩,
  ⟨701, 2, [2, 2, 5, 5, 7]⟩,
  ⟨829, 2, [2, 2, 3, 3, 23]⟩,
  ⟨1277, 2, [2, 2, 11, 29]⟩,
  ⟨1597, 11, [2, 2, 3, 7, 19]⟩,
  ⟨1789, 6, [2, 2, 3, 149]⟩,
  ⟨2557, 2, [2, 2, 3, 3, 71]⟩,
  ⟨2621, 2, [2, 2, 5, 131]⟩,
  ⟨4349, 2, [2, 2, 1087]⟩,
  ⟨7229, 2, [2, 2, 13, 139]⟩,
  ⟨7741, 7, [2, 2, 3, 3, 5, 43]⟩,
  ⟨9277, 5, [2, 2, 3, 773]⟩,
  ⟨13309, 6, [2, 2, 3, 1109]⟩,
  ⟨23549, 2, [2, 2, 7, 29, 29]⟩,
  ⟨23869, 2, [2, 2, 3, 3, 3, 13, 17]⟩,
  ⟨24061, 10, [2, 2, 3, 5, 401]⟩,
  ⟨28349, 2, [2, 2, 19, 373]⟩,
  ⟨36541, 10, [2, 2, 3, 3, 5, 7, 29]⟩,
  ⟨47933, 2, [2, 2, 23, 521]⟩,
  ⟨59581, 6, [2, 2, 3, 3, 5, 331]⟩,
  ⟨111869, 2, [2, 2, 27967]⟩,
  ⟨119869, 2, [2, 2, 3, 7, 1427]⟩,
  ⟨144061, 2, [2, 2, 3, 5, 7, 7, 7, 7]⟩,
  ⟨223037, 2, [2, 2, 11, 37, 137]⟩,
  ⟨232189, 2, [2, 2, 3, 11, 1759]⟩,
  ⟨516349, 6, [2, 2, 3, 3, 3, 7, 683]⟩,
  ⟨590077, 6, [2, 2, 3, 3, 37, 443]⟩,
  ⟨617341, 6, [2, 2, 3, 5, 10289]⟩,
  ⟨732541, 10, [2, 2, 3, 5, 29, 421]⟩,
  ⟨931837, 2, [2, 2, 3, 19, 61, 67]⟩,
  ⟨1072829, 2, [2, 2, 268207]⟩,
  ⟨1977917, 2, [2, 2, 17, 17, 29, 59]⟩,
  ⟨3264829, 2, [2, 2, 3, 7, 38867]⟩,
  ⟨3706621, 2, [2, 2, 3, 5, 163, 379]⟩,
  ⟨3989437, 2, [2, 2, 3, 11, 30223]⟩,
  ⟨8576317, 5, [2, 2, 3, 3, 7, 34033]⟩,
  ⟨37140797, 5, [2, 2, 7, 11, 120587]⟩,
  ⟨39626941, 2, [2, 2, 3, 5, 660449]⟩,
  ⟨74415037, 2, [2, 2, 3, 89, 69677]⟩,
  ⟨935668157, 2, [2, 2, 73, 541, 5923]⟩,
  ⟨4097920381, 2, [2, 2, 3, 5, 17, 19, 19, 31, 359]⟩,
  ⟨15100497917, 2, [2, 2, 7, 31, 17396887]⟩,
  ⟨31130721917, 3, [2, 2, 7, 31, 35864887]⟩,
  ⟨39168525373, 11, [2, 2, 3, 23, 141914947]⟩,
  ⟨232611722621, 2, [2, 2, 5, 389, 3767, 7937]⟩,
  ⟨36690070892477, 2, [2, 2, 9172517723119]⟩,
  ⟨9536078993286905341, 2, [2, 2, 3, 5, 401, 491, 20011, 40338889]⟩,
  ⟨545058655241743911997, 2, [2, 2, 3, 3, 7, 13, 166379320891863221]⟩,
  ⟨112954068984392784784168156157, 2, [2, 2, 13, 2803, 3571, 182509, 1189053246917359]⟩]

private def lucasPage62 : List LucasRow := [
  ]

private def lucasPage63 : List LucasRow := [
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨383, 5, [2, 191]⟩,
  ⟨1087, 3, [2, 3, 181]⟩,
  ⟨1151, 17, [2, 5, 5, 23]⟩,
  ⟨1279, 3, [2, 3, 3, 71]⟩,
  ⟨1471, 6, [2, 3, 5, 7, 7]⟩,
  ⟨3583, 3, [2, 3, 3, 199]⟩,
  ⟨3967, 6, [2, 3, 661]⟩,
  ⟨4799, 7, [2, 2399]⟩,
  ⟨5119, 3, [2, 3, 853]⟩,
  ⟨5503, 3, [2, 3, 7, 131]⟩,
  ⟨7103, 5, [2, 53, 67]⟩,
  ⟨10111, 12, [2, 3, 5, 337]⟩,
  ⟨10303, 3, [2, 3, 17, 101]⟩,
  ⟨15359, 11, [2, 7, 1097]⟩,
  ⟨17791, 3, [2, 3, 5, 593]⟩,
  ⟨27967, 3, [2, 3, 59, 79]⟩,
  ⟨34367, 5, [2, 17183]⟩,
  ⟨39103, 5, [2, 3, 7, 7, 7, 19]⟩,
  ⟨46399, 3, [2, 3, 11, 19, 37]⟩,
  ⟨86143, 3, [2, 3, 7, 7, 293]⟩,
  ⟨103231, 3, [2, 3, 3, 5, 31, 37]⟩,
  ⟨135743, 5, [2, 67, 1013]⟩,
  ⟨320063, 5, [2, 160031]⟩,
  ⟨337279, 3, [2, 3, 67, 839]⟩,
  ⟨459007, 3, [2, 3, 113, 677]⟩,
  ⟨715903, 5, [2, 3, 11, 10847]⟩,
  ⟨1347967, 6, [2, 3, 3, 74887]⟩,
  ⟨2039423, 5, [2, 7, 11, 17, 19, 41]⟩,
  ⟨5064511, 11, [2, 3, 5, 11, 103, 149]⟩,
  ⟨46753151, 7, [2, 5, 5, 935063]⟩,
  ⟨208280959, 3, [2, 3, 29, 1197017]⟩,
  ⟨875335231, 7, [2, 3, 3, 5, 7, 11, 126311]⟩,
  ⟨3117376319, 7, [2, 7, 37, 223, 26987]⟩,
  ⟨502628805631, 3, [2, 3, 3, 3, 5, 7, 89, 373, 8011]⟩,
  ⟨18145704541823, 5, [2, 11, 13, 29, 12791, 171043]⟩,
  ⟨24837228904511, 11, [2, 5, 11, 131, 1723610611]⟩,
  ⟨24918639887359, 3, [2, 3, 3, 7, 197766983233]⟩,
  ⟨66058513717631, 7, [2, 5, 7, 2887, 326876707]⟩,
  ⟨967794128702071679, 7, [2, 7, 9209, 7506586171153]⟩,
  ⟨369211100186859029135807, 5, [2, 7, 11, 29, 239, 307, 2221, 507307398127]⟩]

def book : LucasBook.Book := #[lucasPage0, lucasPage1, lucasPage2, lucasPage3, lucasPage4, lucasPage5, lucasPage6, lucasPage7, lucasPage8, lucasPage9, lucasPage10, lucasPage11, lucasPage12, lucasPage13, lucasPage14, lucasPage15, lucasPage16, lucasPage17, lucasPage18, lucasPage19, lucasPage20, lucasPage21, lucasPage22, lucasPage23, lucasPage24, lucasPage25, lucasPage26, lucasPage27, lucasPage28, lucasPage29, lucasPage30, lucasPage31, lucasPage32, lucasPage33, lucasPage34, lucasPage35, lucasPage36, lucasPage37, lucasPage38, lucasPage39, lucasPage40, lucasPage41, lucasPage42, lucasPage43, lucasPage44, lucasPage45, lucasPage46, lucasPage47, lucasPage48, lucasPage49, lucasPage50, lucasPage51, lucasPage52, lucasPage53, lucasPage54, lucasPage55, lucasPage56, lucasPage57, lucasPage58, lucasPage59, lucasPage60, lucasPage61, lucasPage62, lucasPage63]

private def validPage (bs : List LucasRow) := bs.all (LucasBook.valid book)
private theorem checkedPage0 : validPage lucasPage0 = true := by decide +kernel
private theorem checkedPage1 : validPage lucasPage1 = true := by decide +kernel
private theorem checkedPage2 : validPage lucasPage2 = true := by decide +kernel
private theorem checkedPage3 : validPage lucasPage3 = true := by decide +kernel
private theorem checkedPage4 : validPage lucasPage4 = true := by decide +kernel
private theorem checkedPage5 : validPage lucasPage5 = true := by decide +kernel
private theorem checkedPage6 : validPage lucasPage6 = true := by decide +kernel
private theorem checkedPage7 : validPage lucasPage7 = true := by decide +kernel
private theorem checkedPage8 : validPage lucasPage8 = true := by decide +kernel
private theorem checkedPage9 : validPage lucasPage9 = true := by decide +kernel
private theorem checkedPage10 : validPage lucasPage10 = true := by decide +kernel
private theorem checkedPage11 : validPage lucasPage11 = true := by decide +kernel
private theorem checkedPage12 : validPage lucasPage12 = true := by decide +kernel
private theorem checkedPage13 : validPage lucasPage13 = true := by decide +kernel
private theorem checkedPage14 : validPage lucasPage14 = true := by decide +kernel
private theorem checkedPage15 : validPage lucasPage15 = true := by decide +kernel
private theorem checkedPage16 : validPage lucasPage16 = true := by decide +kernel
private theorem checkedPage17 : validPage lucasPage17 = true := by decide +kernel
private theorem checkedPage18 : validPage lucasPage18 = true := by decide +kernel
private theorem checkedPage19 : validPage lucasPage19 = true := by decide +kernel
private theorem checkedPage20 : validPage lucasPage20 = true := by decide +kernel
private theorem checkedPage21 : validPage lucasPage21 = true := by decide +kernel
private theorem checkedPage22 : validPage lucasPage22 = true := by decide +kernel
private theorem checkedPage23 : validPage lucasPage23 = true := by decide +kernel
private theorem checkedPage24 : validPage lucasPage24 = true := by decide +kernel
private theorem checkedPage25 : validPage lucasPage25 = true := by decide +kernel
private theorem checkedPage26 : validPage lucasPage26 = true := by decide +kernel
private theorem checkedPage27 : validPage lucasPage27 = true := by decide +kernel
private theorem checkedPage28 : validPage lucasPage28 = true := by decide +kernel
private theorem checkedPage29 : validPage lucasPage29 = true := by decide +kernel
private theorem checkedPage30 : validPage lucasPage30 = true := by decide +kernel
private theorem checkedPage31 : validPage lucasPage31 = true := by decide +kernel
private theorem checkedPage32 : validPage lucasPage32 = true := by decide +kernel
private theorem checkedPage33 : validPage lucasPage33 = true := by decide +kernel
private theorem checkedPage34 : validPage lucasPage34 = true := by decide +kernel
private theorem checkedPage35 : validPage lucasPage35 = true := by decide +kernel
private theorem checkedPage36 : validPage lucasPage36 = true := by decide +kernel
private theorem checkedPage37 : validPage lucasPage37 = true := by decide +kernel
private theorem checkedPage38 : validPage lucasPage38 = true := by decide +kernel
private theorem checkedPage39 : validPage lucasPage39 = true := by decide +kernel
private theorem checkedPage40 : validPage lucasPage40 = true := by decide +kernel
private theorem checkedPage41 : validPage lucasPage41 = true := by decide +kernel
private theorem checkedPage42 : validPage lucasPage42 = true := by decide +kernel
private theorem checkedPage43 : validPage lucasPage43 = true := by decide +kernel
private theorem checkedPage44 : validPage lucasPage44 = true := by decide +kernel
private theorem checkedPage45 : validPage lucasPage45 = true := by decide +kernel
private theorem checkedPage46 : validPage lucasPage46 = true := by decide +kernel
private theorem checkedPage47 : validPage lucasPage47 = true := by decide +kernel
private theorem checkedPage48 : validPage lucasPage48 = true := by decide +kernel
private theorem checkedPage49 : validPage lucasPage49 = true := by decide +kernel
private theorem checkedPage50 : validPage lucasPage50 = true := by decide +kernel
private theorem checkedPage51 : validPage lucasPage51 = true := by decide +kernel
private theorem checkedPage52 : validPage lucasPage52 = true := by decide +kernel
private theorem checkedPage53 : validPage lucasPage53 = true := by decide +kernel
private theorem checkedPage54 : validPage lucasPage54 = true := by decide +kernel
private theorem checkedPage55 : validPage lucasPage55 = true := by decide +kernel
private theorem checkedPage56 : validPage lucasPage56 = true := by decide +kernel
private theorem checkedPage57 : validPage lucasPage57 = true := by decide +kernel
private theorem checkedPage58 : validPage lucasPage58 = true := by decide +kernel
private theorem checkedPage59 : validPage lucasPage59 = true := by decide +kernel
private theorem checkedPage60 : validPage lucasPage60 = true := by decide +kernel
private theorem checkedPage61 : validPage lucasPage61 = true := by decide +kernel
private theorem checkedPage62 : validPage lucasPage62 = true := by decide +kernel
private theorem checkedPage63 : validPage lucasPage63 = true := by decide +kernel

private theorem checkedPages : [lucasPage0, lucasPage1, lucasPage2, lucasPage3, lucasPage4, lucasPage5, lucasPage6, lucasPage7, lucasPage8, lucasPage9, lucasPage10, lucasPage11, lucasPage12, lucasPage13, lucasPage14, lucasPage15, lucasPage16, lucasPage17, lucasPage18, lucasPage19, lucasPage20, lucasPage21, lucasPage22, lucasPage23, lucasPage24, lucasPage25, lucasPage26, lucasPage27, lucasPage28, lucasPage29, lucasPage30, lucasPage31, lucasPage32, lucasPage33, lucasPage34, lucasPage35, lucasPage36, lucasPage37, lucasPage38, lucasPage39, lucasPage40, lucasPage41, lucasPage42, lucasPage43, lucasPage44, lucasPage45, lucasPage46, lucasPage47, lucasPage48, lucasPage49, lucasPage50, lucasPage51, lucasPage52, lucasPage53, lucasPage54, lucasPage55, lucasPage56, lucasPage57, lucasPage58, lucasPage59, lucasPage60, lucasPage61, lucasPage62, lucasPage63].all validPage = true := by
  simp only [List.all_cons, List.all_nil, checkedPage0, checkedPage1, checkedPage2, checkedPage3, checkedPage4, checkedPage5, checkedPage6, checkedPage7, checkedPage8, checkedPage9, checkedPage10, checkedPage11, checkedPage12, checkedPage13, checkedPage14, checkedPage15, checkedPage16, checkedPage17, checkedPage18, checkedPage19, checkedPage20, checkedPage21, checkedPage22, checkedPage23, checkedPage24, checkedPage25, checkedPage26, checkedPage27, checkedPage28, checkedPage29, checkedPage30, checkedPage31, checkedPage32, checkedPage33, checkedPage34, checkedPage35, checkedPage36, checkedPage37, checkedPage38, checkedPage39, checkedPage40, checkedPage41, checkedPage42, checkedPage43, checkedPage44, checkedPage45, checkedPage46, checkedPage47, checkedPage48, checkedPage49, checkedPage50, checkedPage51, checkedPage52, checkedPage53, checkedPage54, checkedPage55, checkedPage56, checkedPage57, checkedPage58, checkedPage59, checkedPage60, checkedPage61, checkedPage62, checkedPage63, Bool.true_and]

def known := LucasBook.seen book

lemma known_prime : ∀ q, known q = true → Nat.Prime q :=
  LucasBook.sound (book := book) checkedPages

def excluded (t : Table) (B : ℕ) := Nat.factorialBinarySplitting B * (keys t).prod

lemma small_divides (t : Table) (B p : ℕ) (hp : 0 < p) (hle : p ≤ B) : p ∣ excluded t B := by
  unfold excluded
  rw [← Nat.factorial_eq_factorialBinarySplitting]
  exact dvd_mul_of_dvd_left (Nat.dvd_factorial hp hle) _

lemma key_divides (t : Table) (B p : ℕ) (hp : p ∈ keys t) : p ∣ excluded t B :=
  dvd_mul_of_dvd_right (List.dvd_prod hp) _

lemma small_tail : (2333:ℕ)^18000 ≤ 2333*(2333-1)^18000 := by
  rw [← binpow 18000 (2333:ℕ), ← binpow 18000 (2333-1:ℕ)]
  decide

lemma large_tail {B : ℕ} (hB : 2 ≤ B)
    (h : RatioBound.upper RatioBound.denominator B (B-1) (32*18000).bits ≤ B^2*RatioBound.denominator) :
    B^(32*18000) ≤ B^2*(B-1)^(32*18000) := by
  simpa only [one_mul] using RatioBound.sound B (B-1) (32*18000) 1 (B^2)
    (by omega) (by simpa only [one_mul] using h)

lemma certify {t : Table} {F A W C B n : ℕ} (hodd : Nat.Coprime 2 F)
    (cover : (List.range 2333).all (smallOK t F) = true)
    (rows : (keys t).all (rowOK t known F 18000 A C) = true) (cop : C.Coprime (excluded t B))
    (hB : 2 ≤ B) (tail : B^(32*18000) ≤ B^2*(B-1)^(32*18000)) (special : B ≤ 2^A)
    (budget : ((keys t).map (weight t)).sum = W)
    (limit : npowBinRec (W+A) (2:ℕ)*(npowBinRec 1500 (10:ℕ))^32 < npowBinRec (32*18000) (2:ℕ))
    (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500) : ¬n.Coprime F := by
  apply cover_bound known_prime hodd (by decide : 2 ≤ 2333) small_tail cover rows cop
    hB tail special (small_divides t B) (key_divides t B) budget _ ho hn hs
  simpa only [binpow] using limit

namespace Cover1155

private def bucket0 : List (ℕ × Row) := []

private def bucket1 : List (ℕ × Row) := [(193, ⟨32, 18, [(4, ⟨[1394714501], 1, 0⟩), (6, ⟨[1208179545301], 1, 0⟩), (10, ⟨[644557], 1, 0⟩), (12, ⟨[], 20496159531710402967268271, 2336⟩), (16, ⟨[], 1313213303729485733777638349539, 2784⟩)], []⟩),
  (257, ⟨32, 13, [(2, ⟨[1087], 1, 0⟩), (6, ⟨[62273, 160174771], 1, 0⟩), (8, ⟨[1087], 1, 0⟩), (10, ⟨[], 54865148032607481054509, 2112⟩), (12, ⟨[], 62808687065057200355608963, 2368⟩)], []⟩),
  (449, ⟨32, 7, [(2, ⟨[2083], 1, 0⟩)], []⟩),
  (577, ⟨0, 5, [], []⟩),
  (641, ⟨0, 5, [], []⟩),
  (769, ⟨0, 4, [], []⟩),
  (1153, ⟨0, 3, [], []⟩),
  (1217, ⟨0, 3, [(2, ⟨[1482307], 1, 0⟩)], []⟩),
  (1409, ⟨0, 2, [], []⟩),
  (1601, ⟨0, 2, [], []⟩),
  (2113, ⟨0, 2, [], []⟩),
  (6529, ⟨32, 4, [], [(491, 1504)]⟩),
  (13441, ⟨0, 1, [], [(26881, 320)]⟩),
  (20161, ⟨0, 1, [], [(613, 160)]⟩),
  (26881, ⟨0, 11, [(1, ⟨[13441], 1, 0⟩), (10, ⟨[], 2940326529998008443733812021851055130676633, 3936⟩)], [(67, 5024)]⟩),
  (27457, ⟨0, 4, [], [(103, 1856)]⟩),
  (37057, ⟨0, 3, [], [(1394714501, 1408)]⟩),
  (40897, ⟨0, 1, [], [(881, 320)]⟩),
  (62273, ⟨0, 2, [], [(257, 992)]⟩),
  (147073, ⟨0, 3, [], [(383, 1632)]⟩),
  (9170881, ⟨0, 7, [(6, ⟨[], 489297707644466946169672351971881801, 3296⟩)], [(139, 4448)]⟩),
  (262209281, ⟨32, 4, [(2, ⟨[4296301150081], 1, 0⟩)], [(127, 3168)]⟩),
  (52753304641, ⟨0, 1, [], [(479, 608)]⟩),
  (4296301150081, ⟨0, 2, [], [(262209281, 1376)]⟩),
  (11681692691969, ⟨0, 1, [], [(53, 1248)]⟩),
  (24674378796673, ⟨0, 2, [], [(197, 1792)]⟩)]

private def bucket2 : List (ℕ × Row) := []

private def bucket3 : List (ℕ × Row) := [(67, ⟨5984, 34, [(4, ⟨[26881, 761], 1, 0⟩), (6, ⟨[522061, 175897], 1, 0⟩), (12, ⟨[126867415853933], 1, 0⟩), (16, ⟨[443], 2443553221327662287419, 1984⟩), (18, ⟨[], 751410597400064602523400427092397, 3040⟩), (22, ⟨[], 15141765868890987213265947337790570432357, 3712⟩), (24, ⟨[26881], 1, 0⟩), (28, ⟨[], 163044360967198550222223840302868050243276539, 4096⟩), (30, ⟨[], 9002315813304505767134633721874848374856778467448319, 4832⟩)], []⟩),
  (131, ⟨1600, 22, [(2, ⟨[17293], 1, 0⟩), (6, ⟨[211093], 1, 0⟩), (8, ⟨[17293], 1, 0⟩), (10, ⟨[123210869, 1453, 15401], 1, 0⟩), (12, ⟨[], 25061845458479893445539, 2080⟩), (16, ⟨[], 7579990718342723909594243943849697, 3136⟩), (18, ⟨[], 227811244689105928218120525955174519, 3264⟩), (20, ⟨[17293], 1, 0⟩)], []⟩),
  (643, ⟨0, 5, [], []⟩),
  (1091, ⟨0, 3, [(2, ⟨[1191373], 1, 0⟩)], []⟩),
  (1283, ⟨0, 2, [], []⟩),
  (1667, ⟨0, 2, [], []⟩),
  (1987, ⟨0, 3, [], [(647, 448)]⟩),
  (2179, ⟨0, 2, [], []⟩),
  (2243, ⟨0, 2, [], []⟩),
  (10243, ⟨0, 3, [], [(563, 896)]⟩),
  (10627, ⟨0, 5, [(4, ⟨[25977783867691], 1, 0⟩)], [(191, 1792)]⟩),
  (11779, ⟨0, 2, [], [(991, 608)]⟩),
  (14083, ⟨32, 6, [], [(30941, 2592)]⟩),
  (26371, ⟨0, 6, [], [(2053, 2752)]⟩),
  (29251, ⟨0, 3, [], [(19, 1024)]⟩),
  (78787, ⟨0, 1, [], [(1223, 32)]⟩),
  (104707, ⟨0, 1, [], [(467, 64)]⟩),
  (1482307, ⟨0, 1, [], [(1217, 32)]⟩),
  (3044803, ⟨0, 4, [], [(19, 2400)]⟩),
  (3482179, ⟨0, 3, [], [(2053, 2048)]⟩),
  (745603139, ⟨0, 4, [(2, ⟨[], 17933033601040531, 1504⟩)], [(137, 2912)]⟩),
  (17615988547, ⟨0, 2, [], [(41, 1216)]⟩),
  (802198966531, ⟨0, 1, [], [(113, 640)]⟩)]

private def bucket4 : List (ℕ × Row) := []

private def bucket5 : List (ℕ × Row) := [(197, ⟨0, 18, [(2, ⟨[2053], 1, 0⟩), (4, ⟨[2311], 1, 0⟩), (8, ⟨[2053], 1, 0⟩), (10, ⟨[24674378796673], 1, 0⟩), (12, ⟨[], 3434036198152417405310170981, 2560⟩), (14, ⟨[2053], 1, 0⟩), (16, ⟨[], 9685006281551157807362016979, 2592⟩)], []⟩),
  (389, ⟨32, 8, [(6, ⟨[148933], 1, 0⟩)], []⟩),
  (709, ⟨0, 15, [(6, ⟨[351837221], 1, 0⟩), (10, ⟨[], 32142180034067960734115528951, 2624⟩), (12, ⟨[], 16157263201705316569785928208618341, 3168⟩)], [(227, 3168)]⟩),
  (773, ⟨32, 4, [(2, ⟨[598303], 1, 0⟩)], []⟩),
  (1093, ⟨0, 3, [], []⟩),
  (1669, ⟨0, 2, [], []⟩),
  (1733, ⟨0, 2, [], []⟩),
  (1861, ⟨0, 2, [], []⟩),
  (2053, ⟨0, 12, [(4, ⟨[26371], 1, 0⟩), (6, ⟨[3482179], 1, 0⟩), (10, ⟨[], 18508517525380638151201411, 2336⟩)], [(197, 3744)]⟩),
  (2309, ⟨0, 2, [], []⟩),
  (148933, ⟨0, 1, [], [(389, 480)]⟩),
  (1353733, ⟨0, 1, [], [(1163, 64)]⟩),
  (1394714501, ⟨32, 4, [(2, ⟨[37057], 1, 0⟩)], [(193, 3360)]⟩),
  (15798461357509, ⟨0, 2, [], [(13, 2144)]⟩)]

private def bucket6 : List (ℕ × Row) := []

private def bucket7 : List (ℕ × Row) := [(71, ⟨8256, 18, [(2, ⟨[5113], 1, 0⟩), (8, ⟨[5113], 1, 0⟩), (10, ⟨[], 143554218709131407, 1568⟩), (12, ⟨[], 16644106779792822721873, 2048⟩), (16, ⟨[], 1769685071205156724258530383, 2528⟩)], []⟩),
  (199, ⟨32, 23, [(4, ⟨[22199431], 1, 0⟩), (6, ⟨[883, 11552213], 1, 0⟩), (12, ⟨[], 3876366244480481751001438801, 2560⟩), (16, ⟨[], 6079069502027441361285577335138558401, 3392⟩), (18, ⟨[], 574551864796631755007804649281198212979, 3584⟩), (22, ⟨[], 328004833486485482879405389842082017919181064151, 4416⟩)], [(139, 1312)]⟩),
  (263, ⟨0, 13, [(4, ⟨[4802611441], 1, 0⟩), (6, ⟨[192750517], 1, 0⟩), (10, ⟨[], 3124914562747294549, 1696⟩), (12, ⟨[], 162380835016318135643005373, 2432⟩)], []⟩),
  (647, ⟨0, 5, [(2, ⟨[1987, 211], 1, 0⟩)], []⟩),
  (839, ⟨0, 4, [(2, ⟨[704761], 1, 0⟩)], []⟩),
  (967, ⟨32, 4, [], [(97, 320), (1109, 96)]⟩),
  (1031, ⟨0, 3, [], []⟩),
  (1223, ⟨0, 3, [(2, ⟨[78787], 1, 0⟩)], []⟩),
  (1543, ⟨0, 2, [], []⟩),
  (1607, ⟨0, 2, [], []⟩),
  (2311, ⟨0, 11, [], [(197, 3264)]⟩),
  (4999, ⟨0, 2, [], [(227, 256)]⟩),
  (67271, ⟨0, 1, [], [(1783, 256)]⟩),
  (75527, ⟨0, 4, [], [(83, 2048)]⟩),
  (263047, ⟨0, 1, [], [(401, 416)]⟩),
  (492103, ⟨0, 1, [], [(701, 576)]⟩),
  (5694151, ⟨0, 3, [], [(3931, 1824)]⟩),
  (12865927, ⟨0, 3, [], [(13, 1888)]⟩),
  (22199431, ⟨0, 6, [], [(199, 4512)]⟩)]

private def bucket8 : List (ℕ × Row) := []

private def bucket9 : List (ℕ × Row) := [(73, ⟨7040, 23, [(4, ⟨[28792661], 1, 0⟩), (6, ⟨[153436090543], 1, 0⟩), (10, ⟨[461561, 3323], 1, 0⟩), (12, ⟨[], 23220132047135956749181, 2080⟩), (16, ⟨[], 4813218291433505544005977993, 2560⟩), (18, ⟨[], 3514000717681733693029076371283563, 3104⟩), (22, ⟨[], 99791439254898834712459730799116101807103, 3808⟩)], []⟩),
  (137, ⟨1856, 19, [(6, ⟨[745603139], 1, 0⟩), (10, ⟨[], 2346320474383711003267, 1984⟩), (12, ⟨[], 44038088983707871820318461, 2368⟩), (16, ⟨[], 8859813646194068340402291825431, 2848⟩), (18, ⟨[], 291173513911804236660449587340421782827, 3552⟩)], []⟩),
  (457, ⟨0, 7, [(4, ⟨[43713558101], 1, 0⟩), (6, ⟨[1590233913227], 1, 0⟩)], []⟩),
  (521, ⟨0, 6, [(2, ⟨[283], 1, 0⟩)], []⟩),
  (1033, ⟨0, 3, [], []⟩),
  (1097, ⟨32, 3, [(2, ⟨[1204507], 1, 0⟩)], []⟩),
  (1289, ⟨32, 2, [], [(79, 32)]⟩),
  (1481, ⟨0, 2, [], []⟩),
  (1609, ⟨0, 2, [], []⟩),
  (1801, ⟨0, 2, [], []⟩),
  (1993, ⟨0, 2, [], []⟩),
  (14281, ⟨0, 3, [], [(727, 1184)]⟩),
  (63113, ⟨0, 2, [], [(241, 992)]⟩),
  (92041, ⟨0, 3, [], [(191, 1440)]⟩),
  (379721, ⟨0, 2, [], [(223, 1184)]⟩),
  (19587401, ⟨0, 2, [], [(727, 1536)]⟩)]

private def bucket10 : List (ℕ × Row) := []

private def bucket11 : List (ℕ × Row) := [(139, ⟨672, 24, [(4, ⟨[9170881], 1, 0⟩), (6, ⟨[87683177, 2857], 1, 0⟩), (10, ⟨[199], 13627953404099290499, 1760⟩), (12, ⟨[6449], 8124954544332435409289, 2016⟩), (16, ⟨[], 19560165178137036206087495923461281, 3168⟩), (18, ⟨[], 901961697868223571689299543525526039, 3328⟩), (22, ⟨[], 6133854690300195978932877329503506178292181307, 4256⟩)], []⟩),
  (331, ⟨32, 10, [(6, ⟨[2180921], 1, 0⟩)], []⟩),
  (523, ⟨0, 6, [(4, ⟨[3491], 1, 0⟩)], []⟩),
  (587, ⟨0, 5, [(2, ⟨[631], 1, 0⟩)], []⟩),
  (907, ⟨0, 3, [], []⟩),
  (971, ⟨0, 3, [(2, ⟨[919], 1, 0⟩)], []⟩),
  (1163, ⟨0, 3, [(2, ⟨[1353733], 1, 0⟩)], []⟩),
  (1291, ⟨0, 3, [], [(1063, 32)]⟩),
  (1483, ⟨0, 2, [], []⟩),
  (1867, ⟨0, 2, [], []⟩),
  (1931, ⟨0, 2, [], []⟩),
  (2251, ⟨0, 2, [], []⟩),
  (3019, ⟨32, 9, [(6, ⟨[21570026591], 1, 0⟩)], [(239, 2976)]⟩),
  (8011, ⟨32, 10, [(6, ⟨[], 709205509254418541, 1632⟩)], [(89, 4032)]⟩),
  (8971, ⟨0, 3, [], [(409, 928)]⟩),
  (735307, ⟨0, 1, [], [(857, 352)]⟩),
  (7908811, ⟨0, 3, [], [(31, 1504)]⟩),
  (14255627, ⟨0, 1, [], [(439, 352)]⟩),
  (95483851, ⟨0, 4, [], [(233, 2560)]⟩),
  (215227848907, ⟨0, 2, [], [(229, 2144)]⟩),
  (1590233913227, ⟨0, 1, [], [(457, 128)]⟩)]

private def bucket12 : List (ℕ × Row) := []

private def bucket13 : List (ℕ × Row) := [(13, ⟨62528, 34, [(4, ⟨[30941], 1, 0⟩), (6, ⟨[5229043], 1, 0⟩), (10, ⟨[18041, 859], 1, 0⟩), (12, ⟨[264031], 1, 0⟩), (16, ⟨[15798461357509], 1, 0⟩), (18, ⟨[12865927], 1, 0⟩), (22, ⟨[], 2519545342349331183143, 1984⟩), (24, ⟨[30941], 1, 0⟩), (28, ⟨[], 846041103974872866961, 1920⟩), (30, ⟨[], 8170509011431363408568150369, 2592⟩)], []⟩),
  (269, ⟨2592, 2, [], []⟩),
  (397, ⟨0, 8, [(4, ⟨[24903325661], 1, 0⟩), (6, ⟨[927137], 1, 0⟩)], []⟩),
  (461, ⟨0, 7, [(2, ⟨[571], 1, 0⟩), (6, ⟨[], 9619414659135667, 1472⟩)], []⟩),
  (653, ⟨0, 5, [], []⟩),
  (1229, ⟨0, 3, [], []⟩),
  (1549, ⟨0, 2, [], []⟩),
  (1613, ⟨0, 2, [], []⟩),
  (1741, ⟨0, 2, [], []⟩),
  (1933, ⟨0, 2, [], []⟩),
  (1997, ⟨0, 2, [], []⟩),
  (17293, ⟨0, 10, [(4, ⟨[232611722621, 384481], 1, 0⟩), (6, ⟨[], 26745280894946221262915443, 2336⟩)], [(131, 4320)]⟩),
  (522061, ⟨0, 9, [], [(67, 4864)]⟩),
  (644557, ⟨0, 4, [], [(193, 1888)]⟩),
  (1191373, ⟨0, 1, [], [(1091, 128)]⟩),
  (5336717, ⟨32, 5, [(2, ⟨[70671349069], 1, 0⟩), (4, ⟨[], 811141785630879065603160541, 2496⟩)], [(23, 3296)]⟩),
  (43355341, ⟨0, 2, [], [(271, 1536)]⟩),
  (70671349069, ⟨0, 2, [], [(5336717, 1856)]⟩)]

private def bucket14 : List (ℕ × Row) := []

private def bucket15 : List (ℕ × Row) := [(79, ⟨6208, 22, [(4, ⟨[39449441], 1, 0⟩), (6, ⟨[2017], 1, 0⟩), (10, ⟨[5479], 1750258119644519, 1408⟩), (12, ⟨[], 4603776500495323586917, 1984⟩), (16, ⟨[], 22632301735946234172923888087, 2624⟩), (18, ⟨[], 14548564098806166089741452511749681, 3168⟩)], []⟩),
  (271, ⟨0, 12, [(6, ⟨[43355341], 1, 0⟩), (10, ⟨[], 1047564066355114845263, 1952⟩)], []⟩),
  (463, ⟨0, 7, [(4, ⟨[52274161], 1, 0⟩)], []⟩),
  (719, ⟨32, 4, [(2, ⟨[1063], 1, 0⟩)], []⟩),
  (911, ⟨0, 16, [(2, ⟨[830833], 1, 0⟩), (8, ⟨[830833], 1, 0⟩), (10, ⟨[], 5882825302415039208094793083, 2560⟩), (12, ⟨[], 506685755999483649233531029001, 2752⟩)], [(19, 4032)]⟩),
  (1039, ⟨0, 3, [], []⟩),
  (1103, ⟨0, 3, [], []⟩),
  (1231, ⟨0, 3, [], []⟩),
  (1423, ⟨0, 2, [], []⟩),
  (1487, ⟨0, 2, [], []⟩),
  (1871, ⟨0, 2, [], []⟩),
  (1999, ⟨0, 2, [], []⟩),
  (2063, ⟨0, 2, [], []⟩),
  (510031, ⟨0, 3, [], [(349, 1312)]⟩),
  (947963087, ⟨32, 2, [], [(227, 1920)]⟩),
  (4338835663, ⟨0, 4, [], [(181, 3168)]⟩)]

private def bucket16 : List (ℕ × Row) := []

private def bucket17 : List (ℕ × Row) := [(17, ⟨48448, 15, [(2, ⟨[307], 1, 0⟩), (4, ⟨[88741], 1, 0⟩), (6, ⟨[25646167], 1, 0⟩), (8, ⟨[307], 1, 0⟩), (10, ⟨[2141993519227], 1, 0⟩), (12, ⟨[2919196853], 1, 0⟩), (14, ⟨[307], 1, 0⟩)], []⟩),
  (337, ⟨0, 10, [(4, ⟨[12936304421], 1, 0⟩)], []⟩),
  (401, ⟨0, 8, [(6, ⟨[263047], 1, 0⟩)], []⟩),
  (593, ⟨32, 5, [(2, ⟨[2161], 1, 0⟩), (4, ⟨[56277101], 1, 0⟩)], []⟩),
  (977, ⟨0, 3, [], []⟩),
  (1297, ⟨0, 2, [], []⟩),
  (1361, ⟨0, 2, [], []⟩),
  (1489, ⟨0, 2, [], []⟩),
  (1553, ⟨0, 2, [], []⟩),
  (1873, ⟨0, 2, [], []⟩),
  (2129, ⟨0, 2, [], []⟩),
  (183569, ⟨32, 2, [], [(191, 1120)]⟩),
  (292561, ⟨0, 7, [(6, ⟨[], 688306226466406670842286517497, 2752⟩)], [(23, 3584)]⟩),
  (37226181521, ⟨0, 1, [], [(439, 928)]⟩),
  (64141071121, ⟨0, 1, [], [(503, 512)]⟩),
  (1855860368209, ⟨0, 2, [], [(37, 1664)]⟩)]

private def bucket18 : List (ℕ × Row) := []

private def bucket19 : List (ℕ × Row) := [(19, ⟨40384, 34, [(4, ⟨[911], 1, 0⟩), (6, ⟨[70841], 1, 0⟩), (10, ⟨[62060021], 1, 0⟩), (12, ⟨[599, 29251], 1, 0⟩), (16, ⟨[3044803], 1, 0⟩), (18, ⟨[], 109912203092239643840221, 2112⟩), (22, ⟨[], 22032686660724825185699, 2048⟩), (24, ⟨[911], 1, 0⟩), (28, ⟨[], 49020077085866095408697255245043, 2944⟩), (30, ⟨[], 243270318891483838103593381595151809701, 3552⟩)], []⟩),
  (83, ⟨6016, 20, [(2, ⟨[367], 1, 0⟩), (4, ⟨[48037081], 1, 0⟩), (6, ⟨[11411291417], 1, 0⟩), (8, ⟨[367], 1, 0⟩), (10, ⟨[75527], 1, 0⟩), (12, ⟨[1396513], 1, 0⟩), (14, ⟨[367], 1, 0⟩), (16, ⟨[], 1221859590609954454331, 1952⟩), (18, ⟨[], 443158482123528695131558369, 2464⟩)], []⟩),
  (211, ⟨64, 17, [(10, ⟨[], 3693170746409441903, 1696⟩), (12, ⟨[], 59728461534428847978185603, 2368⟩), (16, ⟨[], 473657018821793557815477348357239, 3008⟩)], [(647, 256)]⟩),
  (467, ⟨32, 7, [(2, ⟨[11503], 1, 0⟩), (6, ⟨[104707], 1, 0⟩)], []⟩),
  (659, ⟨0, 5, [(2, ⟨[33457], 1, 0⟩), (4, ⟨[993821], 1, 0⟩)], []⟩),
  (787, ⟨0, 4, [], []⟩),
  (1171, ⟨0, 3, [], []⟩),
  (1427, ⟨0, 2, [], []⟩),
  (1619, ⟨0, 2, [], []⟩),
  (1747, ⟨0, 2, [], []⟩),
  (1811, ⟨0, 2, [], []⟩),
  (2003, ⟨32, 3, [(2, ⟨[38971], 1, 0⟩)], [(89, 448)]⟩),
  (2131, ⟨0, 2, [], []⟩),
  (4051, ⟨0, 2, [], [(797, 416)]⟩),
  (4691, ⟨32, 2, [], [(59, 608)]⟩),
  (627091, ⟨0, 7, [(6, ⟨[], 2096940470909067558575566985954393, 3072⟩)], [(107, 3808)]⟩),
  (6038099, ⟨0, 4, [], [(43, 2176)]⟩),
  (130298323, ⟨0, 2, [], [(277, 1440)]⟩),
  (1214826131, ⟨0, 4, [(2, ⟨[5881], 1, 0⟩)], [(107, 3360)]⟩),
  (2157039208787, ⟨0, 2, [], [(283, 2400)]⟩)]

private def bucket20 : List (ℕ × Row) := []

private def bucket21 : List (ℕ × Row) := [(149, ⟨1472, 18, [(4, ⟨[2861, 691], 1, 0⟩), (6, ⟨[11016462577051], 1, 0⟩), (10, ⟨[], 81042426245204504653, 1824⟩), (12, ⟨[], 120547934639675608922684101, 2400⟩), (16, ⟨[], 59416196556663663338167408436938801, 3232⟩)], []⟩),
  (277, ⟨32, 12, [(4, ⟨[5908670381], 1, 0⟩), (6, ⟨[130298323], 1, 0⟩), (10, ⟨[], 39837637452925553691341, 2080⟩)], []⟩),
  (661, ⟨0, 5, [], []⟩),
  (853, ⟨0, 4, [], []⟩),
  (1109, ⟨32, 3, [(2, ⟨[967], 1, 0⟩)], []⟩),
  (1237, ⟨0, 3, [], []⟩),
  (1301, ⟨0, 2, [], []⟩),
  (1429, ⟨0, 2, [], []⟩),
  (1493, ⟨0, 2, [], []⟩),
  (1621, ⟨32, 6, [], [(307, 1536)]⟩),
  (1877, ⟨0, 2, [], []⟩),
  (2069, ⟨0, 2, [], []⟩),
  (3541, ⟨0, 11, [(6, ⟨[], 1971869752912886480347, 1952⟩), (10, ⟨[], 310014446590939523050939797006548711, 3296⟩)], [(59, 3872)]⟩),
  (6037, ⟨0, 3, [], [(509, 1056)]⟩),
  (14869, ⟨0, 1, [], [(479, 32)]⟩),
  (51157, ⟨0, 3, [], [(37140797, 1152)]⟩),
  (128341, ⟨0, 6, [], [(70841, 2752)]⟩),
  (211093, ⟨0, 7, [], [(131, 3424)]⟩),
  (684757, ⟨0, 1, [], [(827, 384)]⟩),
  (11552213, ⟨32, 2, [], [(199, 1504)]⟩),
  (28792661, ⟨0, 5, [], [(73, 3680)]⟩),
  (85581973, ⟨0, 7, [], [(991, 5088)]⟩),
  (2229158741, ⟨0, 1, [], [(607, 192)]⟩),
  (43713558101, ⟨0, 1, [], [(457, 704)]⟩),
  (145159381141, ⟨0, 3, [], [(617, 3328)]⟩),
  (1208179545301, ⟨0, 3, [], [(193, 2848)]⟩)]

private def bucket22 : List (ℕ × Row) := []

private def bucket23 : List (ℕ × Row) := [(23, ⟨32800, 29, [(4, ⟨[292561], 1, 0⟩), (6, ⟨[5336717], 1, 0⟩), (12, ⟨[47691619], 1, 0⟩), (16, ⟨[], 62246266355102810647, 1824⟩), (18, ⟨[], 1593054163875287385497, 1952⟩), (22, ⟨[], 1597216194112486480522357, 2240⟩), (24, ⟨[292561], 1, 0⟩), (28, ⟨[], 346361707161442899450733625059757, 3008⟩)], []⟩),
  (151, ⟨352, 23, [(6, ⟨[7960598843, 1499], 1, 0⟩), (10, ⟨[14864609], 1, 0⟩), (12, ⟨[], 141451988078598368963321713, 2432⟩), (16, ⟨[], 73538851834886948286116255722820417, 3232⟩), (18, ⟨[], 551384202790942883219906855223948809, 3296⟩), (22, ⟨[], 159764764739136995908858213297392839887603, 3808⟩)], []⟩),
  (599, ⟨32, 12, [(6, ⟨[], 46268622795238201, 1536⟩), (10, ⟨[], 2200420115771923410745843, 2240⟩)], [(19, 1920)]⟩),
  (727, ⟨32, 13, [(4, ⟨[19587401, 14281], 1, 0⟩), (6, ⟨[19481464031], 1, 0⟩), (12, ⟨[], 37383924394683041135267816627, 2656⟩)], [(181, 384), (281, 2432)]⟩),
  (919, ⟨0, 4, [], [(971, 224)]⟩),
  (983, ⟨0, 3, [(2, ⟨[9391], 1, 0⟩)], []⟩),
  (1303, ⟨0, 3, [], [(359, 128)]⟩),
  (1367, ⟨0, 2, [], []⟩),
  (1559, ⟨0, 2, [], []⟩),
  (1879, ⟨0, 2, [], []⟩),
  (30103, ⟨32, 9, [(4, ⟨[4651], 1, 0⟩), (6, ⟨[], 242624280173460781009, 1888⟩)], [(173, 3872)]⟩),
  (2922391, ⟨0, 1, [], [(1709, 224)]⟩),
  (25646167, ⟨0, 2, [], [(17, 1184)]⟩),
  (208097431, ⟨0, 1, [], [(547, 352)]⟩),
  (1274564409623, ⟨32, 3, [(2, ⟨[1220002291], 1, 0⟩)], [(307, 2848)]⟩)]

private def bucket24 : List (ℕ × Row) := []

private def bucket25 : List (ℕ × Row) := [(89, ⟨4960, 22, [(2, ⟨[8011], 1, 0⟩), (4, ⟨[691], 1, 0⟩), (6, ⟨[502628805631], 1, 0⟩), (8, ⟨[8011], 1, 0⟩), (12, ⟨[2003], 29785404613009501, 1504⟩), (14, ⟨[8011], 1, 0⟩), (16, ⟨[], 38319879329876787695150038009, 2656⟩), (18, ⟨[], 124144491546329200451312931487339291, 3264⟩), (20, ⟨[8011], 1, 0⟩)], []⟩),
  (281, ⟨32, 12, [(2, ⟨[727], 1, 0⟩), (8, ⟨[727], 1, 0⟩), (10, ⟨[], 3080431016586387089431411, 2272⟩)], []⟩),
  (409, ⟨0, 8, [(4, ⟨[8971], 1, 0⟩), (6, ⟨[15919], 1, 0⟩)], []⟩),
  (601, ⟨0, 5, [], []⟩),
  (857, ⟨0, 4, [(2, ⟨[735307], 1, 0⟩)], []⟩),
  (1049, ⟨0, 3, [(2, ⟨[439], 1, 0⟩)], []⟩),
  (1433, ⟨0, 2, [], []⟩),
  (1753, ⟨0, 2, [], []⟩),
  (2137, ⟨0, 2, [], []⟩),
  (3673, ⟨0, 1, [], [(1151, 64)]⟩),
  (5209, ⟨0, 2, [], [(433, 288)]⟩),
  (28057, ⟨0, 10, [(4, ⟨[26383494491], 1, 0⟩)], [(167, 4512)]⟩),
  (175897, ⟨0, 1, [], [(67, 512)]⟩),
  (552793, ⟨0, 1, [], [(743, 512)]⟩),
  (6718489, ⟨0, 2, [], [(293, 1280)]⟩),
  (48037081, ⟨0, 5, [], [(83, 3296)]⟩),
  (232096537, ⟨0, 2, [], [(311, 1088)]⟩),
  (11411291417, ⟨0, 3, [(2, ⟨[156841], 1, 0⟩)], [(83, 2880)]⟩),
  (100648118041, ⟨0, 1, [], [(563, 320)]⟩)]

private def bucket26 : List (ℕ × Row) := []

private def bucket27 : List (ℕ × Row) := [(283, ⟨32, 16, [(4, ⟨[5064511], 1, 0⟩), (6, ⟨[2157039208787], 1, 0⟩), (10, ⟨[13718321], 1, 0⟩), (12, ⟨[], 128034808568577646348913, 2144⟩)], [(521, 1024)]⟩),
  (347, ⟨32, 9, [(4, ⟨[46753151], 1, 0⟩), (6, ⟨[44236319], 1, 0⟩)], []⟩),
  (859, ⟨0, 4, [], [(13, 160)]⟩),
  (1051, ⟨0, 9, [], [(307, 1824)]⟩),
  (1307, ⟨0, 2, [], []⟩),
  (1499, ⟨32, 2, [], [(151, 128)]⟩),
  (1627, ⟨0, 2, [], []⟩),
  (2011, ⟨0, 2, [], []⟩),
  (2203, ⟨0, 2, [], []⟩),
  (2267, ⟨0, 2, [], []⟩),
  (3931, ⟨0, 11, [(6, ⟨[5694151], 1, 0⟩), (10, ⟨[], 881334826022584328370949542112654661, 3328⟩)], [(617, 3904)]⟩),
  (412891, ⟨0, 4, [], [(293, 1792)]⟩),
  (1204507, ⟨0, 1, [], [(1097, 96)]⟩),
  (5076443, ⟨32, 2, [], [(223, 1440)]⟩),
  (26383494491, ⟨0, 3, [], [(28057, 2656)]⟩),
  (11016462577051, ⟨0, 3, [], [(149, 2784)]⟩)]

private def bucket28 : List (ℕ × Row) := []

private def bucket29 : List (ℕ × Row) := [(29, ⟨28864, 2, [], []⟩),
  (157, ⟨1376, 17, [(6, ⟨[1205476469], 1, 0⟩), (10, ⟨[], 321910472390668481, 1600⟩), (12, ⟨[], 17363110560953191417787977, 2336⟩), (16, ⟨[], 137141688616858069571325203831551601, 3264⟩)], []⟩),
  (349, ⟨0, 9, [(4, ⟨[510031], 1, 0⟩), (6, ⟨[], 1812169199976451, 1408⟩)], []⟩),
  (541, ⟨0, 6, [], [(86143, 192)]⟩),
  (733, ⟨0, 4, [], []⟩),
  (797, ⟨32, 4, [(2, ⟨[4051], 1, 0⟩)], []⟩),
  (1117, ⟨0, 3, [], []⟩),
  (1181, ⟨0, 3, [(2, ⟨[1395943], 1, 0⟩)], []⟩),
  (1373, ⟨0, 2, [], []⟩),
  (1693, ⟨0, 4, [], [(1259, 736)]⟩),
  (1949, ⟨0, 2, [], []⟩),
  (2141, ⟨0, 2, [], []⟩),
  (2269, ⟨0, 2, [], []⟩),
  (30941, ⟨32, 8, [(2, ⟨[14083, 433], 1, 0⟩)], [(13, 3552)]⟩),
  (233437, ⟨32, 5, [(4, ⟨[4113721], 1, 0⟩)], [(367, 2656)]⟩),
  (993821, ⟨0, 1, [], [(659, 64)]⟩),
  (11078936989, ⟨0, 1, [], [(991, 384)]⟩),
  (24903325661, ⟨0, 1, [], [(397, 992)]⟩),
  (96427561501, ⟨0, 1, [], [(557, 320)]⟩),
  (251059142817757, ⟨0, 2, [], [(251, 1792)]⟩)]

private def bucket30 : List (ℕ × Row) := []

private def bucket31 : List (ℕ × Row) := [(31, ⟨22528, 30, [(6, ⟨[917087137], 1, 0⟩), (10, ⟨[150332843], 1, 0⟩), (12, ⟨[7908811, 2426789], 1, 0⟩), (16, ⟨[], 751670559138758105956097, 2208⟩), (18, ⟨[571], 88770666332610762169, 1824⟩), (22, ⟨[], 667110388134976008804624141476513, 3040⟩), (28, ⟨[], 157239352376340524231485994405813969, 3264⟩)], []⟩),
  (223, ⟨0, 15, [(6, ⟨[5076443, 1709, 491], 1, 0⟩), (10, ⟨[379721, 1676483623], 1, 0⟩), (12, ⟨[], 192301713437249830660141039, 2432⟩)], []⟩),
  (479, ⟨32, 6, [(2, ⟨[5347], 1, 0⟩), (4, ⟨[52753304641], 1, 0⟩)], []⟩),
  (607, ⟨0, 5, [(4, ⟨[2229158741], 1, 0⟩)], []⟩),
  (863, ⟨0, 4, [], []⟩),
  (991, ⟨32, 24, [(6, ⟨[85581973, 11078936989], 1, 0⟩), (12, ⟨[11779], 76245442970561142995885817173227, 2944⟩), (16, ⟨[], 447252277644063885250270822477529928428173, 3872⟩), (18, ⟨[], 4453801665849590448512230498737182143291673202554399, 4800⟩), (22, ⟨[], 4463475802162202365730165345008683689093228430965524623320729, 5632⟩)], [(113, 6560)]⟩),
  (1439, ⟨0, 2, [], []⟩),
  (1567, ⟨0, 2, [], []⟩),
  (1759, ⟨0, 2, [], []⟩),
  (1823, ⟨0, 2, [], []⟩),
  (1951, ⟨0, 6, [], [(113, 1664)]⟩),
  (2143, ⟨0, 2, [], []⟩),
  (2207, ⟨0, 2, [], []⟩),
  (5023, ⟨0, 1, [], [(953, 224)]⟩),
  (264031, ⟨0, 5, [], [(13, 2592)]⟩),
  (598303, ⟨0, 1, [], [(773, 448)]⟩),
  (44236319, ⟨0, 1, [], [(347, 768)]⟩),
  (19481464031, ⟨0, 2, [], [(727, 2144)]⟩),
  (21570026591, ⟨0, 1, [], [(3019, 1024)]⟩)]

private def bucket32 : List (ℕ × Row) := []

private def bucket33 : List (ℕ × Row) := [(97, ⟨4864, 18, [(6, ⟨[20241187, 967], 1, 0⟩), (10, ⟨[], 837197335075000483, 1664⟩), (12, ⟨[], 8224356155341457, 1472⟩), (16, ⟨[], 62065212901958868055012327674641, 2944⟩)], []⟩),
  (353, ⟨0, 9, [(2, ⟨[6577], 1, 0⟩), (4, ⟨[4201], 1, 0⟩), (6, ⟨[], 1940350890330343, 1408⟩), (8, ⟨[6577], 1, 0⟩)], []⟩),
  (673, ⟨32, 5, [(4, ⟨[192811], 1, 0⟩)], []⟩),
  (929, ⟨32, 3, [(2, ⟨[5503], 1, 0⟩)], []⟩),
  (1249, ⟨0, 3, [], []⟩),
  (1697, ⟨0, 2, [], []⟩),
  (1889, ⟨0, 2, [], []⟩),
  (2017, ⟨0, 11, [(10, ⟨[], 4419297420801248089593523, 2272⟩)], [(79, 3200)]⟩),
  (2081, ⟨0, 2, [], []⟩),
  (2273, ⟨0, 2, [], []⟩),
  (8353, ⟨0, 3, [], [(87683177, 1120)]⟩),
  (13537, ⟨0, 4, [], [(419, 1440)]⟩),
  (30241, ⟨0, 1, [], [(10303, 448)]⟩),
  (384481, ⟨0, 1, [], [(17293, 160)]⟩),
  (927137, ⟨0, 1, [], [(397, 448)]⟩),
  (1396513, ⟨0, 3, [], [(83, 1664)]⟩),
  (14864609, ⟨0, 4, [], [(151, 2880)]⟩),
  (39449441, ⟨0, 5, [(2, ⟨[140521], 1, 0⟩)], [(79, 3616)]⟩),
  (917087137, ⟨0, 4, [], [(31, 3808)]⟩),
  (3276517921, ⟨0, 3, [], [(239, 2464)]⟩),
  (372649725281, ⟨32, 2, [], [(10303, 2464)]⟩)]

private def bucket34 : List (ℕ × Row) := []

private def bucket35 : List (ℕ × Row) := [(163, ⟨864, 19, [(6, ⟨[18871143464293], 1, 0⟩), (10, ⟨[], 579189657172292026411, 1920⟩), (12, ⟨[], 353935270032444417543418921, 2464⟩), (16, ⟨[], 1045385229073696091726753742628399, 3040⟩), (18, ⟨[], 6638186796150908519200060724906649994573, 3680⟩)], []⟩),
  (227, ⟨32, 15, [(2, ⟨[709], 1, 0⟩), (4, ⟨[2666986681], 1, 0⟩), (6, ⟨[947963087, 4999], 1, 0⟩), (8, ⟨[709], 1, 0⟩), (10, ⟨[517243], 1, 0⟩), (12, ⟨[], 63305062436853931201, 1824⟩), (14, ⟨[709], 1, 0⟩)], []⟩),
  (419, ⟨32, 8, [(2, ⟨[13537], 1, 0⟩), (4, ⟨[996625831], 1, 0⟩), (6, ⟨[7603], 1, 0⟩)], []⟩),
  (547, ⟨32, 6, [(4, ⟨[208097431], 1, 0⟩)], []⟩),
  (739, ⟨0, 4, [], []⟩),
  (1123, ⟨0, 3, [], []⟩),
  (1187, ⟨0, 3, [], []⟩),
  (1571, ⟨0, 2, [], []⟩),
  (1699, ⟨0, 2, [], []⟩),
  (2083, ⟨0, 5, [], [(449, 1280)]⟩),
  (2531, ⟨0, 8, [(6, ⟨[], 262981074155234889637, 1888⟩)], [(107, 2496)]⟩),
  (3491, ⟨0, 2, [], [(523, 448)]⟩),
  (5347, ⟨0, 4, [], [(479, 1152)]⟩),
  (32099, ⟨0, 4, [], [(167, 1888)]⟩),
  (1084451, ⟨0, 1, [], [(6577, 320)]⟩),
  (20241187, ⟨0, 3, [], [(97, 2208)]⟩),
  (47691619, ⟨0, 3, [], [(23, 2432)]⟩),
  (52379047267, ⟨0, 3, [], [(61, 3136)]⟩),
  (465900166691, ⟨0, 3, [(2, ⟨[], 434995922491317607327, 1888⟩)], [(179, 2912)]⟩)]

private def bucket36 : List (ℕ × Row) := []

private def bucket37 : List (ℕ × Row) := [(37, ⟨19040, 23, [(6, ⟨[37140797], 1, 0⟩), (10, ⟨[1855860368209, 2663], 1, 0⟩), (12, ⟨[], 6765811783780036261, 1728⟩), (16, ⟨[], 20685514809952653407837, 2048⟩), (18, ⟨[], 17359221971967836881896586927, 2624⟩), (22, ⟨[], 692212272557557726349195515994581, 3040⟩)], []⟩),
  (101, ⟨3360, 24, [(2, ⟨[10303], 1, 0⟩), (6, ⟨[15100497917], 1, 0⟩), (8, ⟨[10303], 1, 0⟩), (10, ⟨[2585122674619], 1, 0⟩), (12, ⟨[2891083442729], 1, 0⟩), (16, ⟨[], 495524866683236613273561451103, 2752⟩), (18, ⟨[], 170902383709652215219813338051451, 2976⟩), (20, ⟨[10303], 1, 0⟩), (22, ⟨[], 2674814932656234398364682705905741356866709, 3936⟩)], []⟩),
  (229, ⟨0, 15, [(6, ⟨[215227848907], 1, 0⟩), (10, ⟨[], 398341412240537151131351, 2176⟩), (12, ⟨[], 20889421999306008742479178021, 2624⟩)], []⟩),
  (293, ⟨32, 11, [(2, ⟨[86143], 1, 0⟩), (4, ⟨[412891], 1, 0⟩), (6, ⟨[6718489], 1, 0⟩), (8, ⟨[86143], 1, 0⟩), (10, ⟨[], 210988204328838971959, 1888⟩)], []⟩),
  (421, ⟨0, 8, [], []⟩),
  (613, ⟨32, 5, [(4, ⟨[20161], 1, 0⟩)], []⟩),
  (677, ⟨0, 5, [(2, ⟨[459007], 1, 0⟩), (4, ⟨[1901], 1, 0⟩)], []⟩),
  (997, ⟨0, 3, [], []⟩),
  (1061, ⟨0, 3, [], []⟩),
  (1381, ⟨0, 2, [], []⟩),
  (1637, ⟨0, 2, [], []⟩),
  (2213, ⟨0, 2, [], []⟩),
  (19301, ⟨0, 9, [(6, ⟨[], 1782803049176515245950183, 2240⟩)], [(167, 4032)]⟩),
  (88741, ⟨0, 3, [], [(17, 1440)]⟩),
  (2426789, ⟨0, 2, [], [(31, 1344)]⟩),
  (351837221, ⟨0, 3, [(2, ⟨[], 1135682848007707, 1376⟩)], [(709, 2528)]⟩),
  (1445413861, ⟨0, 5, [], [(1723, 3904)]⟩),
  (11488911589, ⟨0, 2, [], [(233, 2080)]⟩),
  (12936304421, ⟨0, 2, [], [(337, 1408)]⟩),
  (18871143464293, ⟨0, 3, [], [(163, 2880)]⟩)]

private def bucket38 : List (ℕ × Row) := []

private def bucket39 : List (ℕ × Row) := [(103, ⟨2112, 29, [(6, ⟨[585604027], 1, 0⟩), (10, ⟨[24837228904511, 27457], 1, 0⟩), (12, ⟨[313], 4599804903375193615897, 1984⟩), (16, ⟨[], 9531993265696373376448650946993, 2880⟩), (18, ⟨[], 1719123581448138027562643544243028633, 3360⟩), (22, ⟨[], 382096079363662483730835826588152283, 3296⟩), (28, ⟨[], 1493658648664006489393998788649990081056477, 3904⟩)], []⟩),
  (167, ⟨32, 21, [(2, ⟨[28057], 1, 0⟩), (4, ⟨[19301], 1, 0⟩), (6, ⟨[31130721917], 1, 0⟩), (8, ⟨[28057], 1, 0⟩), (10, ⟨[32099, 1940599], 1, 0⟩), (12, ⟨[], 473375783427855652553947921, 2464⟩), (14, ⟨[28057], 1, 0⟩), (16, ⟨[], 67575223230561311592283823, 2400⟩), (18, ⟨[], 10268449314768133715916636356439123166297, 3712⟩), (20, ⟨[28057], 1, 0⟩)], []⟩),
  (359, ⟨32, 9, [(4, ⟨[16656709681], 1, 0⟩), (6, ⟨[4019, 1303], 1, 0⟩)], []⟩),
  (487, ⟨0, 6, [], []⟩),
  (743, ⟨0, 4, [(2, ⟨[552793], 1, 0⟩)], []⟩),
  (1063, ⟨32, 5, [(4, ⟨[1291], 1, 0⟩)], [(719, 544)]⟩),
  (1319, ⟨0, 2, [], []⟩),
  (1447, ⟨0, 2, [], []⟩),
  (1511, ⟨0, 2, [], []⟩),
  (1831, ⟨0, 2, [], []⟩),
  (2087, ⟨0, 2, [], []⟩),
  (2663, ⟨0, 2, [], [(37, 416)]⟩),
  (5479, ⟨0, 3, [], [(79, 992)]⟩),
  (9511, ⟨0, 1, [], [(569, 288)]⟩),
  (1395943, ⟨0, 1, [], [(1181, 64)]⟩),
  (996625831, ⟨0, 1, [], [(419, 864)]⟩),
  (1676483623, ⟨0, 1, [], [(223, 64)]⟩)]

private def bucket40 : List (ℕ × Row) := []

private def bucket41 : List (ℕ × Row) := [(41, ⟨15392, 30, [(2, ⟨[1723], 1, 0⟩), (6, ⟨[113229229], 1, 0⟩), (8, ⟨[1723], 1, 0⟩), (10, ⟨[4499415031], 1, 0⟩), (12, ⟨[17615988547, 110969, 11831], 1, 0⟩), (16, ⟨[], 65353006687519380705093457, 2400⟩), (18, ⟨[], 8759939737000245511941799, 2304⟩), (20, ⟨[1723], 1, 0⟩), (22, ⟨[], 10919610054116823386575609431067, 2880⟩), (26, ⟨[1723], 1, 0⟩), (28, ⟨[], 71613420061852753096102806653829320929859, 3776⟩)], []⟩),
  (233, ⟨32, 15, [(4, ⟨[95483851], 1, 0⟩), (6, ⟨[11488911589], 1, 0⟩), (10, ⟨[], 20592037022359530080981, 2048⟩), (12, ⟨[], 8906195099362022915492443, 2304⟩)], []⟩),
  (617, ⟨0, 16, [(2, ⟨[3931], 1, 0⟩), (4, ⟨[145159381141], 1, 0⟩), (8, ⟨[3931], 1, 0⟩), (12, ⟨[], 38592181531151807801943457426099, 2912⟩), (14, ⟨[3931], 1, 0⟩)], [(113, 3136)]⟩),
  (809, ⟨0, 4, [], []⟩),
  (937, ⟨0, 3, [], []⟩),
  (1129, ⟨0, 3, [], []⟩),
  (1193, ⟨32, 3, [(2, ⟨[1424443], 1, 0⟩)], []⟩),
  (1321, ⟨0, 2, [], []⟩),
  (2089, ⟨0, 2, [], []⟩),
  (2153, ⟨0, 2, [], []⟩),
  (2281, ⟨0, 2, [], []⟩),
  (2857, ⟨32, 4, [], [(139, 1184)]⟩),
  (4201, ⟨0, 4, [], [(353, 1280)]⟩),
  (15401, ⟨0, 1, [], [(131, 32)]⟩),
  (140521, ⟨0, 4, [], [(39449441, 2016)]⟩),
  (156841, ⟨0, 2, [], [(11411291417, 768)]⟩),
  (3500201, ⟨0, 5, [(2, ⟨[28411], 1, 0⟩)], [(43, 3200)]⟩),
  (87683177, ⟨32, 4, [(2, ⟨[8353], 1, 0⟩)], [(139, 2816)]⟩),
  (201261481, ⟨0, 5, [], [(691, 3840)]⟩),
  (2891083442729, ⟨0, 2, [], [(101, 2400)]⟩)]

private def bucket42 : List (ℕ × Row) := []

private def bucket43 : List (ℕ × Row) := [(43, ⟨15680, 23, [(4, ⟨[3500201], 1, 0⟩), (10, ⟨[6038099], 1, 0⟩), (12, ⟨[], 40911050578149780601, 1824⟩), (16, ⟨[], 216177342546567307679383, 2144⟩), (18, ⟨[], 99175288689375807257, 1856⟩), (22, ⟨[], 884148445987561332939645066201750893, 3328⟩)], []⟩),
  (107, ⟨3168, 22, [(4, ⟨[627091], 1, 0⟩), (6, ⟨[1214826131], 1, 0⟩), (10, ⟨[2531], 1, 0⟩), (12, ⟨[], 17354493736051281660371, 2048⟩), (16, ⟨[], 298001434996696772340986314384801, 3008⟩), (18, ⟨[], 1458367844971174212254357, 2240⟩)], []⟩),
  (491, ⟨32, 8, [(2, ⟨[6529], 1, 0⟩)], [(223, 384)]⟩),
  (619, ⟨0, 5, [], []⟩),
  (683, ⟨32, 4, [], []⟩),
  (811, ⟨0, 5, [], [(941, 256)]⟩),
  (1259, ⟨32, 5, [(2, ⟨[1693], 1, 0⟩)], [(113, 736)]⟩),
  (1451, ⟨0, 2, [], []⟩),
  (1579, ⟨0, 2, [], []⟩),
  (2027, ⟨0, 2, [], []⟩),
  (4651, ⟨0, 6, [], [(30103, 1984)]⟩),
  (95531, ⟨0, 7, [(6, ⟨[], 1805462172200657056568965897, 2528⟩)], [(173, 3392)]⟩),
  (192811, ⟨0, 1, [], [(673, 32)]⟩),
  (579883, ⟨0, 2, [], [(761, 1216)]⟩),
  (150332843, ⟨0, 4, [(2, ⟨[840241], 1, 0⟩)], [(31, 3168)]⟩),
  (13739597803, ⟨0, 1, [], [(317, 1024)]⟩),
  (805243954219, ⟨0, 2, [], [(59, 2368)]⟩),
  (4242586390571, ⟨0, 2, [], [(61, 2368)]⟩),
  (25977783867691, ⟨0, 1, [], [(10627, 160)]⟩),
  (32528030679467, ⟨0, 3, [(2, ⟨[], 1058072779884378909726083557, 2496⟩)], [(313, 2944)]⟩)]

private def bucket44 : List (ℕ × Row) := []

private def bucket45 : List (ℕ × Row) := [(109, ⟨2816, 23, [(4, ⟨[24061], 1, 0⟩), (6, ⟨[53306107], 1, 0⟩), (10, ⟨[9967], 23971944503021153, 1504⟩), (12, ⟨[], 2838707974206810175409941, 2272⟩), (16, ⟨[], 400706797255068758036954693985521, 3008⟩), (18, ⟨[], 2664128404134007786366568953129253, 3104⟩), (22, ⟨[], 17292468164115937822775139251397028589, 3456⟩)], []⟩),
  (173, ⟨512, 19, [(2, ⟨[30103], 1, 0⟩), (4, ⟨[95531], 1, 0⟩), (6, ⟨[8576317], 1, 0⟩), (8, ⟨[30103], 1, 0⟩), (10, ⟨[], 1050148826719336195721, 1952⟩), (12, ⟨[], 4604380875173944579871833, 2272⟩), (14, ⟨[30103], 1, 0⟩), (16, ⟨[], 576601210794774030777521445754267, 3040⟩), (18, ⟨[], 12135078677104344006949726606153368979, 3424⟩)], []⟩),
  (557, ⟨32, 6, [(4, ⟨[96427561501], 1, 0⟩)], []⟩),
  (877, ⟨0, 4, [], []⟩),
  (941, ⟨0, 3, [(2, ⟨[811], 1, 0⟩)], []⟩),
  (1069, ⟨0, 3, [], []⟩),
  (1453, ⟨0, 4, [], [(131, 768)]⟩),
  (1709, ⟨32, 3, [(2, ⟨[2922391], 1, 0⟩)], [(223, 448)]⟩),
  (1901, ⟨0, 2, [], [(677, 32)]⟩),
  (2029, ⟨0, 2, [], []⟩),
  (2221, ⟨0, 2, [], []⟩),
  (2861, ⟨0, 8, [(2, ⟨[430957], 1, 0⟩), (6, ⟨[], 548604002128702866067, 1920⟩)], [(149, 2400)]⟩),
  (19501, ⟨0, 3, [], [(503, 1088)]⟩),
  (60589, ⟨0, 1, [], [(887, 320)]⟩),
  (430957, ⟨0, 4, [], [(2861, 1984)]⟩),
  (56277101, ⟨0, 1, [], [(593, 224)]⟩),
  (113229229, ⟨0, 5, [], [(41, 4128)]⟩),
  (217869037, ⟨0, 2, [], [(443, 1632)]⟩),
  (5908670381, ⟨0, 2, [], [(277, 1952)]⟩),
  (19408913261, ⟨0, 2, [], [(373, 1152)]⟩),
  (126867415853933, ⟨0, 3, [(2, ⟨[], 98744424573342927503113021, 2400⟩)], [(67, 4224)]⟩)]

private def bucket46 : List (ℕ × Row) := []

private def bucket47 : List (ℕ × Row) := [(47, ⟨17536, 2, [], []⟩),
  (239, ⟨32, 14, [(2, ⟨[3019], 1, 0⟩), (4, ⟨[3276517921], 1, 0⟩), (8, ⟨[3019], 1, 0⟩), (10, ⟨[], 26550464126812634441687, 2080⟩), (12, ⟨[], 1505656684590852648797983, 2240⟩)], []⟩),
  (367, ⟨32, 22, [(6, ⟨[233437, 92882357], 1, 0⟩), (10, ⟨[1783], 24928392738061853664119, 2080⟩), (12, ⟨[], 112954068984392784784168156157, 2688⟩), (16, ⟨[], 454406051013462760838522105594576896399, 3584⟩), (18, ⟨[], 14627635688583596304904549227422284256181294097, 4288⟩)], [(83, 3712)]⟩),
  (431, ⟨0, 7, [(6, ⟨[1009], 1, 0⟩)], []⟩),
  (751, ⟨0, 4, [], []⟩),
  (1327, ⟨0, 2, [], []⟩),
  (1583, ⟨0, 2, [], []⟩),
  (2287, ⟨0, 2, [], []⟩),
  (9391, ⟨0, 1, [], [(983, 224)]⟩),
  (9967, ⟨0, 3, [], [(109, 1184)]⟩),
  (11503, ⟨0, 3, [], [(467, 1216)]⟩),
  (15919, ⟨0, 1, [], [(409, 384)]⟩),
  (153436090543, ⟨0, 3, [], [(73, 3264)]⟩)]

private def bucket48 : List (ℕ × Row) := []

private def bucket49 : List (ℕ × Row) := [(113, ⟨448, 32, [(2, ⟨[991], 1, 0⟩), (8, ⟨[991], 1, 0⟩), (10, ⟨[617], 555085255645420259, 1632⟩), (12, ⟨[68147, 1951, 802198966531], 1, 0⟩), (16, ⟨[1259], 566356365970842946503877118579, 2752⟩), (18, ⟨[], 9104841786285852222140180721263281123, 3424⟩), (22, ⟨[], 1484520425576434196455942238665054573307722183, 4192⟩), (26, ⟨[991], 1, 0⟩), (28, ⟨[], 3090699901812715724400209560241181333420642869189106280381, 5344⟩), (30, ⟨[], 126897578926837836285743652330288245808515076516642116058473, 5472⟩)], []⟩),
  (241, ⟨32, 14, [(6, ⟨[63113, 3117376319], 1, 0⟩), (10, ⟨[], 13625956967612438879, 1760⟩), (12, ⟨[], 1698257678577380445298567, 2240⟩)], []⟩),
  (433, ⟨0, 7, [(6, ⟨[5209], 1, 0⟩)], [(30941, 32)]⟩),
  (881, ⟨0, 4, [(2, ⟨[40897], 1, 0⟩)], []⟩),
  (1009, ⟨0, 4, [], [(431, 256)]⟩),
  (1201, ⟨0, 3, [], []⟩),
  (1777, ⟨0, 2, [], []⟩),
  (2161, ⟨0, 4, [], [(593, 800)]⟩),
  (6449, ⟨0, 2, [], [(139, 608)]⟩),
  (6577, ⟨32, 5, [(4, ⟨[1084451], 1, 0⟩)], [(353, 1824)]⟩),
  (33457, ⟨0, 2, [], [(659, 672)]⟩),
  (830833, ⟨0, 7, [(6, ⟨[], 328914448003502041859441764822572343, 3296⟩)], [(911, 4320)]⟩),
  (840241, ⟨0, 3, [], [(150332843, 1440)]⟩),
  (13718321, ⟨0, 2, [], [(283, 1344)]⟩),
  (52274161, ⟨0, 1, [], [(463, 672)]⟩),
  (4802611441, ⟨0, 3, [], [(263, 2144)]⟩),
  (16656709681, ⟨0, 2, [], [(359, 1216)]⟩)]

private def bucket50 : List (ℕ × Row) := []

private def bucket51 : List (ℕ × Row) := [(179, ⟨320, 19, [(6, ⟨[465900166691], 1, 0⟩), (10, ⟨[], 1476506973452541937787, 1952⟩), (12, ⟨[], 13773436437177678648842599, 2336⟩), (16, ⟨[], 8614271778343053099690062630693, 2848⟩), (18, ⟨[], 35792133474583554973841412894654212574781, 3744⟩)], []⟩),
  (307, ⟨32, 17, [(4, ⟨[1051, 1621], 1, 0⟩), (6, ⟨[1274564409623], 1, 0⟩), (10, ⟨[], 12135499643725165489, 1760⟩), (12, ⟨[], 20390887542170848365521, 2048⟩), (16, ⟨[], 22053675034602274485575902995876173, 3168⟩)], [(17, 1696)]⟩),
  (499, ⟨0, 6, [], []⟩),
  (563, ⟨0, 6, [(2, ⟨[10243], 1, 0⟩), (4, ⟨[100648118041], 1, 0⟩)], []⟩),
  (691, ⟨32, 19, [(6, ⟨[201261481], 1, 0⟩), (10, ⟨[], 24854751785966517721989384461, 2624⟩), (12, ⟨[], 11867671737515078848413213281823433, 3168⟩), (16, ⟨[], 6107647843075281563923824418421953565086099, 3968⟩), (18, ⟨[], 1291914609293426832775792841959712034923417907022909, 4736⟩)], [(89, 3616), (149, 832)]⟩),
  (883, ⟨0, 12, [(10, ⟨[], 12542130584817661821301955131, 2592⟩)], [(199, 2528)]⟩),
  (947, ⟨0, 3, [], []⟩),
  (1459, ⟨0, 2, [], []⟩),
  (1523, ⟨0, 2, [], []⟩),
  (1907, ⟨0, 2, [], []⟩),
  (2099, ⟨0, 2, [], []⟩),
  (4019, ⟨0, 2, [], [(359, 544)]⟩),
  (5107, ⟨0, 6, [], [(311, 2144)]⟩),
  (7603, ⟨0, 2, [], [(419, 320)]⟩),
  (68147, ⟨32, 4, [], [(113, 2048)]⟩),
  (5229043, ⟨0, 5, [(4, ⟨[], 4951217315114730776265551, 2272⟩)], [(13, 3328)]⟩),
  (160174771, ⟨0, 1, [], [(257, 704)]⟩),
  (1220002291, ⟨0, 1, [], [(1274564409623, 256)]⟩)]

private def bucket52 : List (ℕ × Row) := []

private def bucket53 : List (ℕ × Row) := [(53, ⟨12416, 19, [(6, ⟨[778986167], 1, 0⟩), (10, ⟨[], 178250690949465223, 1600⟩), (12, ⟨[11681692691969], 1, 0⟩), (16, ⟨[], 121936356626073149, 1568⟩), (18, ⟨[], 48462152114082501880441639027, 2656⟩)], []⟩),
  (181, ⟨0, 20, [(6, ⟨[4338835663], 1, 0⟩), (10, ⟨[727], 52198426022458982993, 1824⟩), (12, ⟨[], 1243222805588133145313080453, 2496⟩), (16, ⟨[], 1334330052880007782765169510725896497, 3360⟩), (18, ⟨[], 43713986862401934971169718340891095138399, 3776⟩)], []⟩),
  (373, ⟨32, 9, [(4, ⟨[19408913261], 1, 0⟩), (6, ⟨[93115265278967], 1, 0⟩)], []⟩),
  (757, ⟨0, 12, [(10, ⟨[], 695253001351430256034674463, 2496⟩)], [(59, 2496)]⟩),
  (821, ⟨0, 4, [], []⟩),
  (1013, ⟨0, 3, [(2, ⟨[14071], 1, 0⟩)], []⟩),
  (1973, ⟨0, 2, [], []⟩),
  (2293, ⟨0, 2, [], []⟩),
  (62060021, ⟨0, 4, [], [(19, 3232)]⟩),
  (92882357, ⟨32, 2, [], [(367, 1696)]⟩),
  (123210869, ⟨32, 2, [], [(131, 1728)]⟩),
  (192750517, ⟨0, 2, [], [(263, 1632)]⟩),
  (1205476469, ⟨0, 3, [(2, ⟨[], 1453173518518184431, 1664⟩)], [(157, 2560)]⟩),
  (2919196853, ⟨0, 1, [], [(17, 384)]⟩),
  (41284013010997, ⟨0, 1, [], [(571, 992)]⟩)]

private def bucket54 : List (ℕ × Row) := []

private def bucket55 : List (ℕ × Row) := [(311, ⟨32, 10, [(2, ⟨[5107], 1, 0⟩), (6, ⟨[232096537], 1, 0⟩), (8, ⟨[5107], 1, 0⟩)], []⟩),
  (439, ⟨32, 8, [(4, ⟨[37226181521], 1, 0⟩), (6, ⟨[14255627], 1, 0⟩)], [(1049, 160)]⟩),
  (503, ⟨0, 6, [(2, ⟨[19501], 1, 0⟩), (4, ⟨[64141071121], 1, 0⟩)], []⟩),
  (631, ⟨0, 8, [], [(587, 832)]⟩),
  (823, ⟨0, 4, [], []⟩),
  (887, ⟨0, 3, [(2, ⟨[60589], 1, 0⟩)], []⟩),
  (1399, ⟨0, 2, [], []⟩),
  (1783, ⟨0, 5, [(4, ⟨[67271], 1, 0⟩)], [(367, 1152)]⟩),
  (1847, ⟨0, 2, [], []⟩),
  (2039, ⟨0, 2, [], []⟩),
  (11831, ⟨32, 2, [], [(41, 800)]⟩),
  (14071, ⟨0, 1, [], [(1013, 192)]⟩),
  (1940599, ⟨0, 2, [], [(167, 736)]⟩),
  (778986167, ⟨0, 3, [(2, ⟨[], 606819449156338057, 1632⟩)], [(53, 2336)]⟩),
  (4499415031, ⟨0, 4, [], [(41, 3424)]⟩),
  (93115265278967, ⟨0, 1, [], [(373, 576)]⟩)]

private def bucket56 : List (ℕ × Row) := []

private def bucket57 : List (ℕ × Row) := [(313, ⟨0, 18, [(6, ⟨[32528030679467], 1, 0⟩), (10, ⟨[], 45496715226775242238997, 2080⟩), (12, ⟨[], 68230482393564369051965163217, 2656⟩), (16, ⟨[], 8513323650861412285292940499857514436561, 3712⟩)], [(103, 1856)]⟩),
  (569, ⟨32, 5, [(4, ⟨[9511], 1, 0⟩)], []⟩),
  (761, ⟨32, 6, [(2, ⟨[579883], 1, 0⟩)], [(67, 736)]⟩),
  (953, ⟨32, 3, [(2, ⟨[5023], 1, 0⟩)], []⟩),
  (1657, ⟨0, 2, [], []⟩),
  (1721, ⟨0, 2, [], []⟩),
  (1913, ⟨0, 2, [], []⟩),
  (2297, ⟨0, 2, [], []⟩),
  (5113, ⟨32, 9, [(6, ⟨[14686393], 1, 0⟩)], [(71, 3168)]⟩),
  (5881, ⟨0, 4, [], [(1214826131, 1440)]⟩),
  (18041, ⟨0, 6, [], [(13, 2656)]⟩),
  (70841, ⟨32, 8, [(2, ⟨[128341], 1, 0⟩)], [(19, 3776)]⟩),
  (110969, ⟨0, 2, [], [(41, 1056)]⟩),
  (461561, ⟨0, 4, [], [(73, 1984)]⟩),
  (704761, ⟨0, 1, [], [(839, 384)]⟩),
  (2180921, ⟨0, 2, [], [(331, 896)]⟩),
  (4113721, ⟨0, 1, [], [(233437, 352)]⟩),
  (14686393, ⟨0, 2, [], [(5113, 960)]⟩),
  (2666986681, ⟨0, 3, [], [(227, 2656)]⟩)]

private def bucket58 : List (ℕ × Row) := []

private def bucket59 : List (ℕ × Row) := [(59, ⟨10016, 23, [(2, ⟨[3541], 1, 0⟩), (6, ⟨[757, 4691], 1, 0⟩), (8, ⟨[3541], 1, 0⟩), (10, ⟨[805243954219], 1, 0⟩), (12, ⟨[], 1809873235795386729241, 1952⟩), (16, ⟨[], 361353204962363828785531, 2176⟩), (18, ⟨[], 133697756407027732618836578191, 2688⟩), (20, ⟨[3541], 1, 0⟩), (22, ⟨[], 3510560793849907751974626892589, 2816⟩)], []⟩),
  (251, ⟨0, 14, [(2, ⟨[1471], 1, 0⟩), (6, ⟨[251059142817757], 1, 0⟩), (8, ⟨[1471], 1, 0⟩), (10, ⟨[], 996485371546731729076261, 2208⟩), (12, ⟨[], 62779574892815645663533519513, 2656⟩)], []⟩),
  (379, ⟨0, 9, [], []⟩),
  (443, ⟨32, 12, [(6, ⟨[217869037], 1, 0⟩), (10, ⟨[], 4648227196802681694379, 1984⟩)], [(67, 1472)]⟩),
  (571, ⟨32, 10, [(6, ⟨[41284013010997], 1, 0⟩)], [(31, 64), (461, 1248)]⟩),
  (827, ⟨32, 4, [(2, ⟨[684757], 1, 0⟩)], []⟩),
  (1019, ⟨0, 3, [], []⟩),
  (1531, ⟨0, 2, [], []⟩),
  (1723, ⟨32, 16, [(4, ⟨[1445413861], 1, 0⟩), (10, ⟨[], 1767667399325495343379133, 2240⟩), (12, ⟨[], 55226652022619479793648525108175427, 3200⟩)], [(41, 4800)]⟩),
  (1787, ⟨0, 2, [], []⟩),
  (1979, ⟨0, 2, [], []⟩),
  (3323, ⟨32, 2, [], [(73, 512)]⟩),
  (4091, ⟨0, 1, [], [(86143, 32)]⟩),
  (28411, ⟨0, 4, [], [(3500201, 1824)]⟩),
  (38971, ⟨0, 1, [], [(2003, 160)]⟩),
  (517243, ⟨0, 2, [], [(227, 1152)]⟩),
  (1424443, ⟨0, 1, [], [(1193, 32)]⟩),
  (53306107, ⟨0, 5, [(4, ⟨[], 8074355653340698936673238920201, 2848⟩)], [(109, 3584)]⟩),
  (585604027, ⟨0, 6, [(4, ⟨[], 44869290061550428223518235328061, 2944⟩)], [(103, 4736)]⟩),
  (7960598843, ⟨0, 4, [(2, ⟨[], 63371133947133537493, 1824⟩)], [(151, 3712)]⟩),
  (2141993519227, ⟨0, 1, [], [(17, 672)]⟩),
  (2585122674619, ⟨0, 3, [], [(101, 2816)]⟩)]

private def bucket60 : List (ℕ × Row) := []

private def bucket61 : List (ℕ × Row) := [(61, ⟨9504, 23, [(6, ⟨[52379047267], 1, 0⟩), (10, ⟨[4242586390571], 1, 0⟩), (12, ⟨[], 2698588123869212594293, 1984⟩), (16, ⟨[], 362759437743508955104646759, 2464⟩), (18, ⟨[], 607127818287731321660577427051, 2752⟩), (22, ⟨[], 40957844886377442763169709027626155549, 3488⟩)], []⟩),
  (317, ⟨32, 10, [(6, ⟨[13739597803], 1, 0⟩)], []⟩),
  (509, ⟨32, 6, [(2, ⟨[6037], 1, 0⟩)], []⟩),
  (701, ⟨32, 4, [(2, ⟨[492103], 1, 0⟩)], []⟩),
  (829, ⟨0, 4, [], []⟩),
  (1021, ⟨0, 3, [], []⟩),
  (1213, ⟨0, 3, [], []⟩),
  (1277, ⟨0, 2, [], []⟩),
  (1597, ⟨0, 2, [], []⟩),
  (1789, ⟨0, 2, [], []⟩),
  (2237, ⟨0, 2, [], []⟩),
  (24061, ⟨0, 9, [(6, ⟨[], 1750240756974145601201, 1952⟩)], [(109, 4000)]⟩),
  (8576317, ⟨0, 4, [], [(173, 2912)]⟩),
  (37140797, ⟨0, 4, [(2, ⟨[51157], 1, 0⟩)], [(37, 2752)]⟩),
  (15100497917, ⟨0, 4, [(2, ⟨[], 228025037356421836807, 1888⟩)], [(101, 3680)]⟩),
  (31130721917, ⟨0, 4, [(2, ⟨[], 1990436931425263, 1408⟩)], [(167, 3584)]⟩),
  (232611722621, ⟨32, 2, [], [(17293, 2432)]⟩)]

private def bucket62 : List (ℕ × Row) := []

private def bucket63 : List (ℕ × Row) := [(127, ⟨2528, 19, [(4, ⟨[262209281], 1, 0⟩), (10, ⟨[], 47834644354838156839, 1824⟩), (12, ⟨[], 17745074512381246528093441, 2336⟩), (16, ⟨[], 4616286038541669433183364625464321, 3104⟩), (18, ⟨[], 74456077515638586287814488044114033537, 3520⟩)], []⟩),
  (191, ⟨32, 18, [(6, ⟨[10627, 183569], 1, 0⟩), (10, ⟨[], 64955127378814706256961, 2112⟩), (12, ⟨[92041], 1, 0⟩), (16, ⟨[], 3153651086937051299292748168322873857, 3392⟩)], []⟩),
  (383, ⟨32, 8, [(2, ⟨[147073], 1, 0⟩), (6, ⟨[24918639887359], 1, 0⟩)], []⟩),
  (1087, ⟨0, 11, [(6, ⟨[], 1651113709150307137, 1664⟩), (10, ⟨[], 381890583129299203178561, 2176⟩)], [(257, 2720)]⟩),
  (1151, ⟨32, 3, [(2, ⟨[3673], 1, 0⟩)], []⟩),
  (1279, ⟨0, 2, [], []⟩),
  (1471, ⟨0, 11, [(10, ⟨[], 4532707776990342372167053, 2272⟩)], [(251, 2816)]⟩),
  (1663, ⟨0, 2, [], []⟩),
  (2111, ⟨0, 2, [], []⟩),
  (2239, ⟨0, 2, [], []⟩),
  (5503, ⟨0, 2, [], [(929, 256)]⟩),
  (10303, ⟨32, 11, [(4, ⟨[372649725281, 30241], 1, 0⟩), (6, ⟨[], 9419343444813078071359, 2016⟩), (10, ⟨[], 13479666657447977494975605754806702753473, 3712⟩)], [(101, 4512)]⟩),
  (86143, ⟨0, 5, [(4, ⟨[541, 4091], 1, 0⟩)], [(293, 2304)]⟩),
  (459007, ⟨0, 2, [], [(677, 640)]⟩),
  (5064511, ⟨0, 5, [], [(283, 2912)]⟩),
  (46753151, ⟨0, 2, [], [(347, 1312)]⟩),
  (3117376319, ⟨0, 1, [], [(241, 928)]⟩),
  (502628805631, ⟨0, 3, [], [(89, 3232)]⟩),
  (24837228904511, ⟨0, 2, [], [(103, 2016)]⟩),
  (24918639887359, ⟨0, 1, [], [(383, 512)]⟩)]

def table : Table := #[bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9, bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19, bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29, bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39, bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49, bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59, bucket60, bucket61, bucket62, bucket63]

def support : ℕ := fromLimbs [21221416687098105731402392508766989322365531627069201209205533977267595262815, 73330365202127000662870002463153634887363572527361616973816720893604145694531, 91541624341574584657663807946707001370784172938401868480944549646844934394254, 28904260119509195667932268711648428384657050739820662465949083438498446704131, 43128372926405182243691533033170804374898454775977459773888711331677004250370, 93934816085887954510448960276636801943655252144222932003689465371404274276334, 61635553436191501281287504601754895073791201137578466060737783377017189399097, 34710075262059811351663102182306567589352037112785081012245522931766723181341, 83460290330419825491357680512214137185319180116169253779416440025462276574706, 55373210070012792386587991454328852648648285479680779910617227569778843497822, 79275126490243054552337884794100354797624575462945375102017137037639635511647, 11574220907077851995743453524723500187795920029840568470304568263534928638690, 63277631511374092631033039697181466567272949404967470170513308304522379903027, 68686716932844225756829155408905226659698221414273560084465094851375735242284, 108965710304774457058486188126024103282529987705343281832602360348505274855477, 107989245919176132959923620113590748191903168835792112329639145902416893929891, 101382089477578416938300448717906336241951307576864257454682486772041160118122, 108403221585130181865435714820812611879849781794361031856147518983597346390742, 40889695934909923562450534013743677425302723156022654253025822245522410916, 82049817179923787363562295468629102744103447354100004179690406689309685036776, 31931566805299276011371113602767773470084414092820516601618489567206569220552, 61202836576205095437076834450982552186839556693412695262463005607077949716099, 40104687170276545324891592663965091734069447120718090007350087908028971071709, 12438099267497000766047346925920414084706193962137761782074011682700838822329, 17863891505420832064814150718675179974103415863977045861811848188622345393974, 47077281613903261581720575388756707044472386503768289055887759325697296341808, 6159703854726422850327292990499091526879790621657695113562590230351490443750, 10097031185531544337482964802212967826081386255156125391299198473821132784688, 14589524810535532885125522900321260964003109953322556044024842352855616425498, 62109328899326954355821008010210990586598312839925014778821816113638679464246, 81430988762431981412371058514494034871965458551781946308187367253265633777002, 41046664731052641843409652983625954428228908775343633170808703385726966659357, 83774635925749205781927420393830401453426641838469191631848411827752400855647, 21726594096824163316535514746532970074754628320860217583771698923222623342644, 75384428363994473536171047941196329550430410269793103231438120937099166289581, 66030149995608783358854222419491232615591984094849306332095031603155610903643, 111143566887028824730172354294102985947938071509692218744695027664654455828391, 24474819582179850133160857153074156558886743595625109182748526730490958917953, 200931454257535969869622244408975817130993477687621469729321778341238628491, 25312175092162450704233309957722694846830240489058366029045512660678759883482, 87996808692075569375650224952513288305614085739348571900258774335020580554657, 15525483670491472876195133654891120940626589837039023402640127853024060859809, 3052460747302886887731933077602537726062201599155762750108747506307947334025, 56197176643961248489422403741040085305964682485067063382245093817943789468421, 47836638037794828541189999040217821305437402999493856466416652711156946235353, 25704106997758360667002159059116301842273330943788723231575971114675178122258, 59894731389268927390790971395653652627197474092899623454818628784750056409597, 106709464504871322021568723444607481767066362608163146166345191554808331055541, 76056118913859456067456049883679254618030248524769662621421015343459837424959, 28372312381619302359581527764347581179900859661874871351866251401921114486876, 52996849156152501682900248672290236892282454343134927682935187977820114652202, 42728752048414687300243953585549705478417944785928962696304255383793897965655, 88290936496259707553245767049167942489626713758003963744372252654777732439837, 36241046558870282363443081736965972805804983817820857891354574409517016993214, 36566135164886784378522206566668322004682716145002513475976895356693312509078, 100674818931463493716185791094229227784644984154967449592216368811129948131749, 78746420938990859601301578716522050709451047398386649815867350005192691875622, 4417153937160072241780578791851190480987658159960211147149830287476848446558, 29032233399057134812025431349342764243256513027317609464875244299167611362735, 29263845489184970172095347792237419934731013803046830249417806874439094979899, 84628314321565860350317176968344695835721249144214341450156438143097524494475, 54350823222555517057940261459755337662151973297001625007660407104804871392375, 36229769618942681408966405058397679565184282716689195628958799972754637702441, 73939396358685985118198245763568751550655128250063741417240311967877739563656, 109985320420004252138995349607297773445985736072272732767829083787396408467096, 60402962304808082835935189570849400321241293236139472045341628869464686522411, 113818797811810340692757919529680753579571060953476838126361965050397282892997, 45880373391327115692332987073815516922447604231710831684726692984617737705957, 141250650790190611067114007415886719322780545764329034279491879635996954627, 103746184072001971054744664462755743214622930265314812872721588899732115065189, 15776302052147391122605244282166920599349048067308939004711767403629559009275, 33922914656355524020995646138670640230783806555117307208024074255005025439967, 170697325042180673410687412361237671612068144716174607706055677652270077875, 72276436244441855026900797380493938992113784061214984577844252520989805244925, 12297536139596905075215048913222665396266302102050194400380947056523249136605, 51198088912434830721758585796273822396510503803042563446681491994412129926682, 97764912889273891040373938683435211991612553510633829990832224810070353502324, 30361856782848196596901762737843513900465858641823268209146715147524680117902, 29495470746073878455566397670379963374637052602202542045766106136709698783993, 44580505255407945493770095561189564811050800731244204985973450877467120824370, 58503388722698037835840938059383564466623570131919761820577598039425380102410, 9992699103912269084580203751630722834935141181200040928697272104340395537053, 63335966634851849610161270615049751959705533439923441251385525166331083178200, 75286281670595791368919436264883346126178903651024486048792140612096184996772, 47076226716075591175923946871642778820534285201759620259573641351220209414859, 103994294257640097380728798757891461497135269529174826867492478721316535361461, 16625812657653]

private def inverse : ℕ := fromLimbs [11158403700718491752182734421766564388066009578114666828767339001788781208297, 97171574753686984111619113229748324157158399314842200675601261202496332869270, 29614862482268090978792209244374770873126544801787186118840179548464558904900, 63615010111138388962359614469814412016364569507955581198913728686841468990966, 19549953505807122973521876477116029653322757005640529265694560256964462543557, 69079052005689508056296997504976247154959298951077596740639320859897515399023, 112753652642520319498601101391004032859291528744349217553524082386659644085489, 43179851846183503521288399945737674926190566315294388196729589821891197867359, 662817187944466693117730273752484535624700940346425673836897731336589165068, 17003666562032586235407646131338039846087078603895695203234881983974750767742, 69333677921892706537825688521923957711538522365434181495527435744261087852600, 5698167074783251187640187647208061481249245824232881646236807528699165704844, 82730233917837560127384887891602740377495489341389993136944248355240719018971, 114385981114586312447856962647896627612139226784116458833081351419845297916741, 106369001375341676597076042385722340652918930816361724468165391046991516733311, 44836414220024087521331667081500146066260404133626555366891723400638471005183, 52584710677207524086721066677513512738760675277902362141978180353322624250174, 24928806802721276350674998580824543196624913230122955987698207117735279542210, 93862402780601530392433860289964215795175122891280778521984088733658361947349, 886342850828180393453046191192925217006561481205493451890100140294172262267, 31595628974959608010688003985899125557538194825651072336469665237338853695733, 115343540170010255664477122294337654100248988253382931499012987128846762451966, 57858768221076169216584391996216967103093955613128071276575043158304544810045, 27058917093762271031918103133341366332687428461859220550897670052300464727608, 36755550583161169948257854184101446465891771047865020139766333729008657078218, 88928942332038507254088296908410812426828527812844972746253640989528762579201, 115573930127016901148493071969705988425216539466563747253958278697785443698544, 107508812706812033054766584937741281184031990578357777280842158367014633609592, 27462483486026958665470452754901684100685164632941485686376198763489938491833, 85514602176837943336391994162067135230109188942624342737696338536829574849709, 15098131440208006531005488477636713598152570418223472388318724670418876344975, 50413702885175173737195632363696670948628916642976524103347343170002403502359, 107707136778957342458908216463890691119616102961401069876390566193283706125529, 111316641818600498550899530518097149854985271470815753949528442772833713513885, 88143821820478758660069531545856193848613210327315876770296562555971657219431, 15592918371953497635988734018790121492165703864078391369249135292817186337174, 47238023036913764400676470770371810034105131876532505073668982148320072948717, 32523654200683601720556712606845130918335898171160975369685356826455263833567, 50758406029915138083055213150699053241848009103173704049991288609197132700241, 79002250505316104098147713107769007491674255358228090067178168538618288992415, 1900324290117546936943938577223477466335704879715972791081577067391919574478, 13532110793710034848060480328880647094113598370695361240589216190235751231187, 28954921772830331063859613458718419386722909580192584538964702455199926063964, 113984057196858136179621763809323796858905200124781174873251193635592139044051, 63056214360136647520831185461380481996326038395989405637313281904040674902765, 44391673602842145444933432013340308128869121303391447283633164656196585838427, 27849942751409342429041111414296882653286507354493465077083648905964518350273, 77861098632423612302897736866483600580640298528667508537954098592042275812632, 97762210450855300806161280125338349758040211750433825836925667582317417773098, 69659966771962418692991385300741845938438736660673501005456972066142621692612, 29296342655517980969623996331016277866888708517980499897140344748112163058563, 14450854503650546381871794538425655034449926455205229533910967918602486995977, 80905362381798913761270894386271317286488557909231543987936989556791138119344, 80705090179029141778564425642034954264976377453767193657692117785738553294541, 106840604076656086899543394909991819836934923457248509409735067676821167470465, 8052715842862542247926970670905433097285336998321012624322617999970055441748, 53011318990703619023601747745706306393413598786354895842049411276184514775467, 70845285063302660061700522161736544875842953697201953232270695625957884846832, 102990077013701839611057302787756753768740317898919815588336373737820970190466, 70185204428284161177999750653948132250569541336646217256990224198226883889447, 75321124372609969513833722414657601851627034869091777834932827661465362444497, 63334328751406159669745091183776636294046926051647175997770955704442054917499, 55114255174953429222941325401662294412069053586190781052125796174675853830745, 21125378639737663964603699620340553307850011857322332869500362632078148771545, 18493907652781610859328441741887558619594806315959762424015754346198515432408, 19061889464901971874665056578181281716461011308460112601584929626195094769785, 82817072012095316210111978129250156686552221437453107575090409603643336607169, 112714118025374950949891441128443717744633044551615968165611214488539329522157, 5803093318365698025326331845555746652521508215864844084016502401263309111987, 90619278201718428962794614273138138440162390002489838753836435469727844323408, 85009727499885900611111319977815255429371352456746480732747962947398410031113, 17656744204908378997646482049885146130711132522117423324969316796162129686486, 102172648306452264643127799650210566224709639918740363447301423841631471554781, 27662290231920140074935078986621276142964523589303463692510679483184735607439, 101002306424649205246727408126002328486666438234016389889747591003704953743195, 81167646553526664381573009655131653473301720642708934450651717642304514621192, 102583302921878781381214172494063045829376917064261822413172958198268679746391, 70003989859784240215515790684218304860213450925312685186084364635627478414545, 46712091519792096757702421392074873952953421174039130854829927436354467573968, 73570205187916659489745360780482185964591978934590391896082296397554855894627, 30118837167419630522868332481849766017646951867163626912602018671579215936210, 22132993139621757910495436046287209640936281703041188321411670218979981574476, 19302436408082489765619487740895143402014257774831333660872999982646080170600, 64503239019100960368902992049730136487573304539080653685128090246131139192671, 113465117805286307697563410850323517002470605184134844506274616971402834539510, 27518146590814510677247405620784052159307021627122502814013234079353195700148, 10998836363830]

lemma coprime : support.Coprime (excluded table 32768) := by
  apply ResidualSupport.coprime_of_inverse (u := inverse)
  decide +kernel

lemma coverage : (List.range 2333).all (smallOK table 1155) = true := by decide +kernel

private def validPage (bs : List (ℕ × Row)) := bs.all (fun x => rowOK table known 1155 18000 4288 support x.1)
private theorem checkedPage0 : validPage bucket0 = true := by decide +kernel
private theorem checkedPage1 : validPage bucket1 = true := by decide +kernel
private theorem checkedPage2 : validPage bucket2 = true := by decide +kernel
private theorem checkedPage3 : validPage bucket3 = true := by decide +kernel
private theorem checkedPage4 : validPage bucket4 = true := by decide +kernel
private theorem checkedPage5 : validPage bucket5 = true := by decide +kernel
private theorem checkedPage6 : validPage bucket6 = true := by decide +kernel
private theorem checkedPage7 : validPage bucket7 = true := by decide +kernel
private theorem checkedPage8 : validPage bucket8 = true := by decide +kernel
private theorem checkedPage9 : validPage bucket9 = true := by decide +kernel
private theorem checkedPage10 : validPage bucket10 = true := by decide +kernel
private theorem checkedPage11 : validPage bucket11 = true := by decide +kernel
private theorem checkedPage12 : validPage bucket12 = true := by decide +kernel
private theorem checkedPage13 : validPage bucket13 = true := by decide +kernel
private theorem checkedPage14 : validPage bucket14 = true := by decide +kernel
private theorem checkedPage15 : validPage bucket15 = true := by decide +kernel
private theorem checkedPage16 : validPage bucket16 = true := by decide +kernel
private theorem checkedPage17 : validPage bucket17 = true := by decide +kernel
private theorem checkedPage18 : validPage bucket18 = true := by decide +kernel
private theorem checkedPage19 : validPage bucket19 = true := by decide +kernel
private theorem checkedPage20 : validPage bucket20 = true := by decide +kernel
private theorem checkedPage21 : validPage bucket21 = true := by decide +kernel
private theorem checkedPage22 : validPage bucket22 = true := by decide +kernel
private theorem checkedPage23 : validPage bucket23 = true := by decide +kernel
private theorem checkedPage24 : validPage bucket24 = true := by decide +kernel
private theorem checkedPage25 : validPage bucket25 = true := by decide +kernel
private theorem checkedPage26 : validPage bucket26 = true := by decide +kernel
private theorem checkedPage27 : validPage bucket27 = true := by decide +kernel
private theorem checkedPage28 : validPage bucket28 = true := by decide +kernel
private theorem checkedPage29 : validPage bucket29 = true := by decide +kernel
private theorem checkedPage30 : validPage bucket30 = true := by decide +kernel
private theorem checkedPage31 : validPage bucket31 = true := by decide +kernel
private theorem checkedPage32 : validPage bucket32 = true := by decide +kernel
private theorem checkedPage33 : validPage bucket33 = true := by decide +kernel
private theorem checkedPage34 : validPage bucket34 = true := by decide +kernel
private theorem checkedPage35 : validPage bucket35 = true := by decide +kernel
private theorem checkedPage36 : validPage bucket36 = true := by decide +kernel
private theorem checkedPage37 : validPage bucket37 = true := by decide +kernel
private theorem checkedPage38 : validPage bucket38 = true := by decide +kernel
private theorem checkedPage39 : validPage bucket39 = true := by decide +kernel
private theorem checkedPage40 : validPage bucket40 = true := by decide +kernel
private theorem checkedPage41 : validPage bucket41 = true := by decide +kernel
private theorem checkedPage42 : validPage bucket42 = true := by decide +kernel
private theorem checkedPage43 : validPage bucket43 = true := by decide +kernel
private theorem checkedPage44 : validPage bucket44 = true := by decide +kernel
private theorem checkedPage45 : validPage bucket45 = true := by decide +kernel
private theorem checkedPage46 : validPage bucket46 = true := by decide +kernel
private theorem checkedPage47 : validPage bucket47 = true := by decide +kernel
private theorem checkedPage48 : validPage bucket48 = true := by decide +kernel
private theorem checkedPage49 : validPage bucket49 = true := by decide +kernel
private theorem checkedPage50 : validPage bucket50 = true := by decide +kernel
private theorem checkedPage51 : validPage bucket51 = true := by decide +kernel
private theorem checkedPage52 : validPage bucket52 = true := by decide +kernel
private theorem checkedPage53 : validPage bucket53 = true := by decide +kernel
private theorem checkedPage54 : validPage bucket54 = true := by decide +kernel
private theorem checkedPage55 : validPage bucket55 = true := by decide +kernel
private theorem checkedPage56 : validPage bucket56 = true := by decide +kernel
private theorem checkedPage57 : validPage bucket57 = true := by decide +kernel
private theorem checkedPage58 : validPage bucket58 = true := by decide +kernel
private theorem checkedPage59 : validPage bucket59 = true := by decide +kernel
private theorem checkedPage60 : validPage bucket60 = true := by decide +kernel
private theorem checkedPage61 : validPage bucket61 = true := by decide +kernel
private theorem checkedPage62 : validPage bucket62 = true := by decide +kernel
private theorem checkedPage63 : validPage bucket63 = true := by decide +kernel

private theorem checkedPages : [bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9, bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19, bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29, bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39, bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49, bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59, bucket60, bucket61, bucket62, bucket63].all validPage = true := by
  simp only [List.all_cons, List.all_nil, checkedPage0, checkedPage1, checkedPage2, checkedPage3, checkedPage4, checkedPage5, checkedPage6, checkedPage7, checkedPage8, checkedPage9, checkedPage10, checkedPage11, checkedPage12, checkedPage13, checkedPage14, checkedPage15, checkedPage16, checkedPage17, checkedPage18, checkedPage19, checkedPage20, checkedPage21, checkedPage22, checkedPage23, checkedPage24, checkedPage25, checkedPage26, checkedPage27, checkedPage28, checkedPage29, checkedPage30, checkedPage31, checkedPage32, checkedPage33, checkedPage34, checkedPage35, checkedPage36, checkedPage37, checkedPage38, checkedPage39, checkedPage40, checkedPage41, checkedPage42, checkedPage43, checkedPage44, checkedPage45, checkedPage46, checkedPage47, checkedPage48, checkedPage49, checkedPage50, checkedPage51, checkedPage52, checkedPage53, checkedPage54, checkedPage55, checkedPage56, checkedPage57, checkedPage58, checkedPage59, checkedPage60, checkedPage61, checkedPage62, checkedPage63, Bool.true_and]

lemma checked_rows : (keys table).all (rowOK table known 1155 18000 4288 support) = true :=
  ResidualBound.all_keys (t := table) checkedPages

lemma budget : ((keys table).map (weight table)).sum = 407552 := by decide +kernel

theorem divisor {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500) : ¬n.Coprime 1155 :=
  certify (by decide : Nat.Coprime 2 1155) coverage checked_rows coprime (by decide) (large_tail (by decide) (by decide +kernel)) (by decide +kernel) budget (by decide +kernel) ho hn hs

end Cover1155

namespace Cover1365

private def bucket0 : List (ℕ × Row) := []

private def bucket1 : List (ℕ × Row) := [(193, ⟨32, 18, [(4, ⟨[1394714501], 1, 0⟩), (6, ⟨[1208179545301], 1, 0⟩), (10, ⟨[2662289521], 1, 0⟩), (12, ⟨[], 20496159531710402967268271, 2336⟩), (16, ⟨[], 1313213303729485733777638349539, 2784⟩)], []⟩),
  (257, ⟨32, 13, [(2, ⟨[1087], 1, 0⟩), (4, ⟨[398137391], 1, 0⟩), (6, ⟨[160174771], 1, 0⟩), (8, ⟨[1087], 1, 0⟩), (10, ⟨[54865148032607481054509], 1, 0⟩), (12, ⟨[62808687065057200355608963], 1, 0⟩)], []⟩),
  (449, ⟨32, 7, [(2, ⟨[2083], 1, 0⟩), (4, ⟨[3703062191], 1, 0⟩)], []⟩),
  (577, ⟨32, 5, [(4, ⟨[77053541], 1, 0⟩)], []⟩),
  (641, ⟨0, 5, [], []⟩),
  (769, ⟨0, 4, [], []⟩),
  (1153, ⟨0, 3, [], []⟩),
  (1217, ⟨0, 3, [(2, ⟨[1482307], 1, 0⟩)], []⟩),
  (1409, ⟨0, 2, [], []⟩),
  (1601, ⟨0, 8, [(2, ⟨[673], 1, 0⟩), (6, ⟨[2843], 1, 0⟩)], [(163, 2176)]⟩),
  (2113, ⟨0, 2, [], []⟩),
  (6529, ⟨0, 4, [], [(491, 1120)]⟩),
  (13441, ⟨0, 3, [], [(26881, 832)]⟩),
  (26881, ⟨0, 13, [(1, ⟨[13441], 1, 0⟩), (10, ⟨[], 2940326529998008443733812021851055130676633, 3936⟩), (12, ⟨[], 33998381749080903053820358863163617092574940526519, 4576⟩)], [(67, 5824)]⟩),
  (40897, ⟨0, 1, [], [(881, 320)]⟩),
  (62081, ⟨0, 2, [], [(757, 992)]⟩),
  (147073, ⟨0, 3, [], [(383, 1632)]⟩),
  (9170881, ⟨0, 7, [(6, ⟨[], 489297707644466946169672351971881801, 3296⟩)], [(139, 5088)]⟩),
  (262209281, ⟨0, 5, [], [(127, 4128)]⟩),
  (16912503169, ⟨0, 3, [], [(89, 2400)]⟩),
  (52753304641, ⟨0, 1, [], [(479, 608)]⟩),
  (24674378796673, ⟨0, 2, [], [(197, 2496)]⟩),
  (1651113709150307137, ⟨0, 1, [], [(1087, 1568)]⟩),
  (381890583129299203178561, ⟨0, 1, [], [(1087, 256)]⟩),
  (751670559138758105956097, ⟨0, 2, [], [(31, 3168)]⟩)]

private def bucket2 : List (ℕ × Row) := []

private def bucket3 : List (ℕ × Row) := [(67, ⟨5920, 34, [(4, ⟨[26881], 1, 0⟩), (6, ⟨[522061, 175897], 1, 0⟩), (10, ⟨[1890149702927663], 1, 0⟩), (12, ⟨[126867415853933, 5279], 1, 0⟩), (16, ⟨[443], 2443553221327662287419, 1984⟩), (18, ⟨[751410597400064602523400427092397], 1, 0⟩), (22, ⟨[], 15141765868890987213265947337790570432357, 3712⟩), (24, ⟨[26881], 1, 0⟩), (28, ⟨[], 163044360967198550222223840302868050243276539, 4096⟩), (30, ⟨[], 9002315813304505767134633721874848374856778467448319, 4832⟩)], []⟩),
  (131, ⟨928, 25, [(2, ⟨[17293], 1, 0⟩), (6, ⟨[189967, 211093], 1, 0⟩), (8, ⟨[17293], 1, 0⟩), (10, ⟨[15401, 1453], 1, 0⟩), (16, ⟨[], 7579990718342723909594243943849697, 3136⟩), (18, ⟨[], 227811244689105928218120525955174519, 3264⟩), (20, ⟨[17293], 1, 0⟩), (22, ⟨[], 21169179259842295601898786882680246643293, 3744⟩)], []⟩),
  (643, ⟨32, 5, [(4, ⟨[4216801], 1, 0⟩)], []⟩),
  (1091, ⟨0, 3, [(2, ⟨[1191373], 1, 0⟩)], []⟩),
  (1283, ⟨0, 2, [], []⟩),
  (1667, ⟨0, 2, [], []⟩),
  (1987, ⟨32, 7, [(4, ⟨[15595887414521], 1, 0⟩), (6, ⟨[11467], 1, 0⟩)], [(647, 1984)]⟩),
  (2179, ⟨0, 2, [], []⟩),
  (2243, ⟨0, 2, [], []⟩),
  (10243, ⟨0, 3, [], [(563, 896)]⟩),
  (10627, ⟨0, 4, [], [(191, 1632)]⟩),
  (29251, ⟨0, 3, [], [(19, 1248)]⟩),
  (78787, ⟨0, 1, [], [(1223, 32)]⟩),
  (104707, ⟨0, 1, [], [(467, 64)]⟩),
  (1482307, ⟨0, 1, [], [(1217, 32)]⟩),
  (3044803, ⟨0, 4, [], [(19, 2432)]⟩),
  (3482179, ⟨0, 4, [], [(2053, 2752)]⟩),
  (21472771, ⟨0, 1, [], [(523, 448)]⟩),
  (45869891, ⟨0, 2, [], [(379, 1088)]⟩),
  (58735811, ⟨0, 1, [], [(1301, 640)]⟩),
  (745603139, ⟨32, 4, [(2, ⟨[17933033601040531], 1, 0⟩)], [(137, 3008)]⟩),
  (17615988547, ⟨0, 2, [], [(41, 1216)]⟩),
  (802198966531, ⟨0, 1, [], [(113, 1024)]⟩),
  (1812169199976451, ⟨0, 1, [], [(349, 768)]⟩),
  (1132476710598889987, ⟨0, 1, [], [(269, 224)]⟩),
  (13627953404099290499, ⟨0, 2, [], [(139, 3712)]⟩),
  (2346320474383711003267, ⟨0, 2, [], [(137, 2848)]⟩),
  (62808687065057200355608963, ⟨0, 1, [], [(257, 160)]⟩)]

private def bucket4 : List (ℕ × Row) := []

private def bucket5 : List (ℕ × Row) := [(197, ⟨0, 21, [(2, ⟨[2053], 1, 0⟩), (4, ⟨[2311, 661, 991], 1, 0⟩), (8, ⟨[2053], 1, 0⟩), (10, ⟨[24674378796673], 1, 0⟩), (12, ⟨[], 3434036198152417405310170981, 2560⟩), (14, ⟨[2053], 1, 0⟩), (16, ⟨[9685006281551157807362016979], 1, 0⟩), (18, ⟨[], 1050918067319996757153479109431053593137, 3616⟩)], [(262321, 704)]⟩),
  (389, ⟨32, 8, [(4, ⟨[126631], 1, 0⟩), (6, ⟨[148933], 1, 0⟩)], []⟩),
  (709, ⟨0, 15, [(4, ⟨[222841], 1, 0⟩), (6, ⟨[8407757, 351837221], 1, 0⟩), (10, ⟨[32142180034067960734115528951], 1, 0⟩), (12, ⟨[], 16157263201705316569785928208618341, 3168⟩)], [(227, 3168)]⟩),
  (773, ⟨32, 4, [(2, ⟨[598303], 1, 0⟩)], []⟩),
  (1093, ⟨0, 4, [], [(941, 256)]⟩),
  (1669, ⟨0, 2, [], []⟩),
  (1733, ⟨0, 2, [], []⟩),
  (1861, ⟨0, 2, [], []⟩),
  (2053, ⟨0, 14, [(4, ⟨[2398471], 1, 0⟩), (6, ⟨[3482179], 1, 0⟩), (10, ⟨[], 18508517525380638151201411, 2336⟩), (12, ⟨[], 5608916637762804392160121986403692383461, 3680⟩)], [(197, 4448)]⟩),
  (2309, ⟨0, 2, [], []⟩),
  (3461, ⟨0, 2, [], [(3019, 352)]⟩),
  (148933, ⟨0, 1, [], [(389, 480)]⟩),
  (1353733, ⟨0, 1, [], [(1163, 64)]⟩),
  (43435141, ⟨0, 3, [], [(269, 2048)]⟩),
  (1394714501, ⟨32, 4, [(2, ⟨[421], 1, 0⟩)], [(193, 3360)]⟩),
  (120547934639675608922684101, ⟨0, 2, [], [(149, 2816)]⟩)]

private def bucket6 : List (ℕ × Row) := []

private def bucket7 : List (ℕ × Row) := [(71, ⟨7392, 23, [(2, ⟨[5113], 1, 0⟩), (8, ⟨[5113], 1, 0⟩), (10, ⟨[143554218709131407], 1, 0⟩), (12, ⟨[], 16644106779792822721873, 2048⟩), (16, ⟨[], 1769685071205156724258530383, 2528⟩), (18, ⟨[], 2132114804102901616229953146908089, 3072⟩), (22, ⟨[], 24527216503956734742426433686815072137, 3456⟩)], []⟩),
  (199, ⟨64, 19, [(4, ⟨[22199431], 1, 0⟩), (6, ⟨[11552213, 883], 1, 0⟩), (10, ⟨[], 8898687692644312818091, 2016⟩), (12, ⟨[], 3876366244480481751001438801, 2560⟩), (16, ⟨[], 6079069502027441361285577335138558401, 3392⟩), (18, ⟨[], 574551864796631755007804649281198212979, 3584⟩)], [(313, 64), (4271, 256)]⟩),
  (263, ⟨0, 13, [(4, ⟨[4802611441], 1, 0⟩), (6, ⟨[192750517], 1, 0⟩), (10, ⟨[3124914562747294549], 1, 0⟩), (12, ⟨[], 162380835016318135643005373, 2432⟩)], []⟩),
  (647, ⟨32, 9, [(2, ⟨[1987], 1, 0⟩), (4, ⟨[15954977651], 1, 0⟩), (6, ⟨[73467869634582697], 1, 0⟩), (8, ⟨[1987], 1, 0⟩)], [(43, 1312)]⟩),
  (839, ⟨0, 4, [(2, ⟨[704761], 1, 0⟩)], []⟩),
  (967, ⟨32, 4, [], [(97, 128), (431, 192), (1109, 96)]⟩),
  (1031, ⟨0, 3, [], []⟩),
  (1223, ⟨0, 3, [(2, ⟨[78787], 1, 0⟩)], []⟩),
  (1543, ⟨0, 2, [], []⟩),
  (1607, ⟨0, 2, [], []⟩),
  (2311, ⟨32, 10, [], [(197, 3232)]⟩),
  (3911, ⟨0, 2, [], [(29, 544)]⟩),
  (4231, ⟨0, 3, [], [(262321, 768)]⟩),
  (4999, ⟨32, 4, [], [(227, 1408)]⟩),
  (8647, ⟨0, 1, [], [(17293, 64)]⟩),
  (20359, ⟨32, 4, [], [(97, 1792)]⟩),
  (45319, ⟨32, 7, [(4, ⟨[27935336611728311], 1, 0⟩)], [(11, 3328)]⟩),
  (67271, ⟨0, 6, [], [(1783, 2656)]⟩),
  (75527, ⟨0, 4, [], [(83, 2048)]⟩),
  (257351, ⟨0, 2, [], [(383, 1088)]⟩),
  (263047, ⟨0, 1, [], [(401, 416)]⟩),
  (492103, ⟨0, 5, [(4, ⟨[], 58644182018092057118321, 2112⟩)], [(701, 2432)]⟩),
  (2398471, ⟨0, 6, [], [(2053, 3456)]⟩),
  (22199431, ⟨0, 5, [], [(199, 3520)]⟩),
  (251101831, ⟨0, 4, [], [(229, 2912)]⟩),
  (713406215047, ⟨0, 1, [], [(419, 320)]⟩),
  (10768274427527, ⟨0, 2, [], [(5113, 1824)]⟩),
  (178250690949465223, ⟨0, 3, [], [(53, 4384)]⟩),
  (228025037356421836807, ⟨0, 1, [], [(15100497917, 1504)]⟩)]

private def bucket8 : List (ℕ × Row) := []

private def bucket9 : List (ℕ × Row) := [(73, ⟨7040, 23, [(4, ⟨[28792661], 1, 0⟩), (6, ⟨[153436090543], 1, 0⟩), (10, ⟨[461561], 1, 0⟩), (12, ⟨[], 23220132047135956749181, 2080⟩), (16, ⟨[], 4813218291433505544005977993, 2560⟩), (18, ⟨[], 3514000717681733693029076371283563, 3104⟩), (22, ⟨[], 99791439254898834712459730799116101807103, 3808⟩)], []⟩),
  (137, ⟨1024, 23, [(4, ⟨[319411], 1, 0⟩), (6, ⟨[745603139, 8933], 1, 0⟩), (10, ⟨[2346320474383711003267], 1, 0⟩), (12, ⟨[], 44038088983707871820318461, 2368⟩), (16, ⟨[8859813646194068340402291825431], 1, 0⟩), (18, ⟨[], 291173513911804236660449587340421782827, 3552⟩), (22, ⟨[], 74274623263518725293909712384249177000468947, 4064⟩)], []⟩),
  (457, ⟨0, 7, [(4, ⟨[43713558101], 1, 0⟩), (6, ⟨[1590233913227], 1, 0⟩)], []⟩),
  (521, ⟨0, 6, [(2, ⟨[283], 1, 0⟩)], []⟩),
  (1033, ⟨0, 3, [], []⟩),
  (1097, ⟨32, 3, [(2, ⟨[1204507], 1, 0⟩)], []⟩),
  (1289, ⟨32, 2, [], [(79, 32)]⟩),
  (1481, ⟨0, 2, [], []⟩),
  (1609, ⟨0, 2, [], []⟩),
  (1801, ⟨0, 2, [], []⟩),
  (1993, ⟨0, 2, [], []⟩),
  (5897, ⟨32, 2, [], [(227, 672)]⟩),
  (14281, ⟨0, 3, [], [(727, 832)]⟩),
  (35401, ⟨0, 1, [], [(587, 224)]⟩),
  (44041, ⟨0, 2, [], [(409, 928)]⟩),
  (379721, ⟨0, 2, [], [(223, 1184)]⟩),
  (1793161, ⟨0, 5, [], [(157, 3040)]⟩),
  (19587401, ⟨0, 2, [], [(727, 1536)]⟩),
  (606819449156338057, ⟨0, 2, [], [(778986167, 3232)]⟩),
  (1050148826719336195721, ⟨0, 2, [], [(173, 2304)]⟩)]

private def bucket10 : List (ℕ × Row) := []

private def bucket11 : List (ℕ × Row) := [(11, ⟨75232, 36, [(6, ⟨[45319], 1, 0⟩), (10, ⟨[1806113, 15797], 1, 0⟩), (12, ⟨[3158528101], 1, 0⟩), (16, ⟨[50544702849929377], 1, 0⟩), (18, ⟨[6115909044841454629], 1, 0⟩), (22, ⟨[3740221981231], 1, 0⟩), (28, ⟨[303309617049998388989376043], 1, 0⟩), (30, ⟨[], 19194342495775048050414684129181, 2880⟩)], []⟩),
  (139, ⟨64, 27, [(4, ⟨[9170881], 1, 0⟩), (6, ⟨[87683177, 2857], 1, 0⟩), (10, ⟨[13627953404099290499], 1, 0⟩), (12, ⟨[6449], 8124954544332435409289, 2016⟩), (16, ⟨[], 19560165178137036206087495923461281, 3168⟩), (18, ⟨[], 901961697868223571689299543525526039, 3328⟩), (22, ⟨[], 6133854690300195978932877329503506178292181307, 4256⟩), (24, ⟨[9170881], 1, 0⟩)], []⟩),
  (331, ⟨32, 21, [(6, ⟨[2180921, 604842197], 1, 0⟩), (10, ⟨[703207451121161180833], 1, 0⟩), (12, ⟨[], 32732118109864405795854003701, 2624⟩), (16, ⟨[], 67830275161005444367425472761751089371, 3488⟩), (18, ⟨[], 2281486702512879669534227181923814808490872549, 4192⟩)], [(4271, 2912)]⟩),
  (523, ⟨0, 6, [(4, ⟨[21472771], 1, 0⟩)], []⟩),
  (587, ⟨32, 5, [(2, ⟨[631], 1, 0⟩), (4, ⟨[35401], 1, 0⟩)], []⟩),
  (907, ⟨0, 3, [], []⟩),
  (971, ⟨0, 3, [], []⟩),
  (1163, ⟨0, 3, [(2, ⟨[1353733], 1, 0⟩)], []⟩),
  (1291, ⟨0, 3, [], [(1063, 32)]⟩),
  (1483, ⟨0, 2, [], []⟩),
  (1867, ⟨0, 2, [], []⟩),
  (1931, ⟨0, 2, [], []⟩),
  (2251, ⟨0, 2, [], []⟩),
  (2699, ⟨32, 4, [], [(43, 1152)]⟩),
  (3019, ⟨32, 10, [(4, ⟨[2551, 3461], 1, 0⟩), (6, ⟨[11257], 1, 0⟩)], [(239, 3424)]⟩),
  (7883, ⟨0, 1, [], [(439, 224)]⟩),
  (8011, ⟨32, 10, [(6, ⟨[], 709205509254418541, 1632⟩)], [(89, 4032)]⟩),
  (11467, ⟨0, 1, [], [(1987, 288)]⟩),
  (13003, ⟨32, 4, [], [(83, 1696)]⟩),
  (88523, ⟨32, 2, [], [(691, 1056)]⟩),
  (735307, ⟨0, 1, [], [(857, 352)]⟩),
  (7908811, ⟨0, 4, [], [(31, 2432)]⟩),
  (95483851, ⟨0, 4, [], [(233, 2560)]⟩),
  (215227848907, ⟨0, 2, [], [(229, 2400)]⟩),
  (1590233913227, ⟨0, 1, [], [(457, 128)]⟩)]

private def bucket12 : List (ℕ × Row) := []

private def bucket13 : List (ℕ × Row) := [(269, ⟨32, 12, [(4, ⟨[43435141], 1, 0⟩), (6, ⟨[25229], 1, 0⟩), (10, ⟨[859, 1132476710598889987], 1, 0⟩)], []⟩),
  (397, ⟨0, 8, [(4, ⟨[24903325661], 1, 0⟩), (6, ⟨[1149457], 1, 0⟩)], []⟩),
  (461, ⟨32, 7, [(2, ⟨[571], 1, 0⟩), (6, ⟨[9619414659135667], 1, 0⟩)], []⟩),
  (653, ⟨32, 5, [(4, ⟨[534027881], 1, 0⟩)], []⟩),
  (1229, ⟨0, 3, [], []⟩),
  (1549, ⟨0, 2, [], []⟩),
  (1613, ⟨0, 2, [], []⟩),
  (1741, ⟨0, 2, [], []⟩),
  (1933, ⟨0, 2, [], []⟩),
  (1997, ⟨0, 2, [], []⟩),
  (5581, ⟨0, 15, [(1, ⟨[2791], 1, 0⟩), (6, ⟨[30223862073379814571187], 1, 0⟩), (10, ⟨[], 29322301079715516700458494403797892911, 3456⟩), (12, ⟨[], 6023215009534896223606007151546520223941, 3680⟩)], [(53, 5504)]⟩),
  (17293, ⟨64, 12, [(4, ⟨[232611722621, 384481], 1, 0⟩), (6, ⟨[], 26745280894946221262915443, 2336⟩), (10, ⟨[], 217438200001868983714525970991485987709613, 3840⟩)], [(131, 5024)]⟩),
  (25229, ⟨0, 4, [], [(269, 1536)]⟩),
  (27277, ⟨0, 4, [], [(1214826131, 1440)]⟩),
  (522061, ⟨0, 6, [], [(67, 3200)]⟩),
  (1191373, ⟨0, 1, [], [(1091, 128)]⟩),
  (5336717, ⟨32, 6, [(4, ⟨[811141785630879065603160541], 1, 0⟩)], [(23, 4064)]⟩),
  (8407757, ⟨0, 2, [], [(709, 1472)]⟩),
  (48063373, ⟨0, 1, [], [(409, 384)]⟩),
  (81042426245204504653, ⟨0, 2, [], [(149, 3296)]⟩),
  (4532707776990342372167053, ⟨0, 1, [], [(1471, 384)]⟩)]

private def bucket14 : List (ℕ × Row) := []

private def bucket15 : List (ℕ × Row) := [(79, ⟨4736, 30, [(4, ⟨[39449441], 1, 0⟩), (6, ⟨[2017, 337], 1, 0⟩), (10, ⟨[1750258119644519], 1, 0⟩), (16, ⟨[], 22632301735946234172923888087, 2624⟩), (18, ⟨[], 14548564098806166089741452511749681, 3168⟩), (22, ⟨[], 86739285180191668834361372170565364637, 3520⟩), (24, ⟨[39449441], 1, 0⟩), (28, ⟨[], 2334742737174407352974986322641252085177672950050259, 4768⟩)], []⟩),
  (271, ⟨0, 12, [(6, ⟨[9170197], 1, 0⟩), (10, ⟨[], 1047564066355114845263, 1952⟩)], []⟩),
  (463, ⟨0, 7, [(4, ⟨[52274161], 1, 0⟩)], []⟩),
  (719, ⟨32, 4, [(2, ⟨[1063], 1, 0⟩)], []⟩),
  (911, ⟨0, 16, [(2, ⟨[830833], 1, 0⟩), (8, ⟨[830833], 1, 0⟩), (10, ⟨[], 5882825302415039208094793083, 2560⟩)], [(19, 4064)]⟩),
  (1039, ⟨0, 3, [], []⟩),
  (1103, ⟨0, 3, [], []⟩),
  (1231, ⟨0, 3, [], []⟩),
  (1423, ⟨0, 2, [], []⟩),
  (1487, ⟨0, 2, [], []⟩),
  (1871, ⟨0, 2, [], []⟩),
  (1999, ⟨0, 2, [], []⟩),
  (2063, ⟨0, 2, [], []⟩),
  (189967, ⟨0, 4, [], [(131, 2240)]⟩),
  (510031, ⟨0, 3, [], [(349, 1312)]⟩),
  (3144079, ⟨0, 4, [], [(173, 2752)]⟩),
  (55918991, ⟨0, 1, [], [(499, 512)]⟩),
  (947963087, ⟨0, 1, [], [(227, 768)]⟩),
  (4338835663, ⟨0, 4, [], [(181, 3968)]⟩),
  (143554218709131407, ⟨0, 2, [], [(71, 2464)]⟩)]

private def bucket16 : List (ℕ × Row) := []

private def bucket17 : List (ℕ × Row) := [(17, ⟨48448, 15, [(2, ⟨[307], 1, 0⟩), (4, ⟨[88741], 1, 0⟩), (6, ⟨[25646167], 1, 0⟩), (8, ⟨[307], 1, 0⟩), (10, ⟨[2141993519227], 1, 0⟩), (12, ⟨[2919196853], 1, 0⟩), (14, ⟨[307], 1, 0⟩)], []⟩),
  (337, ⟨32, 10, [(4, ⟨[12936304421], 1, 0⟩)], [(79, 160)]⟩),
  (401, ⟨0, 8, [(6, ⟨[263047], 1, 0⟩)], []⟩),
  (593, ⟨32, 5, [(2, ⟨[2161], 1, 0⟩), (4, ⟨[56277101], 1, 0⟩)], []⟩),
  (977, ⟨0, 3, [], []⟩),
  (1297, ⟨0, 2, [], []⟩),
  (1361, ⟨0, 2, [], []⟩),
  (1489, ⟨0, 2, [], []⟩),
  (1553, ⟨0, 2, [], []⟩),
  (1873, ⟨0, 2, [], []⟩),
  (2129, ⟨32, 3, [(2, ⟨[4534771], 1, 0⟩)], [(23, 352)]⟩),
  (4177, ⟨0, 3, [], [(5279, 640)]⟩),
  (183569, ⟨0, 3, [], [(191, 1280)]⟩),
  (212561, ⟨0, 1, [], [(619, 160)]⟩),
  (292561, ⟨0, 8, [(6, ⟨[], 688306226466406670842286517497, 2752⟩)], [(23, 4352)]⟩),
  (628561, ⟨0, 3, [], [(93853931, 1696)]⟩),
  (1149457, ⟨0, 1, [], [(397, 448)]⟩),
  (13080080081, ⟨0, 3, [], [(5113, 2624)]⟩),
  (37226181521, ⟨0, 1, [], [(439, 768)]⟩),
  (64141071121, ⟨0, 1, [], [(503, 512)]⟩),
  (219857721169, ⟨0, 2, [], [(11552213, 1216)]⟩),
  (1855860368209, ⟨0, 3, [], [(37, 3040)]⟩),
  (8224356155341457, ⟨0, 2, [], [(97, 2400)]⟩),
  (52198426022458982993, ⟨0, 2, [], [(181, 3008)]⟩),
  (62065212901958868055012327674641, ⟨0, 1, [], [(97, 3360)]⟩)]

private def bucket18 : List (ℕ × Row) := []

private def bucket19 : List (ℕ × Row) := [(19, ⟨40352, 34, [(4, ⟨[911], 1, 0⟩), (6, ⟨[70841], 1, 0⟩), (10, ⟨[104281, 62060021], 1, 0⟩), (12, ⟨[133338869, 29251], 1, 0⟩), (16, ⟨[3044803], 1, 0⟩), (18, ⟨[109912203092239643840221], 1, 0⟩), (22, ⟨[], 22032686660724825185699, 2048⟩), (24, ⟨[911], 1, 0⟩), (28, ⟨[], 49020077085866095408697255245043, 2944⟩), (30, ⟨[], 243270318891483838103593381595151809701, 3552⟩)], []⟩),
  (83, ⟨3584, 32, [(2, ⟨[367], 1, 0⟩), (4, ⟨[48037081], 1, 0⟩), (6, ⟨[11411291417], 1, 0⟩), (8, ⟨[367], 1, 0⟩), (10, ⟨[75527, 13003, 15991874273], 1, 0⟩), (12, ⟨[1423319, 43580447], 1, 0⟩), (14, ⟨[367], 1, 0⟩), (16, ⟨[8161], 1221859590609954454331, 1952⟩), (18, ⟨[6689], 443158482123528695131558369, 2464⟩), (20, ⟨[367], 1, 0⟩), (22, ⟨[], 35717776412461579780294661897628959210459, 3744⟩), (24, ⟨[48037081], 1, 0⟩), (26, ⟨[367], 1, 0⟩), (28, ⟨[], 548846408341430561173644534233476209064433838750797161, 4992⟩), (30, ⟨[], 12157565617569502044775682303326101621366188794708172483, 5120⟩)], []⟩),
  (211, ⟨0, 16, [(10, ⟨[2069, 3693170746409441903], 1, 0⟩), (12, ⟨[], 59728461534428847978185603, 2368⟩)], []⟩),
  (467, ⟨32, 7, [(2, ⟨[11503], 1, 0⟩), (4, ⟨[3409261], 1, 0⟩), (6, ⟨[104707], 1, 0⟩)], []⟩),
  (659, ⟨0, 5, [(4, ⟨[993821], 1, 0⟩)], []⟩),
  (787, ⟨0, 4, [], []⟩),
  (1171, ⟨0, 3, [], []⟩),
  (1427, ⟨0, 2, [], []⟩),
  (1619, ⟨0, 2, [], []⟩),
  (1747, ⟨0, 2, [], []⟩),
  (1811, ⟨0, 2, [], []⟩),
  (2003, ⟨0, 2, [], []⟩),
  (2131, ⟨0, 2, [], []⟩),
  (4051, ⟨0, 2, [], [(797, 416)]⟩),
  (4691, ⟨0, 3, [(2, ⟨[2203], 1, 0⟩)], [(59, 704)]⟩),
  (6163, ⟨0, 1, [], [(39449441, 160)]⟩),
  (193811, ⟨0, 1, [], [(677, 32)]⟩),
  (627091, ⟨32, 7, [(6, ⟨[2096940470909067558575566985954393], 1, 0⟩)], [(107, 3808)]⟩),
  (6038099, ⟨0, 7, [(4, ⟨[], 40097912790644244031, 1792⟩), (6, ⟨[], 229677785935338392195790262700798641591, 3552⟩)], [(43, 4512)]⟩),
  (130298323, ⟨0, 1, [], [(277, 672)]⟩),
  (1214826131, ⟨0, 4, [(2, ⟨[27277], 1, 0⟩)], [(107, 3360)]⟩),
  (2157039208787, ⟨0, 2, [], [(283, 2400)]⟩),
  (17933033601040531, ⟨0, 1, [], [(745603139, 1120)]⟩),
  (548604002128702866067, ⟨0, 1, [], [(2861, 96)]⟩),
  (9685006281551157807362016979, ⟨0, 1, [], [(197, 1056)]⟩)]

private def bucket20 : List (ℕ × Row) := []

private def bucket21 : List (ℕ × Row) := [(149, ⟨32, 25, [(4, ⟨[691, 2861], 1, 0⟩), (6, ⟨[11016462577051], 1, 0⟩), (10, ⟨[81042426245204504653], 1, 0⟩), (12, ⟨[120547934639675608922684101], 1, 0⟩), (16, ⟨[59416196556663663338167408436938801], 1, 0⟩), (18, ⟨[], 642522639919381388100659831811241267, 3328⟩), (22, ⟨[], 13833261925446870758906494404386428658340416933, 4288⟩), (24, ⟨[691], 1, 0⟩)], []⟩),
  (277, ⟨0, 13, [(4, ⟨[5908670381], 1, 0⟩), (6, ⟨[119981, 130298323], 1, 0⟩), (10, ⟨[], 39837637452925553691341, 2080⟩), (12, ⟨[654310030787252914425733357], 1, 0⟩)], [(4271, 288)]⟩),
  (661, ⟨32, 6, [], [(197, 544)]⟩),
  (853, ⟨0, 4, [], []⟩),
  (1109, ⟨32, 3, [(2, ⟨[967], 1, 0⟩)], []⟩),
  (1237, ⟨0, 3, [], []⟩),
  (1301, ⟨0, 8, [(2, ⟨[997, 1699], 1, 0⟩), (6, ⟨[58735811], 1, 0⟩)], [(163, 1984)]⟩),
  (1429, ⟨0, 2, [], []⟩),
  (1493, ⟨0, 2, [], []⟩),
  (1621, ⟨32, 6, [], [(307, 1536)]⟩),
  (1877, ⟨0, 2, [], []⟩),
  (2069, ⟨32, 4, [], [(211, 1024)]⟩),
  (3541, ⟨0, 8, [(6, ⟨[], 1971869752912886480347, 1952⟩)], [(59, 2592)]⟩),
  (6037, ⟨0, 3, [], [(509, 1056)]⟩),
  (6101, ⟨0, 6, [], [(1723, 2272)]⟩),
  (14869, ⟨0, 1, [], [(479, 32)]⟩),
  (128341, ⟨0, 2, [], [(70841, 864)]⟩),
  (211093, ⟨0, 4, [], [(131, 1888)]⟩),
  (684757, ⟨0, 1, [], [(827, 384)]⟩),
  (1768661, ⟨0, 2, [], [(433, 800)]⟩),
  (9170197, ⟨0, 3, [], [(271, 1536)]⟩),
  (11552213, ⟨32, 4, [(2, ⟨[219857721169], 1, 0⟩)], [(199, 2720)]⟩),
  (28792661, ⟨0, 5, [], [(73, 3680)]⟩),
  (604842197, ⟨0, 2, [], [(331, 1856)]⟩),
  (2229158741, ⟨0, 1, [], [(607, 192)]⟩),
  (43713558101, ⟨0, 1, [], [(457, 704)]⟩),
  (145159381141, ⟨0, 1, [], [(617, 160)]⟩),
  (1208179545301, ⟨0, 3, [], [(193, 2848)]⟩),
  (3124914562747294549, ⟨0, 1, [], [(263, 608)]⟩),
  (63371133947133537493, ⟨0, 2, [], [(7960598843, 3328)]⟩)]

private def bucket22 : List (ℕ × Row) := []

private def bucket23 : List (ℕ × Row) := [(23, ⟨32032, 34, [(4, ⟨[292561], 1, 0⟩), (6, ⟨[5336717], 1, 0⟩), (10, ⟨[3937230404603], 1, 0⟩), (12, ⟨[480393499], 1, 0⟩), (16, ⟨[62246266355102810647], 1, 0⟩), (18, ⟨[2129], 1593054163875287385497, 1952⟩), (22, ⟨[], 1597216194112486480522357, 2240⟩), (24, ⟨[292561], 1, 0⟩), (28, ⟨[], 346361707161442899450733625059757, 3008⟩), (30, ⟨[], 74325910099840061343679988572167405743833, 3776⟩)], []⟩),
  (151, ⟨32, 30, [(6, ⟨[7960598843, 1499], 1, 0⟩), (10, ⟨[18145704541823], 1, 0⟩), (12, ⟨[141451988078598368963321713], 1, 0⟩), (16, ⟨[], 73538851834886948286116255722820417, 3232⟩), (18, ⟨[], 551384202790942883219906855223948809, 3296⟩), (22, ⟨[], 159764764739136995908858213297392839887603, 3808⟩), (28, ⟨[], 10333327940128053377465393536117755205850522803739374960650929, 5664⟩)], [(59, 1440)]⟩),
  (599, ⟨32, 5, [(4, ⟨[2221], 1, 0⟩)], []⟩),
  (727, ⟨0, 12, [(4, ⟨[19587401, 14281], 1, 0⟩), (6, ⟨[19481464031], 1, 0⟩), (10, ⟨[], 3754474972017656226859415227, 2560⟩)], [(281, 2432)]⟩),
  (919, ⟨0, 3, [], []⟩),
  (983, ⟨0, 3, [(2, ⟨[9391], 1, 0⟩)], []⟩),
  (1303, ⟨0, 4, [], [(359, 672)]⟩),
  (1367, ⟨0, 2, [], []⟩),
  (1559, ⟨0, 2, [], []⟩),
  (1879, ⟨0, 2, [], []⟩),
  (12503, ⟨0, 2, [], [(157, 800)]⟩),
  (30103, ⟨32, 9, [(4, ⟨[4651], 1, 0⟩), (6, ⟨[], 242624280173460781009, 1888⟩)], [(173, 4224)]⟩),
  (1423319, ⟨32, 4, [], [(83, 2624)]⟩),
  (2922391, ⟨0, 1, [], [(1709, 608)]⟩),
  (25646167, ⟨0, 2, [], [(17, 1184)]⟩),
  (208097431, ⟨0, 1, [], [(547, 352)]⟩),
  (6114099671, ⟨0, 1, [], [(509, 480)]⟩),
  (1274564409623, ⟨32, 3, [(2, ⟨[332144352187], 1, 0⟩)], [(307, 2848)]⟩),
  (62246266355102810647, ⟨0, 2, [], [(23, 2592)]⟩),
  (26550464126812634441687, ⟨0, 1, [], [(239, 1376)]⟩),
  (398341412240537151131351, ⟨0, 1, [], [(229, 1408)]⟩),
  (8859813646194068340402291825431, ⟨0, 1, [], [(137, 1472)]⟩)]

private def bucket24 : List (ℕ × Row) := []

private def bucket25 : List (ℕ × Row) := [(89, ⟨4960, 22, [(2, ⟨[8011], 1, 0⟩), (4, ⟨[701, 691], 1, 0⟩), (6, ⟨[502628805631], 1, 0⟩), (8, ⟨[8011], 1, 0⟩), (10, ⟨[16912503169], 1, 0⟩), (12, ⟨[29785404613009501], 1, 0⟩), (14, ⟨[8011], 1, 0⟩), (16, ⟨[], 38319879329876787695150038009, 2656⟩), (18, ⟨[], 124144491546329200451312931487339291, 3264⟩), (20, ⟨[8011], 1, 0⟩)], []⟩),
  (281, ⟨32, 12, [(2, ⟨[727], 1, 0⟩), (8, ⟨[727], 1, 0⟩), (10, ⟨[], 3080431016586387089431411, 2272⟩)], []⟩),
  (409, ⟨0, 8, [(4, ⟨[44041], 1, 0⟩), (6, ⟨[48063373], 1, 0⟩)], []⟩),
  (601, ⟨0, 5, [], []⟩),
  (857, ⟨0, 4, [(2, ⟨[735307], 1, 0⟩)], []⟩),
  (1049, ⟨0, 3, [], []⟩),
  (1433, ⟨0, 2, [], []⟩),
  (1753, ⟨0, 2, [], []⟩),
  (2137, ⟨0, 2, [], []⟩),
  (3673, ⟨0, 1, [], [(1151, 64)]⟩),
  (28057, ⟨0, 10, [(4, ⟨[26383494491], 1, 0⟩)], [(167, 4512)]⟩),
  (104281, ⟨32, 6, [], [(19, 3200)]⟩),
  (175897, ⟨32, 4, [], [(67, 2240)]⟩),
  (552793, ⟨0, 1, [], [(743, 512)]⟩),
  (6718489, ⟨0, 2, [], [(293, 1280)]⟩),
  (48037081, ⟨0, 8, [(1, ⟨[10037], 1, 0⟩)], [(83, 5728)]⟩),
  (232096537, ⟨0, 2, [], [(311, 1088)]⟩),
  (1706822489, ⟨0, 1, [], [(433, 224)]⟩),
  (11411291417, ⟨32, 5, [(2, ⟨[156841], 1, 0⟩), (4, ⟨[], 37597818199417207659191916514063308391, 3488⟩)], [(83, 5312)]⟩),
  (100648118041, ⟨0, 1, [], [(563, 320)]⟩),
  (32147832919817717593, ⟨0, 1, [], [(1783, 1984)]⟩),
  (1809873235795386729241, ⟨0, 1, [], [(59, 704)]⟩),
  (62779574892815645663533519513, ⟨0, 1, [], [(251, 1696)]⟩),
  (2096940470909067558575566985954393, ⟨0, 1, [], [(627091, 96)]⟩)]

private def bucket26 : List (ℕ × Row) := []

private def bucket27 : List (ℕ × Row) := [(283, ⟨32, 16, [(4, ⟨[5064511], 1, 0⟩), (6, ⟨[2157039208787], 1, 0⟩), (10, ⟨[188686763], 1, 0⟩), (12, ⟨[], 128034808568577646348913, 2144⟩)], [(521, 1024)]⟩),
  (347, ⟨32, 9, [(4, ⟨[46753151], 1, 0⟩), (6, ⟨[44236319], 1, 0⟩)], []⟩),
  (859, ⟨32, 4, [], [(269, 288)]⟩),
  (1051, ⟨0, 9, [], [(307, 1824)]⟩),
  (1307, ⟨0, 2, [], []⟩),
  (1499, ⟨32, 2, [], [(151, 128)]⟩),
  (1627, ⟨0, 2, [], []⟩),
  (2011, ⟨0, 2, [], []⟩),
  (2203, ⟨0, 2, [], [(4691, 128)]⟩),
  (2267, ⟨0, 2, [], []⟩),
  (2843, ⟨0, 3, [], [(1601, 672)]⟩),
  (2971, ⟨0, 6, [], [(87683177, 1696)]⟩),
  (3931, ⟨0, 3, [], [(617, 768)]⟩),
  (148123, ⟨32, 4, [], [(29, 2208)]⟩),
  (412891, ⟨0, 4, [], [(293, 1792)]⟩),
  (1204507, ⟨0, 1, [], [(1097, 96)]⟩),
  (5076443, ⟨32, 2, [], [(223, 1440)]⟩),
  (480393499, ⟨0, 4, [], [(23, 3200)]⟩),
  (26383494491, ⟨0, 3, [], [(28057, 2656)]⟩),
  (11016462577051, ⟨0, 4, [], [(149, 4224)]⟩),
  (576601210794774030777521445754267, ⟨0, 1, [], [(173, 896)]⟩)]

private def bucket28 : List (ℕ × Row) := []

private def bucket29 : List (ℕ × Row) := [(29, ⟨23936, 34, [(4, ⟨[732541], 1, 0⟩), (10, ⟨[18944890940537], 1, 0⟩), (12, ⟨[148123, 4748492087], 1, 0⟩), (16, ⟨[1977917, 3911], 1, 0⟩), (18, ⟨[], 217973615949642553199244631, 2432⟩), (22, ⟨[], 154168597062479134669314941883571, 2976⟩), (24, ⟨[732541], 1, 0⟩), (28, ⟨[], 92721436434980069480310399645413293, 3232⟩), (30, ⟨[], 77122287671734948720232054592456591513307051, 4064⟩)], []⟩),
  (157, ⟨1376, 17, [(4, ⟨[1793161], 1, 0⟩), (6, ⟨[1205476469, 12503], 1, 0⟩), (10, ⟨[], 321910472390668481, 1600⟩), (16, ⟨[], 137141688616858069571325203831551601, 3264⟩)], []⟩),
  (349, ⟨0, 9, [(4, ⟨[510031], 1, 0⟩), (6, ⟨[1812169199976451], 1, 0⟩)], []⟩),
  (541, ⟨0, 6, [], []⟩),
  (733, ⟨0, 4, [], []⟩),
  (797, ⟨32, 4, [(2, ⟨[4051], 1, 0⟩)], []⟩),
  (1117, ⟨0, 3, [], []⟩),
  (1181, ⟨0, 3, [(2, ⟨[1395943], 1, 0⟩)], []⟩),
  (1373, ⟨0, 2, [], []⟩),
  (1693, ⟨0, 4, [], [(1259, 736)]⟩),
  (1949, ⟨0, 2, [], []⟩),
  (2141, ⟨0, 2, [], []⟩),
  (2269, ⟨0, 2, [], []⟩),
  (2333, ⟨32, 4, [], [(1471, 1088)]⟩),
  (5981, ⟨32, 2, [], [(227, 672)]⟩),
  (233437, ⟨0, 6, [(4, ⟨[4113721], 1, 0⟩)], [(367, 3360)]⟩),
  (993821, ⟨0, 1, [], [(659, 64)]⟩),
  (24903325661, ⟨0, 1, [], [(397, 992)]⟩),
  (96427561501, ⟨0, 1, [], [(557, 320)]⟩),
  (251059142817757, ⟨0, 3, [], [(251, 3232)]⟩),
  (29785404613009501, ⟨0, 2, [], [(89, 1984)]⟩),
  (109912203092239643840221, ⟨0, 1, [], [(19, 2176)]⟩),
  (811141785630879065603160541, ⟨0, 1, [], [(5336717, 1184)]⟩)]

private def bucket30 : List (ℕ × Row) := []

private def bucket31 : List (ℕ × Row) := [(31, ⟨21600, 36, [(6, ⟨[917087137], 1, 0⟩), (10, ⟨[150332843], 1, 0⟩), (12, ⟨[7908811, 2426789], 1, 0⟩), (16, ⟨[751670559138758105956097], 1, 0⟩), (18, ⟨[571], 88770666332610762169, 1824⟩), (22, ⟨[], 667110388134976008804624141476513, 3040⟩), (28, ⟨[], 157239352376340524231485994405813969, 3264⟩), (30, ⟨[], 568972471024107865287021434301977158534824481, 4160⟩)], []⟩),
  (223, ⟨0, 15, [(4, ⟨[30431], 1, 0⟩), (6, ⟨[5076443, 1709], 1, 0⟩), (10, ⟨[379721, 3499], 1, 0⟩), (12, ⟨[], 192301713437249830660141039, 2432⟩)], []⟩),
  (479, ⟨32, 6, [(2, ⟨[5347], 1, 0⟩), (4, ⟨[52753304641], 1, 0⟩)], []⟩),
  (607, ⟨0, 5, [(4, ⟨[2229158741], 1, 0⟩)], []⟩),
  (863, ⟨0, 4, [], []⟩),
  (991, ⟨0, 4, [], [(197, 224)]⟩),
  (1439, ⟨0, 2, [], []⟩),
  (1567, ⟨0, 2, [], []⟩),
  (1759, ⟨0, 2, [], []⟩),
  (1823, ⟨0, 2, [], []⟩),
  (1951, ⟨0, 6, [], [(113, 1664)]⟩),
  (2143, ⟨0, 2, [], []⟩),
  (2207, ⟨0, 2, [], []⟩),
  (4831, ⟨0, 6, [], [(37140797, 2112)]⟩),
  (5023, ⟨0, 1, [], [(953, 224)]⟩),
  (5279, ⟨32, 4, [(2, ⟨[4177], 1, 0⟩)], [(67, 1280)]⟩),
  (30431, ⟨0, 6, [], [(223, 2752)]⟩),
  (598303, ⟨0, 1, [], [(773, 448)]⟩),
  (43580447, ⟨0, 2, [], [(83, 1472)]⟩),
  (44236319, ⟨0, 1, [], [(347, 768)]⟩),
  (19481464031, ⟨0, 2, [], [(727, 1760)]⟩),
  (13625956967612438879, ⟨0, 1, [], [(241, 928)]⟩),
  (434995922491317607327, ⟨0, 1, [], [(465900166691, 448)]⟩)]

private def bucket32 : List (ℕ × Row) := []

private def bucket33 : List (ℕ × Row) := [(97, ⟨1920, 32, [(4, ⟨[262321], 1, 0⟩), (6, ⟨[20241187, 967], 1, 0⟩), (10, ⟨[837197335075000483], 1, 0⟩), (12, ⟨[8224356155341457, 20359], 1, 0⟩), (16, ⟨[62065212901958868055012327674641], 1, 0⟩), (18, ⟨[], 27246376531261652103280501613899, 2912⟩), (22, ⟨[], 1099969889942338651814361473424613507172281, 3904⟩), (24, ⟨[262321], 1, 0⟩), (28, ⟨[], 43063473855579661053230277441618438645892773629932925021, 5152⟩), (30, ⟨[], 405184225507149030849843680448187889219205107084038891522687, 5536⟩)], []⟩),
  (353, ⟨0, 9, [(2, ⟨[6577], 1, 0⟩), (4, ⟨[4201], 1, 0⟩), (6, ⟨[1940350890330343], 1, 0⟩), (8, ⟨[6577], 1, 0⟩)], []⟩),
  (673, ⟨32, 11, [(4, ⟨[192811], 1, 0⟩), (10, ⟨[], 41832052827966414311, 1824⟩)], [(1601, 2016)]⟩),
  (929, ⟨32, 3, [(2, ⟨[5503], 1, 0⟩)], []⟩),
  (1249, ⟨0, 3, [], []⟩),
  (1697, ⟨0, 2, [], []⟩),
  (1889, ⟨0, 2, [], []⟩),
  (2017, ⟨0, 14, [(4, ⟨[617341], 1, 0⟩), (10, ⟨[], 4419297420801248089593523, 2272⟩), (12, ⟨[], 34626998914598963804823288893576727791, 3488⟩)], [(79, 4480)]⟩),
  (2081, ⟨0, 2, [], []⟩),
  (2273, ⟨0, 2, [], []⟩),
  (6689, ⟨0, 2, [], [(83, 384)]⟩),
  (8161, ⟨0, 4, [], [(83, 1312)]⟩),
  (30241, ⟨0, 7, [], [(10303, 2912)]⟩),
  (384481, ⟨0, 2, [], [(17293, 864)]⟩),
  (1806113, ⟨32, 4, [(2, ⟨[171686630257], 1, 0⟩)], [(11, 2048)]⟩),
  (2961121, ⟨0, 3, [], [(317, 1568)]⟩),
  (4216801, ⟨0, 1, [], [(643, 96)]⟩),
  (39449441, ⟨32, 7, [(2, ⟨[140521, 6163], 1, 0⟩), (6, ⟨[], 659752293556513666386731532041114454228919, 3872⟩)], [(79, 5056)]⟩),
  (917087137, ⟨0, 6, [(4, ⟨[], 707363113097541065394066657400343621, 3328⟩)], [(31, 4768)]⟩),
  (3276517921, ⟨0, 3, [], [(239, 2912)]⟩),
  (15991874273, ⟨0, 1, [], [(83, 736)]⟩),
  (23971944503021153, ⟨0, 1, [], [(109, 1088)]⟩),
  (50544702849929377, ⟨0, 2, [], [(11, 2208)]⟩),
  (703207451121161180833, ⟨0, 2, [], [(331, 2752)]⟩),
  (298001434996696772340986314384801, ⟨0, 1, [], [(107, 1216)]⟩)]

private def bucket34 : List (ℕ × Row) := []

private def bucket35 : List (ℕ × Row) := [(163, ⟨32, 22, [(4, ⟨[1601, 1301], 1, 0⟩), (6, ⟨[18871143464293], 1, 0⟩), (10, ⟨[579189657172292026411], 1, 0⟩), (12, ⟨[], 353935270032444417543418921, 2464⟩), (16, ⟨[], 1045385229073696091726753742628399, 3040⟩), (18, ⟨[], 6638186796150908519200060724906649994573, 3680⟩)], []⟩),
  (227, ⟨32, 15, [(2, ⟨[709], 1, 0⟩), (4, ⟨[2666986681], 1, 0⟩), (6, ⟨[4999, 947963087], 1, 0⟩), (8, ⟨[709], 1, 0⟩), (10, ⟨[5897, 517243], 1, 0⟩), (12, ⟨[5981], 1, 0⟩), (14, ⟨[709], 1, 0⟩)], []⟩),
  (419, ⟨32, 8, [(4, ⟨[996625831], 1, 0⟩), (6, ⟨[713406215047], 1, 0⟩)], []⟩),
  (547, ⟨32, 6, [(4, ⟨[208097431], 1, 0⟩)], []⟩),
  (739, ⟨0, 4, [], []⟩),
  (1123, ⟨0, 3, [], []⟩),
  (1187, ⟨0, 3, [], []⟩),
  (1571, ⟨0, 2, [], []⟩),
  (1699, ⟨32, 4, [], [(1301, 896)]⟩),
  (2083, ⟨0, 5, [(4, ⟨[28070044711], 1, 0⟩)], [(449, 1280)]⟩),
  (2531, ⟨32, 6, [], [(107, 1856)]⟩),
  (5347, ⟨0, 4, [], [(479, 1152)]⟩),
  (15971, ⟨0, 6, [], [(443, 2272)]⟩),
  (20241187, ⟨32, 7, [(4, ⟨[], 1120844070837654791899961, 2208⟩)], [(97, 5344)]⟩),
  (52379047267, ⟨0, 3, [], [(61, 3136)]⟩),
  (465900166691, ⟨0, 3, [(2, ⟨[434995922491317607327], 1, 0⟩)], [(179, 2912)]⟩),
  (555085255645420259, ⟨0, 3, [], [(113, 5184)]⟩),
  (837197335075000483, ⟨0, 3, [], [(97, 4608)]⟩),
  (3016442826067111579027810742400547, ⟨0, 1, [], [(5113, 256)]⟩)]

private def bucket36 : List (ℕ × Row) := []

private def bucket37 : List (ℕ × Row) := [(37, ⟨18080, 29, [(4, ⟨[4271], 1, 0⟩), (6, ⟨[37140797], 1, 0⟩), (10, ⟨[1855860368209], 1, 0⟩), (12, ⟨[6765811783780036261], 1, 0⟩), (16, ⟨[], 20685514809952653407837, 2048⟩), (18, ⟨[], 17359221971967836881896586927, 2624⟩), (22, ⟨[], 692212272557557726349195515994581, 3040⟩), (24, ⟨[4271], 1, 0⟩), (28, ⟨[], 358254435586854489522308696526647569025677, 3840⟩)], []⟩),
  (101, ⟨3360, 24, [(2, ⟨[10303], 1, 0⟩), (6, ⟨[15100497917], 1, 0⟩), (8, ⟨[10303], 1, 0⟩), (10, ⟨[1876403, 2585122674619], 1, 0⟩), (12, ⟨[60919, 2891083442729], 1, 0⟩), (16, ⟨[], 495524866683236613273561451103, 2752⟩), (18, ⟨[], 170902383709652215219813338051451, 2976⟩), (20, ⟨[10303], 1, 0⟩), (22, ⟨[], 2674814932656234398364682705905741356866709, 3936⟩)], []⟩),
  (229, ⟨0, 16, [(4, ⟨[251101831], 1, 0⟩), (6, ⟨[215227848907], 1, 0⟩), (10, ⟨[398341412240537151131351], 1, 0⟩), (12, ⟨[], 20889421999306008742479178021, 2624⟩)], [(53, 256)]⟩),
  (293, ⟨32, 11, [(2, ⟨[86143], 1, 0⟩), (4, ⟨[412891], 1, 0⟩), (6, ⟨[6718489], 1, 0⟩), (8, ⟨[86143], 1, 0⟩), (10, ⟨[210988204328838971959], 1, 0⟩)], []⟩),
  (421, ⟨0, 13, [(10, ⟨[], 175329003232435390152089111, 2432⟩), (12, ⟨[], 99575709554055482701323787, 2400⟩)], [(1394714501, 1408)]⟩),
  (613, ⟨32, 5, [(4, ⟨[53551], 1, 0⟩)], []⟩),
  (677, ⟨0, 5, [(2, ⟨[459007], 1, 0⟩), (4, ⟨[193811], 1, 0⟩)], []⟩),
  (997, ⟨32, 6, [(4, ⟨[461955121], 1, 0⟩)], [(1301, 1088)]⟩),
  (1061, ⟨0, 3, [], []⟩),
  (1381, ⟨0, 2, [], []⟩),
  (1637, ⟨0, 2, [], []⟩),
  (2213, ⟨0, 2, [], []⟩),
  (8933, ⟨0, 2, [], [(137, 736)]⟩),
  (19301, ⟨0, 9, [(6, ⟨[1782803049176515245950183], 1, 0⟩)], [(167, 4032)]⟩),
  (88741, ⟨0, 3, [], [(17, 1440)]⟩),
  (2426789, ⟨0, 2, [], [(31, 1344)]⟩),
  (77053541, ⟨0, 1, [], [(577, 256)]⟩),
  (351837221, ⟨0, 2, [], [(709, 1056)]⟩),
  (1445413861, ⟨0, 2, [], [(1723, 1632)]⟩),
  (3158528101, ⟨0, 3, [], [(11, 2656)]⟩),
  (11488911589, ⟨0, 2, [], [(233, 2080)]⟩),
  (12936304421, ⟨0, 2, [], [(337, 1536)]⟩),
  (18871143464293, ⟨0, 3, [], [(163, 3712)]⟩),
  (6115909044841454629, ⟨0, 1, [], [(11, 1984)]⟩),
  (6765811783780036261, ⟨0, 2, [], [(37, 2720)]⟩),
  (2664128404134007786366568953129253, ⟨0, 1, [], [(109, 960)]⟩)]

private def bucket38 : List (ℕ × Row) := []

private def bucket39 : List (ℕ × Row) := [(103, ⟨1824, 30, [(4, ⟨[10332211], 1, 0⟩), (6, ⟨[585604027], 1, 0⟩), (10, ⟨[24837228904511], 1, 0⟩), (12, ⟨[313], 4599804903375193615897, 1984⟩), (16, ⟨[], 9531993265696373376448650946993, 2880⟩), (18, ⟨[], 1719123581448138027562643544243028633, 3360⟩), (22, ⟨[], 382096079363662483730835826588152283, 3296⟩), (24, ⟨[10332211], 1, 0⟩), (28, ⟨[], 1493658648664006489393998788649990081056477, 3904⟩)], []⟩),
  (167, ⟨32, 21, [(2, ⟨[28057], 1, 0⟩), (4, ⟨[19301], 1, 0⟩), (6, ⟨[31130721917], 1, 0⟩), (8, ⟨[28057], 1, 0⟩), (10, ⟨[1940599], 1, 0⟩), (12, ⟨[], 473375783427855652553947921, 2464⟩), (14, ⟨[28057], 1, 0⟩), (16, ⟨[], 67575223230561311592283823, 2400⟩), (18, ⟨[], 10268449314768133715916636356439123166297, 3712⟩), (20, ⟨[28057], 1, 0⟩)], []⟩),
  (359, ⟨32, 9, [(4, ⟨[16656709681], 1, 0⟩), (6, ⟨[1303], 1, 0⟩)], []⟩),
  (487, ⟨0, 6, [(4, ⟨[2573621], 1, 0⟩)], []⟩),
  (743, ⟨0, 4, [(2, ⟨[552793], 1, 0⟩)], []⟩),
  (1063, ⟨32, 5, [(4, ⟨[1291], 1, 0⟩)], [(719, 544)]⟩),
  (1319, ⟨0, 2, [], []⟩),
  (1447, ⟨0, 2, [], []⟩),
  (1511, ⟨0, 2, [], []⟩),
  (1831, ⟨0, 2, [], []⟩),
  (2087, ⟨0, 2, [], []⟩),
  (2791, ⟨0, 3, [], [(5581, 704)]⟩),
  (4967, ⟨0, 4, [], [(307, 1248)]⟩),
  (9511, ⟨0, 1, [], [(569, 288)]⟩),
  (126631, ⟨0, 2, [], [(389, 1024)]⟩),
  (1395943, ⟨0, 1, [], [(1181, 64)]⟩),
  (996625831, ⟨0, 1, [], [(419, 864)]⟩),
  (28070044711, ⟨0, 1, [], [(2083, 288)]⟩),
  (1750258119644519, ⟨0, 3, [], [(79, 3840)]⟩),
  (1940350890330343, ⟨0, 1, [], [(353, 736)]⟩),
  (47834644354838156839, ⟨0, 2, [], [(127, 2784)]⟩),
  (1782803049176515245950183, ⟨0, 1, [], [(19301, 1344)]⟩),
  (362759437743508955104646759, ⟨0, 1, [], [(61, 1248)]⟩)]

private def bucket40 : List (ℕ × Row) := []

private def bucket41 : List (ℕ × Row) := [(41, ⟨15392, 30, [(2, ⟨[1723], 1, 0⟩), (6, ⟨[113229229], 1, 0⟩), (8, ⟨[1723], 1, 0⟩), (10, ⟨[4499415031], 1, 0⟩), (12, ⟨[17615988547, 110969, 11831], 1, 0⟩), (16, ⟨[], 65353006687519380705093457, 2400⟩), (18, ⟨[], 8759939737000245511941799, 2304⟩), (20, ⟨[1723], 1, 0⟩), (22, ⟨[], 10919610054116823386575609431067, 2880⟩), (26, ⟨[1723], 1, 0⟩), (28, ⟨[], 71613420061852753096102806653829320929859, 3776⟩)], []⟩),
  (233, ⟨32, 15, [(4, ⟨[95483851], 1, 0⟩), (6, ⟨[11488911589], 1, 0⟩), (10, ⟨[], 20592037022359530080981, 2048⟩), (12, ⟨[], 8906195099362022915492443, 2304⟩)], []⟩),
  (617, ⟨32, 5, [(2, ⟨[3931], 1, 0⟩), (4, ⟨[145159381141], 1, 0⟩)], []⟩),
  (809, ⟨0, 4, [], []⟩),
  (937, ⟨32, 4, [], [(1259, 384)]⟩),
  (1129, ⟨0, 3, [], []⟩),
  (1193, ⟨32, 3, [(2, ⟨[1424443], 1, 0⟩)], []⟩),
  (1321, ⟨0, 2, [], []⟩),
  (2089, ⟨0, 2, [], []⟩),
  (2153, ⟨0, 2, [], []⟩),
  (2281, ⟨0, 2, [], []⟩),
  (2857, ⟨32, 5, [(4, ⟨[2837431], 1, 0⟩)], [(139, 1248)]⟩),
  (4201, ⟨0, 4, [], [(353, 1280)]⟩),
  (15401, ⟨0, 6, [], [(131, 2432)]⟩),
  (140521, ⟨0, 6, [], [(39449441, 3264)]⟩),
  (156841, ⟨0, 6, [], [(11411291417, 3168)]⟩),
  (3500201, ⟨0, 9, [(6, ⟨[], 1838899655129319885229541111772954904207, 3648⟩)], [(43, 5568)]⟩),
  (87683177, ⟨32, 4, [(2, ⟨[2971], 1, 0⟩)], [(139, 3392)]⟩),
  (201261481, ⟨0, 4, [], [(691, 2816)]⟩),
  (534027881, ⟨0, 1, [], [(653, 64)]⟩),
  (2891083442729, ⟨0, 1, [], [(101, 384)]⟩),
  (73467869634582697, ⟨0, 1, [], [(647, 800)]⟩)]

private def bucket42 : List (ℕ × Row) := []

private def bucket43 : List (ℕ × Row) := [(43, ⟨13344, 36, [(4, ⟨[3500201], 1, 0⟩), (10, ⟨[6038099], 1, 0⟩), (12, ⟨[40911050578149780601], 1, 0⟩), (16, ⟨[647], 216177342546567307679383, 2144⟩), (18, ⟨[46399, 2699], 1, 0⟩), (22, ⟨[], 884148445987561332939645066201750893, 3328⟩), (24, ⟨[3500201], 1, 0⟩), (28, ⟨[], 1017855896372638698662525606765955653113, 3616⟩), (30, ⟨[], 1461890523671284075011765886003354761707899297, 4192⟩)], []⟩),
  (107, ⟨3168, 22, [(4, ⟨[627091], 1, 0⟩), (6, ⟨[1214826131], 1, 0⟩), (10, ⟨[2531, 715903], 1, 0⟩), (12, ⟨[], 17354493736051281660371, 2048⟩), (16, ⟨[298001434996696772340986314384801], 1, 0⟩), (18, ⟨[], 1458367844971174212254357, 2240⟩)], []⟩),
  (491, ⟨32, 6, [(2, ⟨[6529], 1, 0⟩)], []⟩),
  (619, ⟨0, 5, [(4, ⟨[212561], 1, 0⟩)], []⟩),
  (683, ⟨32, 4, [], []⟩),
  (811, ⟨0, 4, [], []⟩),
  (1259, ⟨32, 6, [(2, ⟨[1693, 937], 1, 0⟩), (4, ⟨[64012601], 1, 0⟩)], [(113, 1120)]⟩),
  (1451, ⟨0, 2, [], []⟩),
  (1579, ⟨0, 2, [], []⟩),
  (2027, ⟨0, 2, [], []⟩),
  (3499, ⟨0, 1, [], [(223, 64)]⟩),
  (4651, ⟨0, 7, [(6, ⟨[], 10124449621171512510157, 2016⟩)], [(30103, 2336)]⟩),
  (95531, ⟨0, 8, [(6, ⟨[], 1805462172200657056568965897, 2528⟩)], [(173, 3744)]⟩),
  (192811, ⟨0, 4, [], [(673, 2048)]⟩),
  (579883, ⟨0, 1, [], [(761, 480)]⟩),
  (93853931, ⟨32, 4, [(2, ⟨[628561], 1, 0⟩)], [(179, 3392)]⟩),
  (150332843, ⟨32, 5, [(2, ⟨[840241], 1, 0⟩), (4, ⟨[], 510758361936547368035080662373801, 3040⟩)], [(31, 4128)]⟩),
  (188686763, ⟨0, 2, [], [(283, 1344)]⟩),
  (13739597803, ⟨0, 1, [], [(317, 1024)]⟩),
  (601479790507, ⟨0, 1, [], [(398137391, 384)]⟩),
  (805243954219, ⟨0, 1, [], [(59, 1088)]⟩),
  (4242586390571, ⟨0, 2, [], [(61, 2368)]⟩),
  (32528030679467, ⟨0, 3, [(2, ⟨[], 1058072779884378909726083557, 2496⟩)], [(313, 3232)]⟩),
  (61852291453291, ⟨0, 1, [], [(5107, 736)]⟩),
  (579189657172292026411, ⟨0, 2, [], [(163, 2752)]⟩),
  (303309617049998388989376043, ⟨0, 1, [], [(11, 896)]⟩),
  (607127818287731321660577427051, ⟨0, 1, [], [(61, 864)]⟩)]

private def bucket44 : List (ℕ × Row) := []

private def bucket45 : List (ℕ × Row) := [(109, ⟨2816, 23, [(4, ⟨[24061], 1, 0⟩), (6, ⟨[53306107], 1, 0⟩), (10, ⟨[9967, 23971944503021153], 1, 0⟩), (12, ⟨[], 2838707974206810175409941, 2272⟩), (16, ⟨[400706797255068758036954693985521], 1, 0⟩), (18, ⟨[2664128404134007786366568953129253], 1, 0⟩), (22, ⟨[], 17292468164115937822775139251397028589, 3456⟩)], []⟩),
  (173, ⟨160, 20, [(2, ⟨[30103], 1, 0⟩), (4, ⟨[95531], 1, 0⟩), (6, ⟨[3144079, 8576317], 1, 0⟩), (8, ⟨[30103], 1, 0⟩), (10, ⟨[1050148826719336195721], 1, 0⟩), (12, ⟨[], 4604380875173944579871833, 2272⟩), (14, ⟨[30103], 1, 0⟩), (16, ⟨[576601210794774030777521445754267], 1, 0⟩), (18, ⟨[], 12135078677104344006949726606153368979, 3424⟩)], []⟩),
  (557, ⟨32, 6, [(4, ⟨[96427561501], 1, 0⟩)], []⟩),
  (877, ⟨0, 4, [], []⟩),
  (941, ⟨0, 3, [(2, ⟨[1093], 1, 0⟩)], []⟩),
  (1069, ⟨0, 3, [], []⟩),
  (1453, ⟨0, 4, [], [(131, 768)]⟩),
  (1709, ⟨0, 4, [(2, ⟨[2922391], 1, 0⟩)], [(223, 800)]⟩),
  (1901, ⟨0, 2, [], []⟩),
  (2029, ⟨0, 2, [], []⟩),
  (2221, ⟨0, 2, [], [(599, 192)]⟩),
  (2861, ⟨32, 7, [(2, ⟨[430957], 1, 0⟩), (6, ⟨[548604002128702866067], 1, 0⟩)], [(149, 2016)]⟩),
  (4013, ⟨0, 5, [(4, ⟨[23582627392631], 1, 0⟩)], [(53, 1696)]⟩),
  (119981, ⟨32, 2, [], [(277, 1088)]⟩),
  (430957, ⟨0, 3, [], [(2861, 1568)]⟩),
  (3409261, ⟨0, 1, [], [(467, 640)]⟩),
  (56277101, ⟨0, 1, [], [(593, 224)]⟩),
  (113229229, ⟨0, 5, [(4, ⟨[], 14943128090790341631100983283831, 2880⟩)], [(41, 4128)]⟩),
  (5908670381, ⟨0, 3, [], [(277, 2272)]⟩),
  (19408913261, ⟨0, 2, [], [(373, 1152)]⟩),
  (126867415853933, ⟨32, 2, [], [(67, 3008)]⟩),
  (54865148032607481054509, ⟨0, 1, [], [(257, 672)]⟩),
  (654310030787252914425733357, ⟨0, 1, [], [(277, 192)]⟩),
  (751410597400064602523400427092397, ⟨0, 1, [], [(67, 3104)]⟩)]

private def bucket46 : List (ℕ × Row) := []

private def bucket47 : List (ℕ × Row) := [(47, ⟨17536, 2, [], []⟩),
  (239, ⟨0, 16, [(2, ⟨[3019], 1, 0⟩), (4, ⟨[3276517921], 1, 0⟩), (8, ⟨[3019], 1, 0⟩), (10, ⟨[26550464126812634441687], 1, 0⟩), (12, ⟨[], 1505656684590852648797983, 2240⟩), (14, ⟨[3019], 1, 0⟩)], [(367, 416)]⟩),
  (367, ⟨32, 31, [(4, ⟨[5885051], 1, 0⟩), (6, ⟨[92882357, 233437], 1, 0⟩), (10, ⟨[1783], 24928392738061853664119, 2080⟩), (12, ⟨[112954068984392784784168156157], 1, 0⟩), (16, ⟨[239], 454406051013462760838522105594576896399, 3584⟩), (18, ⟨[], 14627635688583596304904549227422284256181294097, 4288⟩), (22, ⟨[], 265361792655217113569180781344050306870668083763495831857, 5248⟩), (24, ⟨[5885051], 1, 0⟩), (28, ⟨[], 131492134527525779887434804052965417280162531909825653333340702499851, 6336⟩), (30, ⟨[], 127863386520469286050296750921165585890430098572539918150756136031275240019, 6880⟩)], [(83, 6112)]⟩),
  (431, ⟨0, 7, [(6, ⟨[967, 1009], 1, 0⟩)], []⟩),
  (751, ⟨0, 5, [], [(6577, 320)]⟩),
  (1327, ⟨0, 2, [], []⟩),
  (1583, ⟨0, 2, [], []⟩),
  (2287, ⟨0, 2, [], []⟩),
  (3823, ⟨0, 4, [], [(24061, 1248)]⟩),
  (4271, ⟨32, 11, [(2, ⟨[331, 277, 199], 1, 0⟩), (8, ⟨[331], 1, 0⟩), (10, ⟨[], 1580041359719490877472554303, 2528⟩)], [(37, 4064)]⟩),
  (9391, ⟨0, 1, [], [(983, 224)]⟩),
  (9967, ⟨32, 4, [], [(109, 1632)]⟩),
  (11503, ⟨0, 3, [], [(467, 1216)]⟩),
  (53551, ⟨0, 1, [], [(613, 160)]⟩),
  (398137391, ⟨0, 3, [(2, ⟨[601479790507], 1, 0⟩)], [(257, 2208)]⟩),
  (3703062191, ⟨0, 1, [], [(449, 736)]⟩),
  (153436090543, ⟨0, 3, [], [(73, 3264)]⟩),
  (3740221981231, ⟨0, 2, [], [(11, 1536)]⟩),
  (1890149702927663, ⟨0, 3, [], [(67, 4672)]⟩),
  (3693170746409441903, ⟨0, 1, [], [(211, 480)]⟩)]

private def bucket48 : List (ℕ × Row) := []

private def bucket49 : List (ℕ × Row) := [(113, ⟨64, 34, [(4, ⟨[59581, 251], 1, 0⟩), (10, ⟨[555085255645420259], 1, 0⟩), (12, ⟨[68147, 1951, 802198966531], 1, 0⟩), (16, ⟨[1259], 566356365970842946503877118579, 2752⟩), (18, ⟨[], 9104841786285852222140180721263281123, 3424⟩), (22, ⟨[], 1484520425576434196455942238665054573307722183, 4192⟩), (24, ⟨[59581], 1, 0⟩), (28, ⟨[], 3090699901812715724400209560241181333420642869189106280381, 5344⟩), (30, ⟨[], 126897578926837836285743652330288245808515076516642116058473, 5472⟩)], []⟩),
  (241, ⟨32, 14, [(6, ⟨[3117376319], 1, 0⟩), (10, ⟨[13625956967612438879], 1, 0⟩), (12, ⟨[], 1698257678577380445298567, 2240⟩)], []⟩),
  (433, ⟨32, 7, [(4, ⟨[1768661], 1, 0⟩), (6, ⟨[1706822489], 1, 0⟩)], []⟩),
  (881, ⟨0, 4, [(2, ⟨[40897], 1, 0⟩)], []⟩),
  (1009, ⟨0, 3, [], [(431, 64)]⟩),
  (1201, ⟨0, 3, [], []⟩),
  (1777, ⟨0, 2, [], []⟩),
  (2161, ⟨0, 4, [], [(593, 800)]⟩),
  (6449, ⟨0, 4, [], [(139, 1216)]⟩),
  (6577, ⟨32, 5, [(4, ⟨[751], 1, 0⟩)], [(353, 1824)]⟩),
  (262321, ⟨64, 11, [(1, ⟨[4231], 1, 0⟩), (6, ⟨[197], 2676575366958813839, 1696⟩), (10, ⟨[], 920352797740949236348338921720525914292584563211, 4448⟩)], [(97, 5888)]⟩),
  (830833, ⟨0, 7, [(4, ⟨[], 1397336797170807890641, 1952⟩), (6, ⟨[], 328914448003502041859441764822572343, 3296⟩)], [(911, 4352)]⟩),
  (840241, ⟨0, 4, [], [(150332843, 2368)]⟩),
  (34770289, ⟨0, 3, [], [(443, 1696)]⟩),
  (52274161, ⟨0, 1, [], [(463, 672)]⟩),
  (461955121, ⟨0, 1, [], [(997, 640)]⟩),
  (2662289521, ⟨0, 2, [], [(193, 1888)]⟩),
  (4802611441, ⟨0, 3, [], [(263, 2144)]⟩),
  (16656709681, ⟨0, 2, [], [(359, 1216)]⟩),
  (171686630257, ⟨0, 1, [], [(1806113, 704)]⟩),
  (141451988078598368963321713, ⟨0, 2, [], [(151, 4160)]⟩),
  (400706797255068758036954693985521, ⟨0, 1, [], [(109, 1408)]⟩),
  (59416196556663663338167408436938801, ⟨0, 1, [], [(149, 1888)]⟩)]

private def bucket50 : List (ℕ × Row) := []

private def bucket51 : List (ℕ × Row) := [(179, ⟨320, 19, [(4, ⟨[93853931], 1, 0⟩), (6, ⟨[465900166691], 1, 0⟩), (10, ⟨[], 1476506973452541937787, 1952⟩), (12, ⟨[], 13773436437177678648842599, 2336⟩), (16, ⟨[], 8614271778343053099690062630693, 2848⟩), (18, ⟨[], 35792133474583554973841412894654212574781, 3744⟩)], []⟩),
  (307, ⟨32, 17, [(4, ⟨[1051, 1621], 1, 0⟩), (6, ⟨[1274564409623], 1, 0⟩), (10, ⟨[], 12135499643725165489, 1760⟩), (12, ⟨[4967], 1, 0⟩), (16, ⟨[], 22053675034602274485575902995876173, 3168⟩)], [(17, 1696)]⟩),
  (499, ⟨32, 6, [(4, ⟨[55918991], 1, 0⟩)], []⟩),
  (563, ⟨0, 6, [(2, ⟨[10243], 1, 0⟩), (4, ⟨[100648118041], 1, 0⟩)], []⟩),
  (691, ⟨32, 19, [(6, ⟨[201261481, 88523], 1, 0⟩), (10, ⟨[], 24854751785966517721989384461, 2624⟩), (12, ⟨[], 11867671737515078848413213281823433, 3168⟩), (16, ⟨[], 6107647843075281563923824418421953565086099, 3968⟩), (18, ⟨[], 1291914609293426832775792841959712034923417907022909, 4736⟩)], [(89, 1792), (149, 2656)]⟩),
  (883, ⟨32, 4, [], [(199, 320)]⟩),
  (947, ⟨0, 3, [], []⟩),
  (1459, ⟨0, 2, [], []⟩),
  (1523, ⟨0, 2, [], []⟩),
  (1907, ⟨0, 2, [], []⟩),
  (2099, ⟨0, 2, [], []⟩),
  (5107, ⟨0, 6, [(4, ⟨[61852291453291], 1, 0⟩)], [(311, 2144)]⟩),
  (68147, ⟨32, 4, [], [(113, 2048)]⟩),
  (319411, ⟨0, 8, [], [(137, 4192)]⟩),
  (1876403, ⟨0, 4, [], [(101, 2656)]⟩),
  (4534771, ⟨0, 1, [], [(2129, 32)]⟩),
  (10332211, ⟨0, 8, [], [(103, 5440)]⟩),
  (160174771, ⟨0, 2, [], [(257, 1696)]⟩),
  (15954977651, ⟨0, 2, [], [(647, 1408)]⟩),
  (9619414659135667, ⟨0, 1, [], [(461, 96)]⟩),
  (30223862073379814571187, ⟨0, 2, [], [(5581, 3264)]⟩)]

private def bucket52 : List (ℕ × Row) := []

private def bucket53 : List (ℕ × Row) := [(53, ⟨9664, 34, [(4, ⟨[5581], 1, 0⟩), (6, ⟨[778986167], 1, 0⟩), (10, ⟨[178250690949465223], 1, 0⟩), (16, ⟨[4013], 121936356626073149, 1568⟩), (18, ⟨[229], 48462152114082501880441639027, 2656⟩), (22, ⟨[], 370555349068349587926562507, 2464⟩), (24, ⟨[5581], 1, 0⟩), (28, ⟨[], 557561594627818128454615555736113703293876861, 4160⟩), (30, ⟨[], 5451909197716512648567801549394409749475252856973123, 4800⟩)], []⟩),
  (181, ⟨32, 23, [(6, ⟨[4338835663], 1, 0⟩), (10, ⟨[52198426022458982993], 1, 0⟩), (12, ⟨[], 1243222805588133145313080453, 2496⟩), (16, ⟨[], 1334330052880007782765169510725896497, 3360⟩), (18, ⟨[], 43713986862401934971169718340891095138399, 3776⟩), (22, ⟨[], 101773284709396412846629241478530447963663365783, 4352⟩)], [(59, 800)]⟩),
  (373, ⟨32, 9, [(4, ⟨[19408913261], 1, 0⟩), (6, ⟨[93115265278967], 1, 0⟩)], []⟩),
  (757, ⟨32, 8, [(4, ⟨[62081], 1, 0⟩)], [(59, 1120)]⟩),
  (821, ⟨0, 4, [], []⟩),
  (1013, ⟨0, 3, [(2, ⟨[14071], 1, 0⟩)], []⟩),
  (1973, ⟨0, 2, [], []⟩),
  (2293, ⟨0, 2, [], []⟩),
  (10037, ⟨0, 2, [], [(48037081, 352)]⟩),
  (15797, ⟨0, 2, [], [(11, 832)]⟩),
  (2573621, ⟨0, 1, [], [(487, 576)]⟩),
  (62060021, ⟨0, 1, [], [(19, 64)]⟩),
  (92882357, ⟨32, 4, [], [(367, 3392)]⟩),
  (133338869, ⟨32, 2, [], [(19, 1728)]⟩),
  (192750517, ⟨0, 2, [], [(263, 1632)]⟩),
  (1205476469, ⟨0, 2, [], [(157, 1760)]⟩),
  (2919196853, ⟨0, 1, [], [(17, 384)]⟩),
  (41284013010997, ⟨0, 2, [], [(571, 1920)]⟩)]

private def bucket54 : List (ℕ × Row) := []

private def bucket55 : List (ℕ × Row) := [(311, ⟨32, 10, [(2, ⟨[5107], 1, 0⟩), (6, ⟨[232096537], 1, 0⟩), (8, ⟨[5107], 1, 0⟩)], []⟩),
  (439, ⟨32, 7, [(4, ⟨[37226181521], 1, 0⟩), (6, ⟨[7883], 1, 0⟩)], []⟩),
  (503, ⟨0, 6, [(4, ⟨[64141071121], 1, 0⟩)], []⟩),
  (631, ⟨0, 8, [], [(587, 832)]⟩),
  (823, ⟨0, 4, [], []⟩),
  (887, ⟨0, 3, [], []⟩),
  (1399, ⟨0, 2, [], []⟩),
  (1783, ⟨32, 12, [(4, ⟨[67271], 1, 0⟩), (6, ⟨[32147832919817717593], 1, 0⟩), (10, ⟨[], 1766453229963965970785097323, 2528⟩)], [(367, 3584)]⟩),
  (1847, ⟨0, 2, [], []⟩),
  (2039, ⟨0, 2, [], []⟩),
  (2551, ⟨32, 6, [], [(3019, 1856)]⟩),
  (3511, ⟨0, 3, [], [(3937230404603, 800)]⟩),
  (11831, ⟨32, 2, [], [(41, 800)]⟩),
  (14071, ⟨0, 1, [], [(1013, 192)]⟩),
  (60919, ⟨0, 4, [], [(101, 2016)]⟩),
  (1940599, ⟨0, 4, [], [(167, 2624)]⟩),
  (2837431, ⟨0, 1, [], [(2857, 64)]⟩),
  (778986167, ⟨0, 6, [(2, ⟨[606819449156338057], 1, 0⟩), (4, ⟨[], 33475440309245235533746923537320531, 3200⟩)], [(53, 5120)]⟩),
  (4499415031, ⟨0, 4, [], [(41, 3424)]⟩),
  (4748492087, ⟨0, 2, [], [(29, 1184)]⟩),
  (23582627392631, ⟨0, 1, [], [(4013, 384)]⟩),
  (93115265278967, ⟨0, 1, [], [(373, 576)]⟩),
  (27935336611728311, ⟨0, 1, [], [(45319, 1344)]⟩),
  (210988204328838971959, ⟨0, 1, [], [(293, 224)]⟩),
  (32142180034067960734115528951, ⟨0, 1, [], [(709, 1312)]⟩)]

private def bucket56 : List (ℕ × Row) := []

private def bucket57 : List (ℕ × Row) := [(313, ⟨32, 18, [(4, ⟨[875335231], 1, 0⟩), (6, ⟨[32528030679467], 1, 0⟩), (10, ⟨[199], 45496715226775242238997, 2080⟩), (16, ⟨[], 8513323650861412285292940499857514436561, 3712⟩)], [(103, 2144)]⟩),
  (569, ⟨32, 5, [(4, ⟨[9511], 1, 0⟩)], []⟩),
  (761, ⟨32, 4, [(2, ⟨[579883], 1, 0⟩)], []⟩),
  (953, ⟨32, 3, [(2, ⟨[5023], 1, 0⟩)], []⟩),
  (1657, ⟨0, 2, [], []⟩),
  (1721, ⟨0, 2, [], []⟩),
  (1913, ⟨0, 2, [], []⟩),
  (2297, ⟨0, 2, [], []⟩),
  (5113, ⟨32, 11, [(4, ⟨[13080080081], 1, 0⟩), (6, ⟨[10768274427527], 1, 0⟩), (10, ⟨[3016442826067111579027810742400547], 1, 0⟩)], [(71, 4032)]⟩),
  (11257, ⟨0, 4, [], [(3019, 1472)]⟩),
  (70841, ⟨32, 8, [(2, ⟨[39103, 128341], 1, 0⟩)], [(19, 3808)]⟩),
  (110969, ⟨0, 2, [], [(41, 1056)]⟩),
  (222841, ⟨0, 6, [], [(709, 3136)]⟩),
  (461561, ⟨0, 5, [], [(73, 2464)]⟩),
  (704761, ⟨0, 1, [], [(839, 384)]⟩),
  (2180921, ⟨0, 3, [(2, ⟨[1478526139], 1, 0⟩)], [(331, 1952)]⟩),
  (4113721, ⟨0, 2, [], [(233437, 1088)]⟩),
  (64012601, ⟨0, 1, [], [(1259, 448)]⟩),
  (2666986681, ⟨0, 3, [], [(227, 2656)]⟩),
  (15595887414521, ⟨0, 1, [], [(1987, 992)]⟩),
  (18944890940537, ⟨0, 3, [], [(29, 3680)]⟩),
  (40911050578149780601, ⟨0, 2, [], [(43, 4160)]⟩)]

private def bucket58 : List (ℕ × Row) := []

private def bucket59 : List (ℕ × Row) := [(59, ⟨11264, 16, [(2, ⟨[3541], 1, 0⟩), (4, ⟨[151, 181], 1, 0⟩), (6, ⟨[757, 4691], 1, 0⟩), (8, ⟨[3541], 1, 0⟩), (10, ⟨[805243954219], 1, 0⟩), (12, ⟨[1809873235795386729241], 1, 0⟩), (14, ⟨[3541], 1, 0⟩)], []⟩),
  (251, ⟨32, 19, [(2, ⟨[1471], 1, 0⟩), (6, ⟨[251059142817757], 1, 0⟩), (8, ⟨[1471], 1, 0⟩), (10, ⟨[], 996485371546731729076261, 2208⟩), (12, ⟨[62779574892815645663533519513], 1, 0⟩), (16, ⟨[], 249180043038801367302733789834105034017, 3552⟩), (18, ⟨[], 1207214305487490710839975196313994249, 3328⟩)], [(113, 1440)]⟩),
  (379, ⟨32, 8, [(4, ⟨[45869891], 1, 0⟩)], []⟩),
  (443, ⟨0, 13, [(4, ⟨[15971], 1, 0⟩), (6, ⟨[34770289], 1, 0⟩), (10, ⟨[], 4648227196802681694379, 1984⟩)], [(67, 1504)]⟩),
  (571, ⟨32, 13, [(6, ⟨[41284013010997], 1, 0⟩), (10, ⟨[], 8808628862455349608700119, 2304⟩), (12, ⟨[], 3309226438105732213448334229, 2528⟩)], [(31, 992), (461, 1248)]⟩),
  (827, ⟨32, 4, [(2, ⟨[684757], 1, 0⟩)], []⟩),
  (1019, ⟨0, 3, [], []⟩),
  (1531, ⟨0, 2, [], []⟩),
  (1723, ⟨32, 16, [(4, ⟨[6101, 1445413861], 1, 0⟩), (10, ⟨[], 1767667399325495343379133, 2240⟩), (12, ⟨[], 55226652022619479793648525108175427, 3200⟩)], [(41, 4800)]⟩),
  (1787, ⟨0, 2, [], []⟩),
  (1979, ⟨0, 2, [], []⟩),
  (4091, ⟨0, 2, [], [(86143, 224)]⟩),
  (301627, ⟨0, 3, [], [(191, 1440)]⟩),
  (517243, ⟨0, 1, [], [(227, 512)]⟩),
  (1424443, ⟨0, 1, [], [(1193, 32)]⟩),
  (5885051, ⟨0, 11, [(6, ⟨[], 1703364002236503286219207021380083513, 3360⟩), (10, ⟨[], 2166579082116958155313646687912286804292154256965297713469662188707, 6144⟩)], [(367, 7296)]⟩),
  (53306107, ⟨0, 5, [(4, ⟨[], 8074355653340698936673238920201, 2848⟩)], [(109, 3584)]⟩),
  (585604027, ⟨0, 6, [(4, ⟨[], 44869290061550428223518235328061, 2944⟩)], [(103, 5024)]⟩),
  (1478526139, ⟨0, 1, [], [(2180921, 608)]⟩),
  (7960598843, ⟨32, 6, [(2, ⟨[63371133947133537493], 1, 0⟩), (4, ⟨[], 3159638565885970470399839957774658431, 3392⟩)], [(151, 5440)]⟩),
  (332144352187, ⟨0, 1, [], [(1274564409623, 256)]⟩),
  (2141993519227, ⟨0, 1, [], [(17, 672)]⟩),
  (2585122674619, ⟨0, 1, [], [(101, 160)]⟩),
  (3937230404603, ⟨32, 3, [(2, ⟨[3511], 1, 0⟩)], [(23, 3488)]⟩)]

private def bucket60 : List (ℕ × Row) := []

private def bucket61 : List (ℕ × Row) := [(61, ⟨9504, 23, [(6, ⟨[52379047267], 1, 0⟩), (10, ⟨[4242586390571], 1, 0⟩), (12, ⟨[], 2698588123869212594293, 1984⟩), (16, ⟨[362759437743508955104646759], 1, 0⟩), (18, ⟨[607127818287731321660577427051], 1, 0⟩), (22, ⟨[], 40957844886377442763169709027626155549, 3488⟩)], []⟩),
  (317, ⟨32, 10, [(4, ⟨[2961121], 1, 0⟩), (6, ⟨[13739597803], 1, 0⟩)], []⟩),
  (509, ⟨32, 6, [(2, ⟨[6037], 1, 0⟩), (4, ⟨[6114099671], 1, 0⟩)], []⟩),
  (701, ⟨0, 10, [(2, ⟨[492103], 1, 0⟩), (8, ⟨[492103], 1, 0⟩)], [(89, 1824)]⟩),
  (829, ⟨0, 4, [], []⟩),
  (1021, ⟨0, 3, [], []⟩),
  (1213, ⟨0, 3, [], []⟩),
  (1277, ⟨0, 2, [], []⟩),
  (1597, ⟨0, 2, [], []⟩),
  (1789, ⟨0, 2, [], []⟩),
  (2237, ⟨0, 2, [], []⟩),
  (24061, ⟨0, 9, [(6, ⟨[3823], 1, 0⟩)], [(109, 4000)]⟩),
  (59581, ⟨0, 10, [(6, ⟨[], 395890950235806084732638099, 2464⟩)], [(113, 5056)]⟩),
  (617341, ⟨0, 6, [], [(2017, 3488)]⟩),
  (732541, ⟨0, 8, [(6, ⟨[], 154522673919080310634923725508989347, 3264⟩)], [(29, 4640)]⟩),
  (1977917, ⟨0, 4, [], [(29, 2208)]⟩),
  (8576317, ⟨0, 1, [], [(173, 512)]⟩),
  (37140797, ⟨0, 5, [(2, ⟨[4831], 1, 0⟩), (4, ⟨[], 1902851459131659791479107331261, 2816⟩)], [(37, 3712)]⟩),
  (4097920381, ⟨0, 3, [], [(1087, 2208)]⟩),
  (15100497917, ⟨32, 4, [(2, ⟨[228025037356421836807], 1, 0⟩)], [(101, 3680)]⟩),
  (31130721917, ⟨0, 4, [], [(167, 3584)]⟩),
  (232611722621, ⟨32, 2, [], [(17293, 2432)]⟩),
  (112954068984392784784168156157, ⟨0, 2, [], [(367, 5120)]⟩)]

private def bucket62 : List (ℕ × Row) := []

private def bucket63 : List (ℕ × Row) := [(127, ⟨1568, 23, [(4, ⟨[262209281], 1, 0⟩), (10, ⟨[47834644354838156839], 1, 0⟩), (12, ⟨[], 17745074512381246528093441, 2336⟩), (16, ⟨[], 4616286038541669433183364625464321, 3104⟩), (18, ⟨[], 74456077515638586287814488044114033537, 3520⟩), (22, ⟨[], 19369349555573971915591022666834837417546889857, 4288⟩)], []⟩),
  (191, ⟨32, 18, [(6, ⟨[10627, 183569], 1, 0⟩), (10, ⟨[], 64955127378814706256961, 2112⟩), (12, ⟨[301627], 1, 0⟩), (16, ⟨[], 3153651086937051299292748168322873857, 3392⟩)], []⟩),
  (383, ⟨32, 8, [(2, ⟨[147073], 1, 0⟩), (4, ⟨[257351], 1, 0⟩), (6, ⟨[24918639887359], 1, 0⟩)], []⟩),
  (1087, ⟨32, 11, [(4, ⟨[4097920381], 1, 0⟩), (6, ⟨[1651113709150307137], 1, 0⟩), (10, ⟨[381890583129299203178561], 1, 0⟩)], [(257, 2720)]⟩),
  (1151, ⟨32, 3, [(2, ⟨[3673], 1, 0⟩)], []⟩),
  (1279, ⟨0, 2, [], []⟩),
  (1471, ⟨0, 15, [(10, ⟨[2333, 4532707776990342372167053], 1, 0⟩), (12, ⟨[], 102718202448455962998021356542005747073, 3520⟩)], [(251, 4256)]⟩),
  (1663, ⟨0, 2, [], []⟩),
  (2111, ⟨0, 2, [], []⟩),
  (2239, ⟨0, 2, [], []⟩),
  (5503, ⟨0, 2, [], [(929, 256)]⟩),
  (10303, ⟨32, 11, [(4, ⟨[30241], 1, 0⟩), (6, ⟨[], 9419343444813078071359, 2016⟩), (10, ⟨[], 13479666657447977494975605754806702753473, 3712⟩)], [(101, 4512)]⟩),
  (39103, ⟨0, 4, [], [(70841, 1920)]⟩),
  (46399, ⟨0, 4, [], [(43, 1952)]⟩),
  (86143, ⟨0, 5, [(4, ⟨[4091], 1, 0⟩)], [(293, 2304)]⟩),
  (459007, ⟨0, 2, [], [(677, 640)]⟩),
  (715903, ⟨0, 2, [], [(107, 672)]⟩),
  (5064511, ⟨0, 5, [], [(283, 2912)]⟩),
  (46753151, ⟨0, 2, [], [(347, 1312)]⟩),
  (875335231, ⟨0, 4, [], [(313, 3744)]⟩),
  (3117376319, ⟨0, 2, [], [(241, 1920)]⟩),
  (502628805631, ⟨0, 3, [], [(89, 3232)]⟩),
  (18145704541823, ⟨0, 4, [(2, ⟨[], 43651941312362985027271, 2080⟩)], [(151, 4640)]⟩),
  (24837228904511, ⟨0, 3, [], [(103, 4160)]⟩),
  (24918639887359, ⟨0, 1, [], [(383, 512)]⟩),
  (369211100186859029135807, ⟨0, 1, [], [(311, 32)]⟩)]

def table : Table := #[bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9, bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19, bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29, bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39, bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49, bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59, bucket60, bucket61, bucket62, bucket63]

def support : ℕ := fromLimbs [49202771859089200419759021839676467847414730820694498843947411815597172830633, 99141682241815528310932776288009777329418011148532218056535508911916484200660, 104384818882149156669846073493459208530318004571942974868762175178813156292621, 61664174725693296886276818455207251472628134930546043223571718410231480362855, 22250228707076734593226796507479855203430585026811861612086295151750183954644, 16537363009892173370843476954165127410271228367390261494321643316727260229394, 20982949738942243364140879124261729911171860809140170734816332711184206977898, 11402445208734718620013475150565652438403068870314784270765142649323018560085, 13245644597147437592439433167054102836443776055373337002563782861760979748746, 76172640685218209339992504993557737247707535268596535296604866554418011359219, 98000413956029439651823579402389052462233963697966658398562277476043726939111, 100724178177326486055472801726672585623014576552495122767344213086487189438662, 32623192448217028537865739529351144186704379271121230861824991540686409487351, 104842486828397504334136366222186720718106570554445042533584427903661806337656, 113122405719921094010965460688910919137350000743035726749069509333804607830332, 98273626912517752690099403174880551978052785943509605609644315704310477695117, 27312986178931150815204203138404461069553019922494039629130460047028452482214, 30977157927596334528394824978944745613087355895829565081519251333496919350700, 67224009356997393658379421783753348008062110765161168984508229231262572876410, 102756615711763581561998564276452935188198823180115554754138536296247833519953, 91527391172302386465734478563264554753591163298107482574494529989482316622371, 48025704239104393000568071668184867672257040471051941573562203235590438084996, 89935148292890921815960790477968239912619454613930134513231247989903253824164, 67241656279236738303134054863790141447459178329317443604089048515624592019328, 82336409406414943496232652105724700967420583741384723680742703884727609985772, 114757486169391845130886015622044804569483120714692013569800426152251078818509, 57832847401323305666697784061792576273791648803172665277836283780174724445040, 32109198327328731223482374259116745808239913427724066910046884722590747946195, 79917056209127611642911685876406371471774667820183545804261546105872421795481, 29294097630397440019441346420046887349396463634003058484270982017069449705857, 252252928901060754120341542171175246760497168587875823195169529080566108164, 85210546710781519141212175616380352600861377026794950408317117038280365256298, 55048082955795680316426200397368651190166646309099033708144328944668623988773, 97480927388359968186166756901677908777541143133008310243439591646415864333152, 31533186256722751462453059439101194294371817429232284316218925585678105523194, 31172129513478029609574965514921801590257720567329153899496304159278843534106, 40695114670612124019978531011946370392578617755649308451832929298687877556145, 93209615319298694950323721344445892555537178619351486220389232249261869298746, 73886008548041035337012241434514693362014718059365809093757327392397823002338, 48576965395263810045214071784689733058780675008732945586760144764677131144430, 101947296047778643674503935440212020964890445230386395976193260060043351185149, 68986877674440131532698996518099375997168682126779085949254897669750164809936, 9675054668869476967726827868521132076294473914170525100325359069239120854056, 59176540016148426301377525908686550135013222228131831297995415103483885937604, 104193390928257673460074928426347703836453153180835719367818521666540215959942, 66352461822924418362040999939915090838601184794598924865360414866491095308640, 105916933118549943538087545625531889596377666517534905194278333397937531069546, 11939885008193411717951231124326207044437683473001366907271669744656449060563, 12008468100815785122508948069740077510668959154898879896324551036075411510021, 16532115979977938869543141061796727964511050803461849908682838393617539446298, 55901990480177478473859673144491254550322868395411604062547870147474247622960, 108869412212468785879846846491353703819089767342174571360244302998489722570678, 42111753836378189811173812140890803388599938199444914542599352230253718767360, 107626634521227592102495234615176563608259898478836994788208776386667669691320, 65370021486701747851778882684240308561714921595434087960417662052020068113479, 68696949858731566337387137021422314724417175902069276928449145192982180323186, 45419268816885482274543140089197955952559577761350887105448203266785831158460, 84302783954888107912920876307261502481017113286815775658142795201097543210967, 20402214905142624797759397528908206870585915171036547814035018293595681548032, 77529373768773771016876370329999466843116876993296950333130184987401362814894, 101321462519077349503494518088604740077219686630432903973007772618876860501587, 104397833471241106959290265945117548853214798382647447027368844646897864124449, 37289667105768221302265720838321611460577241920367105150923676928846672142677, 29870018037452426902148318318366768225857490398112355388984379466357977148597, 26429772631565258910951463934460214871042050451061668635650136480896334534714, 60891746149334083670194792364249289961034937850859173355533333167066085982363, 11149728109984904506092201232921878119107119809873740065170158144721858427193, 19289004191609855985024286218754850128324492663909799657778984360947252142180, 7763529412358490898109963424690526075109308777137758041527356596134490805469, 101361890356011893668201160700589101735566785834485497058014585255038706850727, 15913499542780174693236422058495747570526218716604159531457880838995261248331, 78423464542538179404298190006039510355421235674459427233811098642843664489486, 77191100956525098784934207399008165219913125903216375278179540080090932063279, 44867647581774257920338288106552223003732913257971374720377364896973680984004, 102528613824271314182132550295725055589742313114974399607545711240342231843091, 72131008357868874437873949359845598868277111478213413153540832229792258145033, 6322875857670751849946050516348095513318393246297297338934785386397669826181, 108590026116885359866145427185957133669356010108227399752549590000163586989263, 56491825725086113989887380801454799169310433788808065114478688636604769928678, 21120158915181713630571701287702132389047433367257590200328087152202120832233, 28208982771493155015577329879714312874652762729601330094825623654921148469684, 101453858700206403756302213333523211805833177879830208313128983799985496156440, 110314725931852765477305330403249228137975889076125166005638496035704146294902, 43725629239622409107231030232371450263909866528074275760111892339782469871098, 109102678883154997648882745168923492389655109554562208167339728452585213611965, 28064841239682447573736997934252734539407178653461448854501748407424755589376, 84330090571051958840308996882951264875261984991016605979747184743121687060796, 28982072581909825381861459440989269418119719918903088195883973421040717056066, 41714341252436610722514068060747502218774956998288689358956921145708348265405, 85584734428947209779996701541590620155593673011796347371624950207888654636302, 101780442534977819263661738281305332532082543804043725881022395816041125437433, 114110657891920387913239506811914403844648483773544819944450211310706679957773, 42435120950631552062500063583382700489507090840763666283924239993179475481143, 51456283638819898921662423985861524307561956759052730902061509218537890827877, 5278803450872608404706]

private def inverse : ℕ := fromLimbs [26496589225418346900406764564934273502157579223326596834289872554695101644074, 26415384807155242781577171375494643421308612913318740931000466725793145993040, 66630224112292544667222232397061120151595328030075539470157505737385884924629, 46784992093416475513310946652737990978853010485403271074570942523880186242741, 107940467421177269679771387947071002084590313210672279690676387271839999071447, 91869494204117432842108706208041940360454176938240561072243812790977310796716, 33669293480560310416124971537630252597262802226701443537028610892207945244106, 5008100701434997758378098252830950821926776996801057084411987280161043292116, 107293804997291928958411810764317400168148844167690659013896165999543349076705, 85064678456202256334432806443014784636517314187277627548733769192098132213332, 80449210881714773830869292698995912115368257623826831441517128038475610331764, 96032746465626661501410544349509595026513144523142373421562219468935521964194, 66823067918041964137152806623933632939160177789065178039849844975869686460691, 23764525644840352863616842213962430511707928722688441914093262304796611968007, 89478166555926935043018344607407862143357402973592399945094077908461458456317, 8880647086318097898989885507966481683690837911207527479775488066120160466495, 63497125713814364112350098241066214994441550300430686008856829797919251085600, 70983348708021494395161207200928521817487328214824827982049544238990734732248, 89132069927699898198280373592991950057624141095484706952435902637447053592089, 24829667029139895198728609990514477435370452660631073995111860360186585610431, 37535770227169869776868928288159555883611123311119744324884872970736179301250, 79679529744230779209862407482433144334848397416809466850424014200107636342497, 63073856005018024280690120493085997865514914365740517490405109484250772521631, 98583705257602574032421192218195502145379682001759609029636147014363830529555, 86037217043552794013183580573564758272258477174326734309909330289195223222168, 27886159665794022443058213267824600959907527227566856458373775045237437676337, 105591091775305438937901039144387533640201066637611249901525301138678519720898, 97205918125418716650407301667670608527105676143392974896019193085284394883448, 8391347415854424611170747157258083004609446666558506195357825747858569552192, 85177061794880663681550410485012950698031935032495265393468087842844903484555, 20793591257717340286264337243762165768068995188791761950609731260312625761923, 2527262076106106871108037018992073199736011347350630606444070293717032570814, 38449274065681540098974411725857102587643350192669223751427978381988130755925, 4844285526593359951660555675840829311780898553041356508085303478237598513493, 53991768000420747630067216662609571521299378411325446966442379439410132680858, 95196473642387066246654839589657771327150994761403992692246617643905970765053, 75733910365246145505690554446687508325326950784685377235397529589428612333047, 71862411910962991603812068497799344281843535546043572326039067162610918437377, 103565014258191147867302605843381000996791765413615230552989015208096218698437, 37562511340620773602650918317684248588767813171224090564645684664248251726793, 115477137535997280462671150569537606511577695160461880789936559008411097236741, 53540800661852308051750017270000218928158801179140078809937087094854562930116, 7094217296156857164326771939654328799923480162030258158963634405681859300768, 33984112901230917388317606207636868333060385040244264086713899892225142799554, 33550936277593066018867154597286591276927683074415218293929573920915312919235, 83360068634867048312281250656677907979283814385572302257869764542294631821569, 98005937001323704373365222524277059264165599138972754729441010224750624697773, 10976624504352055332124330162983520569023047575290459950100615566918455627800, 29245772255597383427593516916212680485295665901221916265809151043359439986920, 22489636597303322977878825802636824373249421739024384795713057153172693424361, 52834629541282774084503694062338971913326711645668961757065319637969315503437, 23491619211580677600056088179578207086004921194042089001472050476250801957054, 90149967767098041268935873113143246328480078817141024749948912819997842831410, 33936047030945895689427169563032407210063506262918423623029083509460006265594, 37132878244668619300252718900760358579833224539192343231764257474532066375402, 18923051830640131432732487338709640912978807580868599587066930460132729094940, 91284258082638889154499556388077751032528662071659342725062842156453167890888, 98566169612100198515910907912310586601990276614057438540839128710024521574153, 88208802017385862483489665942998336027393192479212772610970448005362729055223, 2662351636678007652552539285820879097593529024401509934750315378044804247560, 19679356363121733322278729003329117049272659855946517262103499365814507672059, 93307691529200700624171926260965455911238082670773664802990033107982371096010, 54288455761132487327997332969381188600607376421423653023061425497038137137921, 73171748324407250052167021468498507122600458449425644714425837067046486252069, 63836783636231174819436856287447405315485601165006633045784159711131160841940, 70258990397609778179541951845873100801088777776492559330459553904482368224101, 34506822658058561139959090985148151069094324239279440006614539139691288638182, 8690627410137444574115954720859020811778456605172262330388428611488132546254, 110745131791085632238161121300190180558011267422765962513364949589435172064671, 34921450005413882802082777132802066857537957873178566215640908858646867867830, 7913319585419318867863426255076117462390823639454727579453452728871042345408, 75250000819429007678086249242924802261922929276255314375125005092751028781124, 18117114658711617148068551641837183082041269038614474227143284967375775406484, 7325110850342589358429534772518183652066817309901947498346248131815943428354, 94291341778339008336528505442581600927455272210187936728389968798441235261383, 40284371306332307662858383537613087092802678910852755919680629233990950535735, 78988032551225760068383216654391475951716612535901896957409957051750445682393, 87178712528418030211645767971099475855159656600535347074969041320043605165212, 107353774884691572423778832903899525394532161710403369926802202903961398291755, 11182272458002723511174604665145464742206339146126609372677476541790767941189, 1081536978772835414022359500156731525597245559630740754426623123859249126357, 4086029727900330137014576429297346617370345144332905058840680047841733534086, 109259648663819066349924981488010837359057723021633419345495811565322236329932, 24446641108420121732594978040967747062573948179374293447442299189917458834592, 19283571037022407844380360096752021179560553717430125355255543316128781638624, 23123077072008818588049282422918878408563619443716195951099387408336161422509, 23445739951239547518599812963847534467245180371135752324243994772052974800849, 107518727900103697039567233363072715044514038134623110795593079592419182820538, 97418736045227874196027240578902601223884946694922900255381793316840346404256, 39439735236638996117922625891638207976704349512380568654653467154524292782609, 38747339521778469900851975931182591830316254933395459712688585799779521377963, 24607969106377624823079464186733784540373977905470296220705289189997241307340, 11795000642330484935687079472932785035779878368811407607367669955201320559912, 49745840903636907263169635089296148756503192643739572116361435872900245727085, 2778750400594710938921]

lemma coprime : support.Coprime (excluded table 32768) := by
  apply ResidualSupport.coprime_of_inverse (u := inverse)
  decide +kernel

lemma coverage : (List.range 2333).all (smallOK table 1365) = true := by decide +kernel

private def validPage (bs : List (ℕ × Row)) := bs.all (fun x => rowOK table known 1365 18000 4576 support x.1)
private theorem checkedPage0 : validPage bucket0 = true := by decide +kernel
private theorem checkedPage1 : validPage bucket1 = true := by decide +kernel
private theorem checkedPage2 : validPage bucket2 = true := by decide +kernel
private theorem checkedPage3 : validPage bucket3 = true := by decide +kernel
private theorem checkedPage4 : validPage bucket4 = true := by decide +kernel
private theorem checkedPage5 : validPage bucket5 = true := by decide +kernel
private theorem checkedPage6 : validPage bucket6 = true := by decide +kernel
private theorem checkedPage7 : validPage bucket7 = true := by decide +kernel
private theorem checkedPage8 : validPage bucket8 = true := by decide +kernel
private theorem checkedPage9 : validPage bucket9 = true := by decide +kernel
private theorem checkedPage10 : validPage bucket10 = true := by decide +kernel
private theorem checkedPage11 : validPage bucket11 = true := by decide +kernel
private theorem checkedPage12 : validPage bucket12 = true := by decide +kernel
private theorem checkedPage13 : validPage bucket13 = true := by decide +kernel
private theorem checkedPage14 : validPage bucket14 = true := by decide +kernel
private theorem checkedPage15 : validPage bucket15 = true := by decide +kernel
private theorem checkedPage16 : validPage bucket16 = true := by decide +kernel
private theorem checkedPage17 : validPage bucket17 = true := by decide +kernel
private theorem checkedPage18 : validPage bucket18 = true := by decide +kernel
private theorem checkedPage19 : validPage bucket19 = true := by decide +kernel
private theorem checkedPage20 : validPage bucket20 = true := by decide +kernel
private theorem checkedPage21 : validPage bucket21 = true := by decide +kernel
private theorem checkedPage22 : validPage bucket22 = true := by decide +kernel
private theorem checkedPage23 : validPage bucket23 = true := by decide +kernel
private theorem checkedPage24 : validPage bucket24 = true := by decide +kernel
private theorem checkedPage25 : validPage bucket25 = true := by decide +kernel
private theorem checkedPage26 : validPage bucket26 = true := by decide +kernel
private theorem checkedPage27 : validPage bucket27 = true := by decide +kernel
private theorem checkedPage28 : validPage bucket28 = true := by decide +kernel
private theorem checkedPage29 : validPage bucket29 = true := by decide +kernel
private theorem checkedPage30 : validPage bucket30 = true := by decide +kernel
private theorem checkedPage31 : validPage bucket31 = true := by decide +kernel
private theorem checkedPage32 : validPage bucket32 = true := by decide +kernel
private theorem checkedPage33 : validPage bucket33 = true := by decide +kernel
private theorem checkedPage34 : validPage bucket34 = true := by decide +kernel
private theorem checkedPage35 : validPage bucket35 = true := by decide +kernel
private theorem checkedPage36 : validPage bucket36 = true := by decide +kernel
private theorem checkedPage37 : validPage bucket37 = true := by decide +kernel
private theorem checkedPage38 : validPage bucket38 = true := by decide +kernel
private theorem checkedPage39 : validPage bucket39 = true := by decide +kernel
private theorem checkedPage40 : validPage bucket40 = true := by decide +kernel
private theorem checkedPage41 : validPage bucket41 = true := by decide +kernel
private theorem checkedPage42 : validPage bucket42 = true := by decide +kernel
private theorem checkedPage43 : validPage bucket43 = true := by decide +kernel
private theorem checkedPage44 : validPage bucket44 = true := by decide +kernel
private theorem checkedPage45 : validPage bucket45 = true := by decide +kernel
private theorem checkedPage46 : validPage bucket46 = true := by decide +kernel
private theorem checkedPage47 : validPage bucket47 = true := by decide +kernel
private theorem checkedPage48 : validPage bucket48 = true := by decide +kernel
private theorem checkedPage49 : validPage bucket49 = true := by decide +kernel
private theorem checkedPage50 : validPage bucket50 = true := by decide +kernel
private theorem checkedPage51 : validPage bucket51 = true := by decide +kernel
private theorem checkedPage52 : validPage bucket52 = true := by decide +kernel
private theorem checkedPage53 : validPage bucket53 = true := by decide +kernel
private theorem checkedPage54 : validPage bucket54 = true := by decide +kernel
private theorem checkedPage55 : validPage bucket55 = true := by decide +kernel
private theorem checkedPage56 : validPage bucket56 = true := by decide +kernel
private theorem checkedPage57 : validPage bucket57 = true := by decide +kernel
private theorem checkedPage58 : validPage bucket58 = true := by decide +kernel
private theorem checkedPage59 : validPage bucket59 = true := by decide +kernel
private theorem checkedPage60 : validPage bucket60 = true := by decide +kernel
private theorem checkedPage61 : validPage bucket61 = true := by decide +kernel
private theorem checkedPage62 : validPage bucket62 = true := by decide +kernel
private theorem checkedPage63 : validPage bucket63 = true := by decide +kernel

private theorem checkedPages : [bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9, bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19, bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29, bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39, bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49, bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59, bucket60, bucket61, bucket62, bucket63].all validPage = true := by
  simp only [List.all_cons, List.all_nil, checkedPage0, checkedPage1, checkedPage2, checkedPage3, checkedPage4, checkedPage5, checkedPage6, checkedPage7, checkedPage8, checkedPage9, checkedPage10, checkedPage11, checkedPage12, checkedPage13, checkedPage14, checkedPage15, checkedPage16, checkedPage17, checkedPage18, checkedPage19, checkedPage20, checkedPage21, checkedPage22, checkedPage23, checkedPage24, checkedPage25, checkedPage26, checkedPage27, checkedPage28, checkedPage29, checkedPage30, checkedPage31, checkedPage32, checkedPage33, checkedPage34, checkedPage35, checkedPage36, checkedPage37, checkedPage38, checkedPage39, checkedPage40, checkedPage41, checkedPage42, checkedPage43, checkedPage44, checkedPage45, checkedPage46, checkedPage47, checkedPage48, checkedPage49, checkedPage50, checkedPage51, checkedPage52, checkedPage53, checkedPage54, checkedPage55, checkedPage56, checkedPage57, checkedPage58, checkedPage59, checkedPage60, checkedPage61, checkedPage62, checkedPage63, Bool.true_and]

lemma checked_rows : (keys table).all (rowOK table known 1365 18000 4576 support) = true :=
  ResidualBound.all_keys (t := table) checkedPages

lemma budget : ((keys table).map (weight table)).sum = 393184 := by decide +kernel

theorem divisor {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500) : ¬n.Coprime 1365 :=
  certify (by decide : Nat.Coprime 2 1365) coverage checked_rows coprime (by decide) (large_tail (by decide) (by decide +kernel)) (by decide +kernel) budget (by decide +kernel) ho hn hs

end Cover1365

namespace Cover1785

private def bucket0 : List (ℕ × Row) := []

private def bucket1 : List (ℕ × Row) := [(193, ⟨4, 18, [(4, ⟨[1394714501], 1, 0⟩), (6, ⟨[1208179545301], 1, 0⟩), (10, ⟨[27259], 1715997346787197, 1416⟩), (12, ⟨[], 20496159531710402967268271, 2352⟩), (16, ⟨[], 1313213303729485733777638349539, 2800⟩)], []⟩),
  (257, ⟨4, 13, [(2, ⟨[1087], 1, 0⟩), (4, ⟨[398137391], 1, 0⟩), (6, ⟨[160174771], 62273, 444⟩), (8, ⟨[1087], 1, 0⟩), (10, ⟨[54865148032607481054509], 1, 0⟩), (12, ⟨[], 62808687065057200355608963, 2396⟩)], []⟩),
  (449, ⟨4, 7, [(2, ⟨[2083], 1, 0⟩), (4, ⟨[3703062191], 1, 0⟩)], []⟩),
  (577, ⟨0, 5, [(4, ⟨[77053541], 1, 0⟩)], []⟩),
  (641, ⟨0, 5, [], []⟩),
  (769, ⟨0, 4, [], []⟩),
  (1153, ⟨0, 3, [], []⟩),
  (1217, ⟨0, 3, [(2, ⟨[1482307], 1, 0⟩)], []⟩),
  (1409, ⟨0, 2, [], []⟩),
  (1601, ⟨4, 6, [(2, ⟨[673], 1, 0⟩)], [(163, 1376)]⟩),
  (2113, ⟨0, 2, [], []⟩),
  (6529, ⟨0, 4, [], [(491, 1124)]⟩),
  (26881, ⟨0, 12, [(10, ⟨[], 2940326529998008443733812021851055130676633, 3948⟩)], [(67, 5232)]⟩),
  (37057, ⟨0, 2, [], [(1394714501, 488)]⟩),
  (40897, ⟨0, 1, [], [(881, 316)]⟩),
  (147073, ⟨0, 3, [], [(383, 1624)]⟩),
  (9170881, ⟨0, 7, [(6, ⟨[], 489297707644466946169672351971881801, 3316⟩)], [(139, 5088)]⟩),
  (262209281, ⟨0, 5, [(2, ⟨[1231, 4296301150081], 1, 0⟩)], [(127, 4136)]⟩),
  (16912503169, ⟨0, 2, [], [(89, 1792)]⟩),
  (52753304641, ⟨0, 1, [], [(479, 596)]⟩),
  (4296301150081, ⟨0, 1, [], [(262209281, 200)]⟩),
  (11681692691969, ⟨0, 3, [(2, ⟨[], 3688160652692260097561863, 2284⟩)], [(53, 3428)]⟩),
  (1651113709150307137, ⟨0, 1, [], [(1087, 1556)]⟩),
  (751670559138758105956097, ⟨0, 2, [], [(31, 3172)]⟩)]

private def bucket2 : List (ℕ × Row) := []

private def bucket3 : List (ℕ × Row) := [(67, ⟨5900, 34, [(4, ⟨[26881, 761], 1, 0⟩), (6, ⟨[522061], 1, 0⟩), (10, ⟨[1890149702927663], 1, 0⟩), (12, ⟨[126867415853933], 1, 0⟩), (16, ⟨[443], 2443553221327662287419, 1988⟩), (18, ⟨[751410597400064602523400427092397], 1, 0⟩), (22, ⟨[], 15141765868890987213265947337790570432357, 3736⟩), (24, ⟨[26881], 1, 0⟩), (28, ⟨[], 163044360967198550222223840302868050243276539, 4112⟩), (30, ⟨[], 9002315813304505767134633721874848374856778467448319, 4832⟩)], []⟩),
  (131, ⟨904, 25, [(2, ⟨[17293], 1, 0⟩), (6, ⟨[211093], 189967, 488⟩), (8, ⟨[17293], 1, 0⟩), (10, ⟨[123210869, 1453], 1, 0⟩), (12, ⟨[25061845458479893445539], 1, 0⟩), (16, ⟨[], 7579990718342723909594243943849697, 3148⟩), (18, ⟨[], 227811244689105928218120525955174519, 3288⟩), (20, ⟨[17293], 1, 0⟩), (22, ⟨[], 21169179259842295601898786882680246643293, 3748⟩)], []⟩),
  (643, ⟨0, 5, [(4, ⟨[], 4216801, 616⟩)], []⟩),
  (1091, ⟨4, 3, [(2, ⟨[1191373], 1, 0⟩)], []⟩),
  (1283, ⟨0, 2, [], []⟩),
  (1667, ⟨0, 2, [], []⟩),
  (1987, ⟨0, 7, [(4, ⟨[], 15595887414521, 1224⟩), (6, ⟨[], 5369774066233711, 1460⟩)], [(647, 1992)]⟩),
  (2179, ⟨0, 2, [], []⟩),
  (2243, ⟨0, 2, [], []⟩),
  (10243, ⟨0, 3, [], [(563, 892)]⟩),
  (10627, ⟨0, 3, [], [(191, 916)]⟩),
  (14083, ⟨0, 4, [], [(30941, 1704)]⟩),
  (78787, ⟨0, 1, [], [(1223, 24)]⟩),
  (1482307, ⟨0, 1, [], [(1217, 28)]⟩),
  (3482179, ⟨0, 3, [], [(2053, 1644)]⟩),
  (45869891, ⟨0, 2, [], [(379, 1100)]⟩),
  (745603139, ⟨8, 4, [(2, ⟨[], 17933033601040531, 1508⟩)], [(137, 3400)]⟩),
  (17615988547, ⟨0, 3, [], [(41, 2616)]⟩),
  (802198966531, ⟨0, 2, [], [(113, 1344)]⟩),
  (1812169199976451, ⟨0, 1, [], [(349, 764)]⟩),
  (13627953404099290499, ⟨0, 2, [], [(139, 3720)]⟩),
  (2346320474383711003267, ⟨0, 2, [], [(137, 2840)]⟩)]

private def bucket4 : List (ℕ × Row) := []

private def bucket5 : List (ℕ × Row) := [(197, ⟨4, 21, [(2, ⟨[2053], 1, 0⟩), (4, ⟨[2311], 1, 0⟩), (8, ⟨[2053], 1, 0⟩), (10, ⟨[17117], 24674378796673, 1244⟩), (12, ⟨[], 3434036198152417405310170981, 2560⟩), (14, ⟨[2053], 1, 0⟩), (16, ⟨[9685006281551157807362016979], 1, 0⟩), (18, ⟨[], 1050918067319996757153479109431053593137, 3628⟩)], [(262321, 712)]⟩),
  (389, ⟨4, 8, [(4, ⟨[126631], 1, 0⟩), (6, ⟨[148933], 1, 0⟩)], []⟩),
  (709, ⟨4, 15, [(4, ⟨[103231], 222841, 496⟩), (6, ⟨[351837221], 8407757, 644⟩), (10, ⟨[32142180034067960734115528951], 1, 0⟩), (12, ⟨[], 16157263201705316569785928208618341, 3180⟩)], [(227, 3168)]⟩),
  (773, ⟨4, 4, [(2, ⟨[598303], 1, 0⟩)], []⟩),
  (1093, ⟨0, 3, [], []⟩),
  (1669, ⟨0, 2, [], []⟩),
  (1733, ⟨0, 2, [], []⟩),
  (1861, ⟨0, 2, [], []⟩),
  (2053, ⟨4, 14, [(4, ⟨[2398471], 1, 0⟩), (6, ⟨[3482179], 741816004973, 1104⟩), (10, ⟨[], 18508517525380638151201411, 2348⟩), (12, ⟨[], 5608916637762804392160121986403692383461, 3696⟩)], [(197, 4456)]⟩),
  (2309, ⟨0, 2, [], []⟩),
  (7621, ⟨0, 2, [], [(383, 572)]⟩),
  (12421, ⟨0, 5, [], [(28057, 1688)]⟩),
  (148933, ⟨0, 1, [], [(389, 488)]⟩),
  (1353733, ⟨0, 1, [], [(1163, 64)]⟩),
  (43435141, ⟨0, 1, [], [(269, 516)]⟩),
  (1394714501, ⟨0, 4, [(2, ⟨[37057], 6562429921, 912⟩)], [(193, 3344)]⟩),
  (15798461357509, ⟨0, 2, [], [(13, 2132)]⟩),
  (120547934639675608922684101, ⟨0, 2, [], [(149, 2824)]⟩)]

private def bucket6 : List (ℕ × Row) := []

private def bucket7 : List (ℕ × Row) := [(71, ⟨7364, 23, [(2, ⟨[5113], 1, 0⟩), (8, ⟨[5113], 1, 0⟩), (10, ⟨[143554218709131407], 1, 0⟩), (12, ⟨[], 16644106779792822721873, 2064⟩), (16, ⟨[], 1769685071205156724258530383, 2532⟩), (18, ⟨[], 2132114804102901616229953146908089, 3100⟩), (22, ⟨[], 24527216503956734742426433686815072137, 3476⟩)], []⟩),
  (199, ⟨4, 19, [(4, ⟨[22199431], 1, 0⟩), (6, ⟨[11552213, 883], 1, 0⟩), (10, ⟨[], 8898687692644312818091, 2040⟩), (12, ⟨[], 3876366244480481751001438801, 2564⟩), (16, ⟨[], 6079069502027441361285577335138558401, 3420⟩), (18, ⟨[], 574551864796631755007804649281198212979, 3604⟩)], [(313, 300)]⟩),
  (263, ⟨4, 13, [(4, ⟨[4802611441], 1, 0⟩), (6, ⟨[192750517], 1, 0⟩), (10, ⟨[], 3124914562747294549, 1720⟩), (12, ⟨[], 162380835016318135643005373, 2436⟩)], []⟩),
  (647, ⟨4, 9, [(2, ⟨[1987], 1, 0⟩), (4, ⟨[15954977651], 1, 0⟩), (6, ⟨[73467869634582697], 1, 0⟩), (8, ⟨[1987], 1, 0⟩)], [(43, 1304)]⟩),
  (839, ⟨4, 4, [(2, ⟨[704761], 1, 0⟩)], []⟩),
  (967, ⟨0, 4, [], [(97, 116), (1109, 104)]⟩),
  (1031, ⟨0, 3, [], []⟩),
  (1223, ⟨0, 3, [(2, ⟨[78787], 1, 0⟩)], []⟩),
  (1543, ⟨0, 2, [], []⟩),
  (1607, ⟨0, 2, [], []⟩),
  (2311, ⟨0, 13, [(10, ⟨[], 395179798291065175284761540803051, 3028⟩), (12, ⟨[], 177221339867155838428489132446956677403, 3556⟩)], [(197, 3968)]⟩),
  (4231, ⟨0, 2, [], [(262321, 512)]⟩),
  (45319, ⟨0, 7, [(4, ⟨[27935336611728311], 1, 0⟩)], [(11, 3320)]⟩),
  (492103, ⟨4, 8, [(4, ⟨[], 58644182018092057118321, 2116⟩), (6, ⟨[], 142911953984678538540659380141, 2708⟩)], [(701, 4536)]⟩),
  (2398471, ⟨0, 6, [], [(2053, 3452)]⟩),
  (22199431, ⟨0, 5, [], [(199, 3508)]⟩),
  (123518407, ⟨0, 2, [], [(73, 1452)]⟩),
  (251101831, ⟨0, 4, [], [(229, 2896)]⟩),
  (713406215047, ⟨0, 1, [], [(419, 312)]⟩),
  (178250690949465223, ⟨0, 3, [], [(53, 4400)]⟩),
  (228025037356421836807, ⟨0, 1, [], [(15100497917, 1508)]⟩)]

private def bucket8 : List (ℕ × Row) := []

private def bucket9 : List (ℕ × Row) := [(73, ⟨7008, 23, [(4, ⟨[28792661], 1, 0⟩), (6, ⟨[153436090543], 1, 0⟩), (10, ⟨[123518407, 3323], 461561, 524⟩), (12, ⟨[], 23220132047135956749181, 2080⟩), (16, ⟨[], 4813218291433505544005977993, 2572⟩), (18, ⟨[], 3514000717681733693029076371283563, 3120⟩), (22, ⟨[], 99791439254898834712459730799116101807103, 3812⟩)], []⟩),
  (137, ⟨980, 23, [(4, ⟨[319411], 1, 0⟩), (6, ⟨[745603139, 8933], 1, 0⟩), (10, ⟨[2346320474383711003267], 1, 0⟩), (12, ⟨[], 44038088983707871820318461, 2384⟩), (18, ⟨[], 291173513911804236660449587340421782827, 3576⟩), (22, ⟨[], 74274623263518725293909712384249177000468947, 4080⟩)], []⟩),
  (457, ⟨4, 7, [(4, ⟨[43713558101], 1, 0⟩), (6, ⟨[], 1590233913227, 1132⟩)], []⟩),
  (521, ⟨0, 6, [(2, ⟨[283], 1, 0⟩)], []⟩),
  (1033, ⟨0, 3, [], []⟩),
  (1097, ⟨0, 3, [(2, ⟨[1204507], 1, 0⟩)], []⟩),
  (1289, ⟨0, 2, [], [(79, 16)]⟩),
  (1481, ⟨0, 2, [], []⟩),
  (1609, ⟨0, 2, [], []⟩),
  (1801, ⟨0, 2, [], []⟩),
  (1993, ⟨0, 2, [], []⟩),
  (14281, ⟨0, 4, [], [(727, 1692)]⟩),
  (219721, ⟨0, 4, [], [(443, 2256)]⟩),
  (1793161, ⟨0, 5, [], [(157, 3028)]⟩),
  (606819449156338057, ⟨0, 2, [], [(778986167, 3240)]⟩),
  (1050148826719336195721, ⟨0, 2, [], [(173, 2440)]⟩)]

private def bucket10 : List (ℕ × Row) := []

private def bucket11 : List (ℕ × Row) := [(11, ⟨75220, 36, [(6, ⟨[45319], 1, 0⟩), (10, ⟨[15797, 1806113], 1, 0⟩), (12, ⟨[3158528101], 1, 0⟩), (16, ⟨[50544702849929377], 1, 0⟩), (18, ⟨[6115909044841454629], 1, 0⟩), (22, ⟨[], 108013298342006920657, 1860⟩), (28, ⟨[303309617049998388989376043, 523], 1, 0⟩), (30, ⟨[], 19194342495775048050414684129181, 2908⟩)], []⟩),
  (139, ⟨4, 27, [(4, ⟨[9170881], 1, 0⟩), (6, ⟨[87683177, 2857], 1, 0⟩), (10, ⟨[13627953404099290499], 1, 0⟩), (12, ⟨[6449], 8124954544332435409289, 2036⟩), (16, ⟨[], 19560165178137036206087495923461281, 3188⟩), (18, ⟨[], 901961697868223571689299543525526039, 3344⟩), (22, ⟨[], 6133854690300195978932877329503506178292181307, 4256⟩), (24, ⟨[9170881], 1, 0⟩)], []⟩),
  (331, ⟨4, 22, [(6, ⟨[604842197, 2180921], 1, 0⟩), (10, ⟨[703207451121161180833], 1, 0⟩), (12, ⟨[], 32732118109864405795854003701, 2652⟩), (16, ⟨[], 67830275161005444367425472761751089371, 3516⟩), (18, ⟨[], 2281486702512879669534227181923814808490872549, 4216⟩)], [(4271, 3352)]⟩),
  (523, ⟨4, 7, [(4, ⟨[], 21472771, 680⟩), (6, ⟨[], 20504128695797293, 1516⟩)], [(11, 248)]⟩),
  (587, ⟨4, 5, [(2, ⟨[631], 1, 0⟩), (4, ⟨[], 10811854811, 932⟩)], []⟩),
  (907, ⟨0, 3, [], []⟩),
  (971, ⟨4, 3, [(2, ⟨[919], 1, 0⟩)], []⟩),
  (1163, ⟨0, 3, [(2, ⟨[1353733], 1, 0⟩)], []⟩),
  (1291, ⟨0, 2, [], []⟩),
  (1483, ⟨0, 2, [], []⟩),
  (1867, ⟨0, 2, [], []⟩),
  (1931, ⟨0, 2, [], []⟩),
  (2251, ⟨0, 2, [], []⟩),
  (2699, ⟨0, 5, [(4, ⟨[], 155674721861, 1040⟩)], [(43, 1264)]⟩),
  (3019, ⟨4, 10, [(4, ⟨[2551], 855641, 548⟩), (6, ⟨[11257], 947635978222403, 1392⟩)], [(239, 3408)]⟩),
  (8011, ⟨4, 10, [(6, ⟨[], 709205509254418541, 1660⟩)], [(89, 4048)]⟩),
  (8971, ⟨0, 2, [], [(409, 492)]⟩),
  (735307, ⟨0, 1, [], [(857, 348)]⟩),
  (7908811, ⟨0, 4, [], [(31, 2780)]⟩),
  (95483851, ⟨0, 4, [], [(233, 2568)]⟩),
  (215227848907, ⟨0, 2, [], [(229, 2396)]⟩),
  (99995282631947, ⟨0, 2, [], [(19, 1844)]⟩)]

private def bucket12 : List (ℕ × Row) := []

private def bucket13 : List (ℕ × Row) := [(13, ⟨62492, 34, [(4, ⟨[30941], 1, 0⟩), (6, ⟨[5229043], 1, 0⟩), (10, ⟨[18041, 859], 1, 0⟩), (12, ⟨[264031], 1803647, 580⟩), (16, ⟨[15798461357509], 1, 0⟩), (18, ⟨[9468940004449], 12865927, 660⟩), (22, ⟨[], 2519545342349331183143, 1988⟩), (24, ⟨[30941], 1, 0⟩), (28, ⟨[], 846041103974872866961, 1944⟩), (30, ⟨[], 8170509011431363408568150369, 2596⟩)], []⟩),
  (269, ⟨1548, 6, [(2, ⟨[151], 1, 0⟩), (4, ⟨[43435141], 1, 0⟩)], []⟩),
  (397, ⟨0, 8, [(4, ⟨[24903325661], 1, 0⟩), (6, ⟨[], 1065704114609, 1116⟩)], []⟩),
  (461, ⟨4, 7, [(2, ⟨[571], 1, 0⟩), (6, ⟨[9619414659135667], 1, 0⟩)], []⟩),
  (653, ⟨4, 5, [(4, ⟨[534027881], 1, 0⟩)], []⟩),
  (1229, ⟨0, 3, [], []⟩),
  (1549, ⟨0, 2, [], []⟩),
  (1613, ⟨0, 2, [], []⟩),
  (1741, ⟨0, 2, [], []⟩),
  (1933, ⟨0, 2, [], []⟩),
  (1997, ⟨0, 2, [], []⟩),
  (5581, ⟨0, 15, [(1, ⟨[2791], 1, 0⟩), (6, ⟨[30223862073379814571187], 1, 0⟩), (10, ⟨[], 29322301079715516700458494403797892911, 3484⟩), (12, ⟨[], 6023215009534896223606007151546520223941, 3700⟩)], [(53, 5500)]⟩),
  (17293, ⟨4, 12, [(4, ⟨[384481], 232611722621, 1056⟩), (6, ⟨[], 26745280894946221262915443, 2364⟩), (10, ⟨[], 217438200001868983714525970991485987709613, 3844⟩)], [(131, 5020)]⟩),
  (19853, ⟨0, 1, [], [(311, 308)]⟩),
  (522061, ⟨0, 9, [(1, ⟨[], 261031, 500⟩)], [(67, 5436)]⟩),
  (1191373, ⟨0, 1, [], [(1091, 116)]⟩),
  (5336717, ⟨0, 6, [(2, ⟨[70671349069], 1, 0⟩), (4, ⟨[811141785630879065603160541], 1, 0⟩)], [(23, 4052)]⟩),
  (43355341, ⟨0, 2, [], [(271, 872)]⟩),
  (70671349069, ⟨0, 3, [], [(5336717, 2624)]⟩),
  (81042426245204504653, ⟨0, 2, [], [(149, 3284)]⟩)]

private def bucket14 : List (ℕ × Row) := []

private def bucket15 : List (ℕ × Row) := [(79, ⟨6156, 22, [(4, ⟨[39449441], 1, 0⟩), (6, ⟨[337, 2017, 1289], 1, 0⟩), (10, ⟨[1750258119644519], 1, 0⟩), (12, ⟨[], 4603776500495323586917, 2012⟩), (16, ⟨[], 22632301735946234172923888087, 2636⟩), (18, ⟨[], 14548564098806166089741452511749681, 3176⟩)], []⟩),
  (271, ⟨8, 12, [(6, ⟨[43355341], 9170197, 644⟩), (10, ⟨[], 1047564066355114845263, 1952⟩)], []⟩),
  (463, ⟨0, 7, [(4, ⟨[52274161], 1, 0⟩)], []⟩),
  (719, ⟨4, 4, [(2, ⟨[1063], 1, 0⟩)], []⟩),
  (911, ⟨4, 16, [(2, ⟨[830833], 1, 0⟩), (8, ⟨[830833], 1, 0⟩), (10, ⟨[], 5882825302415039208094793083, 2580⟩), (12, ⟨[], 506685755999483649233531029001, 2760⟩)], [(19, 4080)]⟩),
  (1039, ⟨0, 3, [], []⟩),
  (1103, ⟨0, 3, [], []⟩),
  (1231, ⟨4, 9, [(6, ⟨[], 1487682491, 852⟩)], [(262209281, 2148)]⟩),
  (1423, ⟨0, 2, [], []⟩),
  (1487, ⟨0, 2, [], []⟩),
  (1871, ⟨0, 2, [], []⟩),
  (1999, ⟨0, 2, [], []⟩),
  (2063, ⟨0, 2, [], []⟩),
  (4751, ⟨0, 2, [], [(5113, 468)]⟩),
  (510031, ⟨0, 3, [], [(349, 1304)]⟩),
  (3144079, ⟨0, 4, [], [(173, 2744)]⟩),
  (55918991, ⟨0, 1, [], [(499, 520)]⟩),
  (947963087, ⟨0, 3, [(2, ⟨[], 898634015262532657, 1668⟩)], [(227, 2168)]⟩),
  (4338835663, ⟨0, 4, [], [(181, 3960)]⟩),
  (143554218709131407, ⟨0, 2, [], [(71, 2460)]⟩)]

private def bucket16 : List (ℕ × Row) := []

private def bucket17 : List (ℕ × Row) := [(337, ⟨0, 16, [(4, ⟨[12936304421], 1, 0⟩), (10, ⟨[], 16213140929946203, 1504⟩), (12, ⟨[], 27240955869185977999717065859, 2644⟩)], [(79, 1676)]⟩),
  (401, ⟨0, 8, [(6, ⟨[], 426503616659, 1080⟩)], []⟩),
  (593, ⟨4, 5, [(2, ⟨[2161], 1, 0⟩), (4, ⟨[56277101], 1, 0⟩)], []⟩),
  (977, ⟨0, 3, [], []⟩),
  (1297, ⟨0, 2, [], []⟩),
  (1361, ⟨0, 2, [], []⟩),
  (1489, ⟨0, 2, [], []⟩),
  (1553, ⟨0, 2, [], []⟩),
  (1873, ⟨0, 2, [], []⟩),
  (2129, ⟨0, 3, [(2, ⟨[4534771], 1, 0⟩)], [(23, 344)]⟩),
  (183569, ⟨8, 4, [(2, ⟨[], 2592135487, 872⟩)], [(191, 1992)]⟩),
  (292561, ⟨0, 8, [(6, ⟨[], 688306226466406670842286517497, 2772⟩)], [(23, 4344)]⟩),
  (628561, ⟨0, 3, [], [(93853931, 1712)]⟩),
  (13080080081, ⟨4, 2, [], [(5113, 2152)]⟩),
  (37226181521, ⟨0, 1, [], [(439, 920)]⟩),
  (64141071121, ⟨0, 1, [], [(503, 504)]⟩),
  (1855860368209, ⟨0, 3, [], [(37, 3292)]⟩),
  (8224356155341457, ⟨0, 3, [(2, ⟨[], 54122137740931733949577, 2112⟩)], [(97, 4192)]⟩),
  (52198426022458982993, ⟨0, 2, [], [(181, 3000)]⟩),
  (62065212901958868055012327674641, ⟨0, 1, [], [(97, 3348)]⟩)]

private def bucket18 : List (ℕ × Row) := []

private def bucket19 : List (ℕ × Row) := [(19, ⟨40312, 34, [(4, ⟨[911], 1, 0⟩), (6, ⟨[70841], 1, 0⟩), (10, ⟨[62060021], 104281, 464⟩), (12, ⟨[133338869], 1, 0⟩), (16, ⟨[99995282631947], 3044803, 600⟩), (18, ⟨[109912203092239643840221], 1, 0⟩), (22, ⟨[], 22032686660724825185699, 2076⟩), (24, ⟨[911], 1, 0⟩), (28, ⟨[], 49020077085866095408697255245043, 2944⟩), (30, ⟨[], 243270318891483838103593381595151809701, 3568⟩)], []⟩),
  (83, ⟨3552, 32, [(2, ⟨[367], 1, 0⟩), (4, ⟨[48037081], 1, 0⟩), (6, ⟨[11411291417], 1, 0⟩), (8, ⟨[367], 1, 0⟩), (10, ⟨[15991874273], 75527, 452⟩), (12, ⟨[43580447, 1249], 1987683486647, 1140⟩), (14, ⟨[367], 1, 0⟩), (16, ⟨[8161], 1221859590609954454331, 1960⟩), (18, ⟨[11933], 443158482123528695131558369, 2476⟩), (20, ⟨[367], 1, 0⟩), (22, ⟨[], 35717776412461579780294661897628959210459, 3768⟩), (24, ⟨[48037081], 1, 0⟩), (26, ⟨[367], 1, 0⟩), (28, ⟨[], 548846408341430561173644534233476209064433838750797161, 4996⟩), (30, ⟨[], 12157565617569502044775682303326101621366188794708172483, 5120⟩)], []⟩),
  (211, ⟨4, 16, [(10, ⟨[3693170746409441903], 1, 0⟩), (12, ⟨[], 59728461534428847978185603, 2396⟩)], []⟩),
  (467, ⟨4, 7, [(2, ⟨[11503], 1, 0⟩), (4, ⟨[3409261], 1, 0⟩), (6, ⟨[], 23151860995733, 1240⟩)], []⟩),
  (659, ⟨0, 5, [(2, ⟨[33457], 1, 0⟩), (4, ⟨[], 993821, 556⟩)], []⟩),
  (787, ⟨0, 4, [], []⟩),
  (1171, ⟨0, 3, [], []⟩),
  (1427, ⟨0, 2, [], []⟩),
  (1619, ⟨0, 2, [], []⟩),
  (1747, ⟨0, 2, [], []⟩),
  (1811, ⟨0, 2, [], []⟩),
  (2003, ⟨0, 2, [], []⟩),
  (2131, ⟨0, 2, [], []⟩),
  (4051, ⟨0, 2, [], [(797, 428)]⟩),
  (4691, ⟨0, 2, [], [(59, 244)]⟩),
  (6163, ⟨0, 5, [(4, ⟨[], 1847515585661, 1140⟩)], [(39449441, 1536)]⟩),
  (627091, ⟨0, 7, [(6, ⟨[], 2096940470909067558575566985954393, 3096⟩)], [(107, 3796)]⟩),
  (130298323, ⟨0, 2, [], [(277, 1340)]⟩),
  (1214826131, ⟨8, 4, [(2, ⟨[5881], 32508283, 696⟩)], [(107, 3364)]⟩),
  (2157039208787, ⟨0, 2, [], [(283, 2396)]⟩),
  (9685006281551157807362016979, ⟨0, 1, [], [(197, 1040)]⟩)]

private def bucket20 : List (ℕ × Row) := []

private def bucket21 : List (ℕ × Row) := [(149, ⟨4, 25, [(4, ⟨[691, 2861], 1, 0⟩), (6, ⟨[11016462577051], 1, 0⟩), (10, ⟨[81042426245204504653], 1, 0⟩), (12, ⟨[120547934639675608922684101], 1, 0⟩), (16, ⟨[59416196556663663338167408436938801], 1, 0⟩), (18, ⟨[], 642522639919381388100659831811241267, 3328⟩), (22, ⟨[], 13833261925446870758906494404386428658340416933, 4288⟩), (24, ⟨[691], 1, 0⟩)], []⟩),
  (277, ⟨0, 13, [(4, ⟨[5908670381], 1, 0⟩), (6, ⟨[130298323], 119981, 472⟩), (10, ⟨[], 39837637452925553691341, 2100⟩), (12, ⟨[654310030787252914425733357], 1, 0⟩)], [(4271, 364)]⟩),
  (661, ⟨0, 5, [], []⟩),
  (853, ⟨0, 4, [], []⟩),
  (1109, ⟨0, 3, [(2, ⟨[967], 1, 0⟩)], []⟩),
  (1237, ⟨0, 3, [], []⟩),
  (1301, ⟨4, 11, [(2, ⟨[1699, 997], 1, 0⟩), (6, ⟨[], 3891627558182981, 1448⟩), (8, ⟨[1699], 1, 0⟩), (10, ⟨[], 93125252803846423904024227, 2412⟩)], [(163, 2796)]⟩),
  (1429, ⟨0, 2, [], []⟩),
  (1493, ⟨0, 2, [], []⟩),
  (1621, ⟨0, 7, [(6, ⟨[], 86036678157556057, 1572⟩)], [(307, 1652)]⟩),
  (1877, ⟨0, 2, [], []⟩),
  (2069, ⟨0, 2, [], []⟩),
  (3541, ⟨0, 5, [], [(59, 1568)]⟩),
  (6037, ⟨0, 3, [], [(509, 1060)]⟩),
  (128341, ⟨0, 5, [], [(70841, 2360)]⟩),
  (211093, ⟨0, 7, [(4, ⟨[], 180511427344192836391, 1884⟩)], [(131, 3628)]⟩),
  (684757, ⟨0, 1, [], [(827, 384)]⟩),
  (1768661, ⟨0, 3, [(2, ⟨[], 13660102627, 940⟩)], [(433, 1720)]⟩),
  (11552213, ⟨4, 4, [(2, ⟨[], 219857721169, 1052⟩)], [(199, 2556)]⟩),
  (28792661, ⟨0, 5, [], [(73, 3664)]⟩),
  (85581973, ⟨0, 6, [(4, ⟨[], 4876817432403944598537222406951, 2852⟩)], [(991, 4540)]⟩),
  (604842197, ⟨4, 4, [(2, ⟨[], 365834083876629007, 1632⟩)], [(331, 3500)]⟩),
  (2229158741, ⟨0, 1, [], [(607, 188)]⟩),
  (43713558101, ⟨0, 1, [], [(457, 688)]⟩),
  (145159381141, ⟨0, 1, [], [(617, 160)]⟩),
  (1208179545301, ⟨0, 3, [], [(193, 2860)]⟩),
  (63371133947133537493, ⟨0, 2, [], [(7960598843, 3332)]⟩)]

private def bucket22 : List (ℕ × Row) := []

private def bucket23 : List (ℕ × Row) := [(23, ⟨32020, 34, [(4, ⟨[292561], 1, 0⟩), (6, ⟨[5336717], 1, 0⟩), (10, ⟨[3937230404603], 1, 0⟩), (12, ⟨[480393499], 47691619, 712⟩), (16, ⟨[62246266355102810647], 1, 0⟩), (18, ⟨[2129], 1593054163875287385497, 1972⟩), (22, ⟨[], 1597216194112486480522357, 2248⟩), (24, ⟨[292561], 1, 0⟩), (28, ⟨[], 346361707161442899450733625059757, 3024⟩), (30, ⟨[], 74325910099840061343679988572167405743833, 3800⟩)], []⟩),
  (151, ⟨4, 30, [(6, ⟨[7960598843, 1499], 1, 0⟩), (10, ⟨[14864609], 18145704541823, 1232⟩), (12, ⟨[141451988078598368963321713], 1, 0⟩), (16, ⟨[], 73538851834886948286116255722820417, 3240⟩), (18, ⟨[], 551384202790942883219906855223948809, 3324⟩), (22, ⟨[], 159764764739136995908858213297392839887603, 3832⟩), (28, ⟨[], 10333327940128053377465393536117755205850522803739374960650929, 5672⟩)], [(59, 396), (269, 1032)]⟩),
  (599, ⟨0, 5, [(4, ⟨[], 5278271, 624⟩)], []⟩),
  (727, ⟨0, 12, [(4, ⟨[14281], 19587401, 676⟩), (6, ⟨[19481464031], 1, 0⟩), (10, ⟨[], 3754474972017656226859415227, 2564⟩)], [(281, 2440)]⟩),
  (919, ⟨0, 4, [], [(971, 220)]⟩),
  (983, ⟨4, 3, [(2, ⟨[9391], 1, 0⟩)], []⟩),
  (1303, ⟨0, 5, [(4, ⟨[], 15326501, 668⟩)], [(359, 688)]⟩),
  (1367, ⟨0, 2, [], []⟩),
  (1559, ⟨0, 2, [], []⟩),
  (1879, ⟨0, 2, [], []⟩),
  (9431, ⟨0, 9, [(6, ⟨[], 175169362072364437, 1600⟩)], [(173, 3404)]⟩),
  (30103, ⟨0, 10, [(4, ⟨[5695679040941], 1, 0⟩), (6, ⟨[], 242624280173460781009, 1896⟩)], [(173, 4340)]⟩),
  (208097431, ⟨0, 1, [], [(547, 108)]⟩),
  (3664405207, ⟨0, 4, [], [(43, 3884)]⟩),
  (6114099671, ⟨0, 1, [], [(509, 484)]⟩),
  (1274564409623, ⟨0, 1, [], [(307, 1124)]⟩),
  (62246266355102810647, ⟨0, 2, [], [(23, 2604)]⟩),
  (26550464126812634441687, ⟨0, 1, [], [(239, 1384)]⟩),
  (398341412240537151131351, ⟨0, 1, [], [(229, 1392)]⟩)]

private def bucket24 : List (ℕ × Row) := []

private def bucket25 : List (ℕ × Row) := [(89, ⟨4936, 22, [(2, ⟨[8011], 1, 0⟩), (4, ⟨[701, 691], 1, 0⟩), (6, ⟨[502628805631], 1, 0⟩), (8, ⟨[8011], 1, 0⟩), (10, ⟨[16912503169], 2530067, 592⟩), (12, ⟨[29785404613009501], 1, 0⟩), (14, ⟨[8011], 1, 0⟩), (16, ⟨[], 38319879329876787695150038009, 2656⟩), (18, ⟨[], 124144491546329200451312931487339291, 3264⟩), (20, ⟨[8011], 1, 0⟩)], []⟩),
  (281, ⟨4, 12, [(2, ⟨[727], 1, 0⟩), (8, ⟨[727], 1, 0⟩), (10, ⟨[], 3080431016586387089431411, 2276⟩)], []⟩),
  (409, ⟨4, 8, [(4, ⟨[8971], 44041, 428⟩), (6, ⟨[], 48063373, 712⟩)], []⟩),
  (601, ⟨0, 5, [], []⟩),
  (857, ⟨0, 4, [(2, ⟨[735307], 1, 0⟩)], []⟩),
  (1049, ⟨0, 3, [(2, ⟨[439], 1, 0⟩)], []⟩),
  (1433, ⟨0, 2, [], []⟩),
  (1753, ⟨0, 2, [], []⟩),
  (2137, ⟨0, 2, [], []⟩),
  (2393, ⟨0, 2, [], [(48037081, 100)]⟩),
  (3673, ⟨0, 1, [], [(1151, 72)]⟩),
  (5209, ⟨0, 2, [], [(433, 300)]⟩),
  (28057, ⟨4, 10, [(4, ⟨[12421], 26383494491, 968⟩)], [(167, 4520)]⟩),
  (552793, ⟨0, 1, [], [(743, 508)]⟩),
  (48037081, ⟨0, 7, [(1, ⟨[2393], 1, 0⟩)], [(83, 5712)]⟩),
  (11411291417, ⟨4, 5, [(2, ⟨[156841], 86123299, 736⟩), (4, ⟨[], 37597818199417207659191916514063308391, 3492⟩)], [(83, 5304)]⟩),
  (100648118041, ⟨0, 1, [], [(563, 308)]⟩),
  (32147832919817717593, ⟨0, 1, [], [(1783, 1972)]⟩),
  (62779574892815645663533519513, ⟨0, 1, [], [(251, 1080)]⟩)]

private def bucket26 : List (ℕ × Row) := []

private def bucket27 : List (ℕ × Row) := [(283, ⟨4, 16, [(4, ⟨[5064511], 1, 0⟩), (6, ⟨[2157039208787], 1, 0⟩), (10, ⟨[], 554545101166212048751, 1928⟩), (12, ⟨[], 128034808568577646348913, 2148⟩)], [(521, 1020)]⟩),
  (347, ⟨4, 9, [(4, ⟨[46753151], 1, 0⟩), (6, ⟨[44236319], 39577763, 704⟩)], []⟩),
  (859, ⟨4, 6, [(4, ⟨[], 4772771, 620⟩)], [(13, 900)]⟩),
  (1051, ⟨0, 3, [], []⟩),
  (1307, ⟨0, 2, [], []⟩),
  (1499, ⟨0, 2, [], [(151, 120)]⟩),
  (1627, ⟨0, 2, [], []⟩),
  (2011, ⟨0, 2, [], []⟩),
  (2203, ⟨0, 2, [], []⟩),
  (2267, ⟨0, 2, [], []⟩),
  (3931, ⟨0, 3, [], [(617, 756)]⟩),
  (1204507, ⟨0, 1, [], [(1097, 112)]⟩),
  (5076443, ⟨0, 3, [(2, ⟨[], 25770278608693, 1244⟩)], [(223, 1436)]⟩),
  (480393499, ⟨0, 3, [], [(23, 2472)]⟩),
  (11016462577051, ⟨0, 4, [], [(149, 4208)]⟩)]

private def bucket28 : List (ℕ × Row) := []

private def bucket29 : List (ℕ × Row) := [(29, ⟨28852, 2, [], []⟩),
  (157, ⟨1352, 17, [(4, ⟨[1793161], 1, 0⟩), (6, ⟨[1205476469], 1, 0⟩), (10, ⟨[], 321910472390668481, 1628⟩), (12, ⟨[], 17363110560953191417787977, 2344⟩), (16, ⟨[], 137141688616858069571325203831551601, 3268⟩)], []⟩),
  (349, ⟨0, 9, [(4, ⟨[510031], 1, 0⟩), (6, ⟨[1812169199976451], 1, 0⟩)], []⟩),
  (541, ⟨0, 6, [], []⟩),
  (733, ⟨0, 4, [], []⟩),
  (797, ⟨0, 4, [(2, ⟨[4051], 1, 0⟩)], []⟩),
  (1117, ⟨0, 3, [], []⟩),
  (1181, ⟨0, 3, [(2, ⟨[1395943], 1, 0⟩)], []⟩),
  (1373, ⟨0, 2, [], []⟩),
  (1693, ⟨0, 2, [], []⟩),
  (1949, ⟨0, 2, [], []⟩),
  (2141, ⟨0, 2, [], []⟩),
  (2269, ⟨0, 2, [], []⟩),
  (11933, ⟨0, 2, [], [(83, 376)]⟩),
  (17117, ⟨0, 3, [], [(197, 1256)]⟩),
  (30941, ⟨4, 8, [(2, ⟨[14083, 433], 1, 0⟩)], [(13, 3552)]⟩),
  (233437, ⟨4, 7, [(4, ⟨[4113721], 3421080901991, 1164⟩)], [(367, 3680)]⟩),
  (24903325661, ⟨0, 1, [], [(397, 992)]⟩),
  (96427561501, ⟨0, 1, [], [(557, 324)]⟩),
  (251059142817757, ⟨0, 2, [], [(251, 2612)]⟩),
  (29785404613009501, ⟨0, 2, [], [(89, 1976)]⟩),
  (109912203092239643840221, ⟨0, 1, [], [(19, 2176)]⟩),
  (811141785630879065603160541, ⟨0, 1, [], [(5336717, 1192)]⟩)]

private def bucket30 : List (ℕ × Row) := []

private def bucket31 : List (ℕ × Row) := [(31, ⟨21544, 36, [(6, ⟨[917087137], 1, 0⟩), (10, ⟨[150332843], 1, 0⟩), (12, ⟨[7908811], 102912841123, 1024⟩), (16, ⟨[751670559138758105956097], 1, 0⟩), (18, ⟨[571], 88770666332610762169, 1852⟩), (22, ⟨[], 667110388134976008804624141476513, 3052⟩), (28, ⟨[], 157239352376340524231485994405813969, 3272⟩), (30, ⟨[], 568972471024107865287021434301977158534824481, 4160⟩)], []⟩),
  (223, ⟨4, 15, [(4, ⟨[30431], 1, 0⟩), (6, ⟨[5076443, 1709], 1, 0⟩), (10, ⟨[1676483623], 379721, 516⟩), (12, ⟨[], 192301713437249830660141039, 2444⟩)], []⟩),
  (479, ⟨4, 7, [(2, ⟨[5347], 1, 0⟩), (4, ⟨[52753304641], 1, 0⟩), (6, ⟨[], 814027235869, 1104⟩)], []⟩),
  (607, ⟨0, 5, [(4, ⟨[2229158741], 1, 0⟩)], []⟩),
  (863, ⟨0, 4, [], []⟩),
  (991, ⟨8, 24, [(6, ⟨[85581973], 11078936989, 932⟩), (10, ⟨[3614552054510785497940517237], 1, 0⟩), (12, ⟨[76245442970561142995885817173227], 1, 0⟩), (16, ⟨[], 447252277644063885250270822477529928428173, 3872⟩), (18, ⟨[], 4453801665849590448512230498737182143291673202554399, 4804⟩), (22, ⟨[], 4463475802162202365730165345008683689093228430965524623320729, 5640⟩)], [(113, 6548)]⟩),
  (1439, ⟨0, 2, [], []⟩),
  (1567, ⟨0, 2, [], []⟩),
  (1759, ⟨0, 2, [], []⟩),
  (1823, ⟨0, 2, [], []⟩),
  (1951, ⟨0, 9, [(6, ⟨[], 4765137847, 900⟩)], [(113, 2572)]⟩),
  (2143, ⟨0, 2, [], []⟩),
  (2207, ⟨0, 2, [], []⟩),
  (4831, ⟨0, 6, [], [(37140797, 1912)]⟩),
  (5023, ⟨0, 2, [], [(953, 240)]⟩),
  (30431, ⟨0, 6, [], [(223, 2736)]⟩),
  (264031, ⟨0, 4, [], [(13, 2024)]⟩),
  (598303, ⟨0, 1, [], [(773, 460)]⟩),
  (43580447, ⟨4, 4, [(2, ⟨[], 28347095586571, 1248⟩)], [(83, 2876)]⟩),
  (44236319, ⟨0, 1, [], [(347, 72)]⟩),
  (19481464031, ⟨0, 2, [], [(727, 1760)]⟩),
  (13625956967612438879, ⟨0, 1, [], [(241, 924)]⟩),
  (434995922491317607327, ⟨0, 1, [], [(465900166691, 448)]⟩)]

private def bucket32 : List (ℕ × Row) := []

private def bucket33 : List (ℕ × Row) := [(97, ⟨1892, 32, [(4, ⟨[262321], 1, 0⟩), (6, ⟨[20241187, 967], 1, 0⟩), (10, ⟨[837197335075000483], 1, 0⟩), (12, ⟨[8224356155341457], 1, 0⟩), (16, ⟨[62065212901958868055012327674641], 1, 0⟩), (18, ⟨[], 27246376531261652103280501613899, 2920⟩), (22, ⟨[], 1099969889942338651814361473424613507172281, 3908⟩), (24, ⟨[262321], 1, 0⟩), (28, ⟨[], 43063473855579661053230277441618438645892773629932925021, 5172⟩), (30, ⟨[], 405184225507149030849843680448187889219205107084038891522687, 5544⟩)], []⟩),
  (353, ⟨4, 9, [(2, ⟨[6577], 1, 0⟩), (4, ⟨[3706621], 1, 0⟩), (6, ⟨[1940350890330343], 1, 0⟩), (8, ⟨[6577], 1, 0⟩)], []⟩),
  (673, ⟨4, 9, [(4, ⟨[421], 192811, 488⟩)], [(1601, 1212)]⟩),
  (929, ⟨0, 3, [(2, ⟨[5503], 1, 0⟩)], []⟩),
  (1249, ⟨0, 3, [], [(83, 60)]⟩),
  (1697, ⟨0, 2, [], []⟩),
  (1889, ⟨0, 2, [], []⟩),
  (2017, ⟨4, 6, [(4, ⟨[], 617341, 536⟩)], [(79, 1532)]⟩),
  (2081, ⟨0, 2, [], []⟩),
  (2273, ⟨0, 2, [], []⟩),
  (8161, ⟨0, 4, [], [(83, 1304)]⟩),
  (13537, ⟨0, 4, [], [(419, 1428)]⟩),
  (30241, ⟨0, 4, [], [(10303, 1820)]⟩),
  (384481, ⟨0, 4, [], [(17293, 2208)]⟩),
  (1806113, ⟨0, 2, [], [(11, 1256)]⟩),
  (2961121, ⟨0, 3, [], [(317, 1564)]⟩),
  (14864609, ⟨0, 5, [(4, ⟨[], 38412134293819317956818211, 2376⟩)], [(151, 3400)]⟩),
  (39449441, ⟨4, 5, [(2, ⟨[6163], 140521, 476⟩)], [(79, 3628)]⟩),
  (917087137, ⟨0, 5, [(4, ⟨[], 707363113097541065394066657400343621, 3332⟩)], [(31, 4756)]⟩),
  (3276517921, ⟨0, 3, [], [(239, 2904)]⟩),
  (15991874273, ⟨0, 4, [], [(83, 4036)]⟩),
  (9468940004449, ⟨0, 1, [], [(13, 1232)]⟩),
  (50544702849929377, ⟨0, 2, [], [(11, 2216)]⟩),
  (703207451121161180833, ⟨0, 2, [], [(331, 3188)]⟩),
  (298001434996696772340986314384801, ⟨0, 1, [], [(107, 1204)]⟩)]

private def bucket34 : List (ℕ × Row) := []

private def bucket35 : List (ℕ × Row) := [(163, ⟨4, 22, [(4, ⟨[1301, 1601], 1, 0⟩), (6, ⟨[18871143464293], 1, 0⟩), (10, ⟨[579189657172292026411], 1, 0⟩), (12, ⟨[], 353935270032444417543418921, 2468⟩), (16, ⟨[], 1045385229073696091726753742628399, 3068⟩), (18, ⟨[], 6638186796150908519200060724906649994573, 3704⟩)], []⟩),
  (227, ⟨0, 15, [(2, ⟨[709], 1, 0⟩), (4, ⟨[2666986681], 1, 0⟩), (6, ⟨[947963087], 1, 0⟩), (8, ⟨[709], 1, 0⟩), (10, ⟨[], 61879224489115597301, 1840⟩), (12, ⟨[], 63305062436853931201, 1840⟩), (14, ⟨[709], 1, 0⟩)], []⟩),
  (419, ⟨4, 8, [(2, ⟨[13537], 1, 0⟩), (4, ⟨[996625831], 1, 0⟩), (6, ⟨[713406215047], 1, 0⟩)], []⟩),
  (547, ⟨0, 6, [(4, ⟨[431, 208097431], 1, 0⟩)], []⟩),
  (739, ⟨0, 4, [], []⟩),
  (1123, ⟨0, 3, [], []⟩),
  (1187, ⟨0, 3, [], []⟩),
  (1571, ⟨0, 2, [], []⟩),
  (1699, ⟨0, 6, [(4, ⟨[], 18486413651, 952⟩)], [(1301, 1528)]⟩),
  (2083, ⟨0, 5, [(4, ⟨[28070044711], 1, 0⟩)], [(449, 1288)]⟩),
  (2531, ⟨0, 4, [], [(107, 1100)]⟩),
  (5347, ⟨0, 4, [], [(479, 1168)]⟩),
  (20241187, ⟨4, 7, [(4, ⟨[], 1120844070837654791899961, 2236⟩)], [(97, 5344)]⟩),
  (52379047267, ⟨0, 3, [], [(61, 3132)]⟩),
  (465900166691, ⟨0, 3, [(2, ⟨[434995922491317607327], 1, 0⟩)], [(179, 2928)]⟩),
  (555085255645420259, ⟨0, 3, [], [(113, 4800)]⟩),
  (837197335075000483, ⟨0, 3, [], [(97, 4612)]⟩),
  (25061845458479893445539, ⟨0, 2, [], [(131, 2768)]⟩)]

private def bucket36 : List (ℕ × Row) := []

private def bucket37 : List (ℕ × Row) := [(37, ⟨17816, 30, [(4, ⟨[4271], 1, 0⟩), (6, ⟨[37140797], 1, 0⟩), (10, ⟨[1855860368209], 1, 0⟩), (12, ⟨[6765811783780036261], 1, 0⟩), (16, ⟨[613], 20685514809952653407837, 2072⟩), (18, ⟨[], 17359221971967836881896586927, 2624⟩), (22, ⟨[], 692212272557557726349195515994581, 3052⟩), (24, ⟨[4271], 1, 0⟩), (28, ⟨[], 358254435586854489522308696526647569025677, 3864⟩)], []⟩),
  (101, ⟨3324, 24, [(2, ⟨[10303], 1, 0⟩), (6, ⟨[15100497917], 1, 0⟩), (8, ⟨[10303], 1, 0⟩), (10, ⟨[2585122674619], 1876403, 580⟩), (12, ⟨[2891083442729], 60919, 444⟩), (16, ⟨[], 495524866683236613273561451103, 2760⟩), (18, ⟨[], 170902383709652215219813338051451, 2996⟩), (20, ⟨[10303], 1, 0⟩), (22, ⟨[], 2674814932656234398364682705905741356866709, 3944⟩)], []⟩),
  (229, ⟨4, 16, [(4, ⟨[251101831], 1, 0⟩), (6, ⟨[215227848907], 1, 0⟩), (10, ⟨[398341412240537151131351], 1, 0⟩), (12, ⟨[], 20889421999306008742479178021, 2632⟩)], [(53, 264)]⟩),
  (293, ⟨8, 11, [(2, ⟨[86143], 1, 0⟩), (4, ⟨[17911], 412891, 520⟩), (6, ⟨[2197609], 6718489, 632⟩), (8, ⟨[86143], 1, 0⟩), (10, ⟨[210988204328838971959], 1, 0⟩)], []⟩),
  (421, ⟨0, 10, [], [(673, 756)]⟩),
  (613, ⟨0, 6, [(4, ⟨[53551], 1, 0⟩)], [(37, 216)]⟩),
  (677, ⟨0, 5, [(2, ⟨[459007], 1, 0⟩), (4, ⟨[], 193811, 488⟩)], []⟩),
  (997, ⟨4, 7, [(4, ⟨[], 461955121, 804⟩), (6, ⟨[], 983120539989861547, 1672⟩)], [(1301, 1248)]⟩),
  (1061, ⟨0, 3, [], []⟩),
  (1381, ⟨0, 2, [], []⟩),
  (1637, ⟨0, 2, [], []⟩),
  (2213, ⟨0, 2, [], []⟩),
  (8933, ⟨0, 2, [], [(137, 348)]⟩),
  (19301, ⟨0, 9, [(6, ⟨[], 1782803049176515245950183, 2252⟩)], [(167, 4044)]⟩),
  (77053541, ⟨0, 1, [], [(577, 268)]⟩),
  (351837221, ⟨0, 3, [(2, ⟨[], 1135682848007707, 1400⟩)], [(709, 1880)]⟩),
  (1445413861, ⟨0, 5, [], [(1723, 3908)]⟩),
  (3158528101, ⟨0, 3, [], [(11, 2656)]⟩),
  (11488911589, ⟨0, 2, [], [(233, 2064)]⟩),
  (12936304421, ⟨0, 3, [(2, ⟨[], 167347972085720449663, 1880⟩)], [(337, 3072)]⟩),
  (18871143464293, ⟨0, 3, [], [(163, 3704)]⟩),
  (6115909044841454629, ⟨0, 1, [], [(11, 1992)]⟩),
  (6765811783780036261, ⟨0, 2, [], [(37, 2960)]⟩)]

private def bucket38 : List (ℕ × Row) := []

private def bucket39 : List (ℕ × Row) := [(103, ⟨1128, 33, [(4, ⟨[10332211], 1, 0⟩), (6, ⟨[585604027], 1, 0⟩), (10, ⟨[24837228904511], 1, 0⟩), (12, ⟨[313], 4599804903375193615897, 2012⟩), (18, ⟨[], 1719123581448138027562643544243028633, 3368⟩), (22, ⟨[], 382096079363662483730835826588152283, 3308⟩), (24, ⟨[10332211], 1, 0⟩), (28, ⟨[], 1493658648664006489393998788649990081056477, 3920⟩), (30, ⟨[], 2451059162083676616472308112358774921203735525684331027359273, 5616⟩)], []⟩),
  (167, ⟨4, 22, [(2, ⟨[28057], 1, 0⟩), (4, ⟨[19301], 1, 0⟩), (6, ⟨[31130721917, 701], 1, 0⟩), (8, ⟨[28057], 1, 0⟩), (10, ⟨[1940599], 1, 0⟩), (12, ⟨[], 473375783427855652553947921, 2480⟩), (14, ⟨[28057], 1, 0⟩), (16, ⟨[], 67575223230561311592283823, 2400⟩), (18, ⟨[], 10268449314768133715916636356439123166297, 3720⟩), (20, ⟨[28057], 1, 0⟩)], []⟩),
  (359, ⟨4, 9, [(4, ⟨[16656709681], 1, 0⟩), (6, ⟨[1303], 1, 0⟩)], []⟩),
  (487, ⟨4, 6, [(4, ⟨[2573621], 1, 0⟩)], []⟩),
  (743, ⟨4, 4, [(2, ⟨[552793], 1, 0⟩)], []⟩),
  (1063, ⟨0, 5, [(4, ⟨[], 989955251, 836⟩)], [(719, 548)]⟩),
  (1319, ⟨0, 2, [], []⟩),
  (1447, ⟨0, 2, [], []⟩),
  (1511, ⟨0, 2, [], []⟩),
  (1831, ⟨0, 2, [], []⟩),
  (2087, ⟨0, 2, [], []⟩),
  (2791, ⟨0, 3, [], [(5581, 456)]⟩),
  (126631, ⟨0, 2, [], [(389, 1036)]⟩),
  (1395943, ⟨0, 1, [], [(1181, 52)]⟩),
  (996625831, ⟨0, 1, [], [(419, 872)]⟩),
  (1676483623, ⟨0, 1, [], [(223, 720)]⟩),
  (28070044711, ⟨0, 1, [], [(2083, 276)]⟩),
  (1750258119644519, ⟨0, 2, [], [(79, 2420)]⟩),
  (1940350890330343, ⟨0, 1, [], [(353, 732)]⟩),
  (47834644354838156839, ⟨0, 2, [], [(127, 2796)]⟩),
  (362759437743508955104646759, ⟨0, 1, [], [(61, 1236)]⟩)]

private def bucket40 : List (ℕ × Row) := []

private def bucket41 : List (ℕ × Row) := [(41, ⟨15380, 30, [(2, ⟨[1723], 1, 0⟩), (6, ⟨[113229229], 1, 0⟩), (8, ⟨[1723], 1, 0⟩), (10, ⟨[4499415031], 132947, 476⟩), (12, ⟨[17615988547], 110969, 468⟩), (16, ⟨[], 65353006687519380705093457, 2400⟩), (18, ⟨[], 8759939737000245511941799, 2320⟩), (20, ⟨[1723], 1, 0⟩), (22, ⟨[], 10919610054116823386575609431067, 2884⟩), (26, ⟨[1723], 1, 0⟩), (28, ⟨[], 71613420061852753096102806653829320929859, 3800⟩)], []⟩),
  (233, ⟨4, 15, [(4, ⟨[95483851], 1, 0⟩), (6, ⟨[11488911589], 1, 0⟩), (10, ⟨[], 20592037022359530080981, 2072⟩), (12, ⟨[], 8906195099362022915492443, 2320⟩)], []⟩),
  (617, ⟨4, 5, [(2, ⟨[3931], 1, 0⟩), (4, ⟨[145159381141], 1, 0⟩)], []⟩),
  (809, ⟨0, 4, [], []⟩),
  (937, ⟨0, 6, [(4, ⟨[], 91525691, 740⟩)], [(1259, 724)]⟩),
  (1129, ⟨0, 3, [], []⟩),
  (1193, ⟨0, 3, [(2, ⟨[1424443], 1, 0⟩)], []⟩),
  (1321, ⟨0, 2, [], []⟩),
  (2089, ⟨0, 2, [], []⟩),
  (2153, ⟨0, 2, [], []⟩),
  (2281, ⟨0, 2, [], []⟩),
  (2857, ⟨0, 7, [(4, ⟨[], 66648901959701, 1284⟩)], [(139, 2156)]⟩),
  (156841, ⟨0, 5, [], [(11411291417, 2428)]⟩),
  (2197609, ⟨0, 1, [], [(293, 632)]⟩),
  (3500201, ⟨0, 8, [(2, ⟨[28411, 238639], 1, 0⟩), (6, ⟨[], 1838899655129319885229541111772954904207, 3652⟩)], [(43, 5556)]⟩),
  (87683177, ⟨4, 3, [(2, ⟨[], 309804289, 788⟩)], [(139, 2480)]⟩),
  (201261481, ⟨0, 4, [], [(691, 3388)]⟩),
  (534027881, ⟨0, 1, [], [(653, 76)]⟩),
  (2891083442729, ⟨0, 2, [], [(101, 1948)]⟩),
  (73467869634582697, ⟨0, 1, [], [(647, 796)]⟩)]

private def bucket42 : List (ℕ × Row) := []

private def bucket43 : List (ℕ × Row) := [(43, ⟨13312, 36, [(4, ⟨[3500201], 1, 0⟩), (10, ⟨[3664405207], 6038099, 628⟩), (12, ⟨[40911050578149780601], 1, 0⟩), (16, ⟨[647], 216177342546567307679383, 2168⟩), (18, ⟨[2699], 99175288689375807257, 1856⟩), (22, ⟨[], 884148445987561332939645066201750893, 3340⟩), (24, ⟨[3500201], 1, 0⟩), (28, ⟨[], 1017855896372638698662525606765955653113, 3628⟩), (30, ⟨[], 1461890523671284075011765886003354761707899297, 4200⟩)], []⟩),
  (107, ⟨3148, 22, [(4, ⟨[627091], 1, 0⟩), (6, ⟨[1214826131], 1, 0⟩), (10, ⟨[2531], 1170978015274541, 1400⟩), (12, ⟨[], 17354493736051281660371, 2068⟩), (16, ⟨[298001434996696772340986314384801], 1, 0⟩), (18, ⟨[], 1458367844971174212254357, 2244⟩)], []⟩),
  (491, ⟨0, 6, [(2, ⟨[6529], 1, 0⟩)], []⟩),
  (619, ⟨0, 5, [(4, ⟨[], 212561, 492⟩)], []⟩),
  (683, ⟨0, 5, [(4, ⟨[], 189340631, 768⟩)], []⟩),
  (811, ⟨0, 5, [], [(941, 252)]⟩),
  (1259, ⟨4, 5, [(2, ⟨[937], 1, 0⟩), (4, ⟨[], 64012601, 724⟩)], [(113, 724)]⟩),
  (1451, ⟨0, 2, [], []⟩),
  (1579, ⟨0, 2, [], []⟩),
  (2027, ⟨0, 2, [], []⟩),
  (579883, ⟨0, 2, [], [(761, 1068)]⟩),
  (93853931, ⟨0, 5, [(2, ⟨[628561], 1, 0⟩)], [(179, 3404)]⟩),
  (150332843, ⟨4, 5, [(2, ⟨[840241], 127473943, 752⟩), (4, ⟨[], 510758361936547368035080662373801, 3040⟩)], [(31, 4120)]⟩),
  (13739597803, ⟨0, 1, [], [(317, 1032)]⟩),
  (4242586390571, ⟨0, 2, [], [(61, 2372)]⟩),
  (32528030679467, ⟨0, 3, [(2, ⟨[], 1058072779884378909726083557, 2512⟩)], [(313, 3468)]⟩),
  (61852291453291, ⟨0, 1, [], [(5107, 732)]⟩),
  (579189657172292026411, ⟨0, 2, [], [(163, 2764)]⟩),
  (303309617049998388989376043, ⟨0, 1, [], [(11, 640)]⟩),
  (607127818287731321660577427051, ⟨0, 1, [], [(61, 856)]⟩),
  (76245442970561142995885817173227, ⟨0, 2, [], [(991, 3564)]⟩)]

private def bucket44 : List (ℕ × Row) := []

private def bucket45 : List (ℕ × Row) := [(109, ⟨2792, 23, [(4, ⟨[24061], 1, 0⟩), (6, ⟨[53306107], 1, 0⟩), (10, ⟨[9967], 23971944503021153, 1520⟩), (12, ⟨[], 2838707974206810175409941, 2272⟩), (16, ⟨[400706797255068758036954693985521], 1, 0⟩), (18, ⟨[1787], 1, 0⟩), (22, ⟨[], 17292468164115937822775139251397028589, 3460⟩)], []⟩),
  (173, ⟨4, 21, [(2, ⟨[30103], 1, 0⟩), (4, ⟨[9431], 95531, 460⟩), (6, ⟨[3144079], 8576317, 644⟩), (8, ⟨[30103], 1, 0⟩), (10, ⟨[1050148826719336195721], 1, 0⟩), (12, ⟨[], 4604380875173944579871833, 2292⟩), (14, ⟨[30103], 1, 0⟩), (16, ⟨[], 576601210794774030777521445754267, 3044⟩), (18, ⟨[], 12135078677104344006949726606153368979, 3448⟩), (20, ⟨[30103], 1, 0⟩)], []⟩),
  (557, ⟨4, 6, [(4, ⟨[96427561501], 1, 0⟩)], []⟩),
  (877, ⟨0, 4, [], []⟩),
  (941, ⟨0, 3, [(2, ⟨[811], 1, 0⟩)], []⟩),
  (1069, ⟨0, 3, [], []⟩),
  (1453, ⟨0, 3, [], [(131, 252)]⟩),
  (1709, ⟨4, 4, [(2, ⟨[], 2922391, 600⟩)], [(223, 804)]⟩),
  (1901, ⟨0, 2, [], []⟩),
  (2029, ⟨0, 2, [], []⟩),
  (2221, ⟨0, 2, [], []⟩),
  (2861, ⟨0, 4, [(2, ⟨[], 430957, 524⟩)], [(149, 968)]⟩),
  (4013, ⟨4, 5, [(4, ⟨[23582627392631], 1, 0⟩)], [(53, 1712)]⟩),
  (19501, ⟨0, 3, [], [(503, 1080)]⟩),
  (60589, ⟨0, 1, [], [(887, 312)]⟩),
  (3409261, ⟨0, 1, [], [(467, 648)]⟩),
  (56277101, ⟨0, 1, [], [(593, 224)]⟩),
  (113229229, ⟨0, 5, [(4, ⟨[], 14943128090790341631100983283831, 2896⟩)], [(41, 4116)]⟩),
  (217869037, ⟨0, 2, [], [(443, 992)]⟩),
  (5908670381, ⟨0, 3, [(2, ⟨[], 456651611803531, 1360⟩)], [(277, 2332)]⟩),
  (19408913261, ⟨0, 2, [], [(373, 1136)]⟩),
  (5695679040941, ⟨0, 2, [], [(30103, 2464)]⟩),
  (126867415853933, ⟨0, 3, [(2, ⟨[], 98744424573342927503113021, 2416⟩)], [(67, 4272)]⟩),
  (54865148032607481054509, ⟨0, 1, [], [(257, 676)]⟩),
  (654310030787252914425733357, ⟨0, 1, [], [(277, 256)]⟩),
  (751410597400064602523400427092397, ⟨0, 1, [], [(67, 3104)]⟩)]

private def bucket46 : List (ℕ × Row) := []

private def bucket47 : List (ℕ × Row) := [(47, ⟨17516, 2, [], []⟩),
  (239, ⟨0, 16, [(2, ⟨[3019], 1, 0⟩), (4, ⟨[3276517921], 1, 0⟩), (8, ⟨[3019], 1, 0⟩), (10, ⟨[26550464126812634441687], 1, 0⟩), (12, ⟨[], 1505656684590852648797983, 2248⟩), (14, ⟨[3019], 1, 0⟩)], [(367, 428)]⟩),
  (367, ⟨8, 31, [(4, ⟨[5885051], 1, 0⟩), (6, ⟨[233437, 92882357], 1, 0⟩), (10, ⟨[1783], 24928392738061853664119, 2080⟩), (12, ⟨[112954068984392784784168156157], 1, 0⟩), (16, ⟨[239], 454406051013462760838522105594576896399, 3592⟩), (18, ⟨[], 14627635688583596304904549227422284256181294097, 4292⟩), (22, ⟨[], 265361792655217113569180781344050306870668083763495831857, 5248⟩), (24, ⟨[5885051], 1, 0⟩), (28, ⟨[], 131492134527525779887434804052965417280162531909825653333340702499851, 6336⟩), (30, ⟨[], 127863386520469286050296750921165585890430098572539918150756136031275240019, 6892⟩)], [(83, 6120)]⟩),
  (431, ⟨4, 8, [(6, ⟨[], 238267, 500⟩)], [(547, 252)]⟩),
  (751, ⟨0, 5, [], [(569, 292)]⟩),
  (1327, ⟨0, 2, [], []⟩),
  (1583, ⟨0, 2, [], []⟩),
  (2287, ⟨0, 2, [], []⟩),
  (4271, ⟨0, 12, [(2, ⟨[331, 277], 1, 0⟩), (8, ⟨[331], 1, 0⟩), (10, ⟨[], 1580041359719490877472554303, 2528⟩)], [(37, 4292)]⟩),
  (9391, ⟨0, 1, [], [(983, 208)]⟩),
  (9967, ⟨0, 3, [], [(109, 1184)]⟩),
  (11503, ⟨0, 3, [], [(467, 1212)]⟩),
  (53551, ⟨0, 1, [], [(613, 388)]⟩),
  (238639, ⟨0, 3, [], [(3500201, 1356)]⟩),
  (398137391, ⟨0, 3, [(2, ⟨[], 601479790507, 1092⟩)], [(257, 2216)]⟩),
  (3703062191, ⟨0, 1, [], [(449, 724)]⟩),
  (153436090543, ⟨0, 3, [], [(73, 3268)]⟩),
  (1890149702927663, ⟨0, 3, [], [(67, 4660)]⟩),
  (1990436931425263, ⟨0, 1, [], [(31130721917, 268)]⟩),
  (3693170746409441903, ⟨0, 1, [], [(211, 1476)]⟩)]

private def bucket48 : List (ℕ × Row) := []

private def bucket49 : List (ℕ × Row) := [(113, ⟨408, 32, [(2, ⟨[991], 1, 0⟩), (4, ⟨[59581, 251], 1, 0⟩), (8, ⟨[991], 1, 0⟩), (10, ⟨[555085255645420259], 1, 0⟩), (12, ⟨[1951, 802198966531], 68147, 448⟩), (14, ⟨[991], 1, 0⟩), (16, ⟨[1259], 566356365970842946503877118579, 2764⟩), (18, ⟨[], 9104841786285852222140180721263281123, 3436⟩), (22, ⟨[], 1484520425576434196455942238665054573307722183, 4200⟩), (24, ⟨[59581], 1, 0⟩), (26, ⟨[991], 1, 0⟩), (28, ⟨[], 3090699901812715724400209560241181333420642869189106280381, 5344⟩), (30, ⟨[], 126897578926837836285743652330288245808515076516642116058473, 5496⟩)], []⟩),
  (241, ⟨4, 14, [(6, ⟨[3117376319], 63113, 444⟩), (10, ⟨[13625956967612438879], 1, 0⟩), (12, ⟨[], 1698257678577380445298567, 2252⟩)], []⟩),
  (433, ⟨4, 11, [(4, ⟨[1768661], 1, 0⟩), (6, ⟨[5209], 1706822489, 856⟩), (10, ⟨[], 245207152504994694307129, 2172⟩)], [(30941, 920)]⟩),
  (881, ⟨4, 4, [(2, ⟨[40897], 1, 0⟩)], []⟩),
  (1009, ⟨0, 3, [], []⟩),
  (1201, ⟨0, 3, [], []⟩),
  (1777, ⟨0, 2, [], []⟩),
  (2161, ⟨0, 4, [], [(593, 812)]⟩),
  (6449, ⟨0, 4, [], [(139, 1228)]⟩),
  (6577, ⟨0, 5, [(4, ⟨[], 2491939348331, 1152⟩)], [(353, 1816)]⟩),
  (33457, ⟨0, 2, [], [(659, 664)]⟩),
  (262321, ⟨4, 11, [(1, ⟨[4231], 1, 0⟩), (6, ⟨[197], 2676575366958813839, 1712⟩), (10, ⟨[], 920352797740949236348338921720525914292584563211, 4460⟩)], [(97, 5880)]⟩),
  (830833, ⟨0, 7, [(4, ⟨[], 1397336797170807890641, 1964⟩), (6, ⟨[], 328914448003502041859441764822572343, 3300⟩)], [(911, 4360)]⟩),
  (840241, ⟨0, 3, [], [(150332843, 1628)]⟩),
  (52274161, ⟨0, 1, [], [(463, 664)]⟩),
  (4802611441, ⟨0, 3, [], [(263, 2136)]⟩),
  (16656709681, ⟨0, 2, [], [(359, 1232)]⟩),
  (141451988078598368963321713, ⟨0, 2, [], [(151, 4168)]⟩),
  (400706797255068758036954693985521, ⟨0, 1, [], [(109, 1408)]⟩),
  (59416196556663663338167408436938801, ⟨0, 1, [], [(149, 1900)]⟩)]

private def bucket50 : List (ℕ × Row) := []

private def bucket51 : List (ℕ × Row) := [(179, ⟨296, 19, [(4, ⟨[93853931], 1, 0⟩), (6, ⟨[465900166691], 1, 0⟩), (10, ⟨[], 1476506973452541937787, 1968⟩), (12, ⟨[], 13773436437177678648842599, 2336⟩), (16, ⟨[], 8614271778343053099690062630693, 2876⟩), (18, ⟨[], 35792133474583554973841412894654212574781, 3772⟩)], []⟩),
  (307, ⟨4, 11, [(4, ⟨[1621], 1, 0⟩), (6, ⟨[1274564409623], 1, 0⟩), (10, ⟨[], 12135499643725165489, 1772⟩)], []⟩),
  (499, ⟨0, 6, [(4, ⟨[55918991], 1, 0⟩)], []⟩),
  (563, ⟨4, 6, [(2, ⟨[10243], 1, 0⟩), (4, ⟨[100648118041], 1, 0⟩)], []⟩),
  (691, ⟨4, 19, [(6, ⟨[201261481], 88523, 460⟩), (10, ⟨[], 24854751785966517721989384461, 2640⟩), (12, ⟨[], 11867671737515078848413213281823433, 3168⟩), (16, ⟨[], 6107647843075281563923824418421953565086099, 3976⟩), (18, ⟨[], 1291914609293426832775792841959712034923417907022909, 4752⟩)], [(89, 752), (149, 3704)]⟩),
  (883, ⟨0, 5, [(4, ⟨[], 55327652971, 996⟩)], [(199, 464)]⟩),
  (947, ⟨0, 3, [], []⟩),
  (1459, ⟨0, 2, [], []⟩),
  (1523, ⟨0, 2, [], []⟩),
  (1907, ⟨0, 2, [], []⟩),
  (2099, ⟨0, 2, [], []⟩),
  (5107, ⟨4, 6, [(4, ⟨[61852291453291], 1, 0⟩)], [(311, 2148)]⟩),
  (319411, ⟨0, 8, [], [(137, 4204)]⟩),
  (4534771, ⟨0, 1, [], [(2129, 28)]⟩),
  (5229043, ⟨0, 5, [(4, ⟨[], 4951217315114730776265551, 2296⟩)], [(13, 3316)]⟩),
  (10332211, ⟨0, 9, [], [(103, 6128)]⟩),
  (160174771, ⟨0, 2, [], [(257, 1256)]⟩),
  (15954977651, ⟨0, 2, [], [(647, 1392)]⟩),
  (9619414659135667, ⟨0, 1, [], [(461, 104)]⟩),
  (30223862073379814571187, ⟨0, 2, [], [(5581, 3260)]⟩)]

private def bucket52 : List (ℕ × Row) := []

private def bucket53 : List (ℕ × Row) := [(53, ⟨9600, 34, [(4, ⟨[5581], 1, 0⟩), (6, ⟨[778986167], 1, 0⟩), (10, ⟨[178250690949465223], 1, 0⟩), (12, ⟨[11681692691969], 3297113, 604⟩), (16, ⟨[4013], 121936356626073149, 1588⟩), (18, ⟨[229], 48462152114082501880441639027, 2668⟩), (22, ⟨[], 370555349068349587926562507, 2468⟩), (24, ⟨[5581], 1, 0⟩), (28, ⟨[], 557561594627818128454615555736113703293876861, 4160⟩), (30, ⟨[], 5451909197716512648567801549394409749475252856973123, 4812⟩)], []⟩),
  (181, ⟨0, 23, [(6, ⟨[4338835663], 1, 0⟩), (10, ⟨[52198426022458982993], 1, 0⟩), (12, ⟨[], 1243222805588133145313080453, 2520⟩), (16, ⟨[], 1334330052880007782765169510725896497, 3360⟩), (18, ⟨[], 43713986862401934971169718340891095138399, 3780⟩), (22, ⟨[], 101773284709396412846629241478530447963663365783, 4372⟩)], [(59, 796)]⟩),
  (373, ⟨4, 9, [(4, ⟨[19408913261], 1, 0⟩), (6, ⟨[93115265278967], 1, 0⟩)], []⟩),
  (757, ⟨4, 6, [(4, ⟨[], 62081, 444⟩)], [(59, 572)]⟩),
  (821, ⟨0, 4, [], []⟩),
  (1013, ⟨4, 3, [(2, ⟨[14071], 1, 0⟩)], []⟩),
  (1973, ⟨0, 2, [], []⟩),
  (2293, ⟨0, 2, [], []⟩),
  (15797, ⟨0, 4, [(2, ⟨[], 249561007, 780⟩)], [(11, 1620)]⟩),
  (2573621, ⟨0, 1, [], [(487, 564)]⟩),
  (62060021, ⟨0, 4, [], [(19, 2796)]⟩),
  (92882357, ⟨4, 4, [(2, ⟨[], 663625564212139, 1376⟩)], [(367, 3072)]⟩),
  (123210869, ⟨4, 4, [(2, ⟨[], 25774054945579, 1244⟩)], [(131, 2968)]⟩),
  (133338869, ⟨0, 4, [(2, ⟨[], 17779254119538031, 1508⟩)], [(19, 2992)]⟩),
  (192750517, ⟨0, 2, [], [(263, 1624)]⟩),
  (1205476469, ⟨0, 3, [(2, ⟨[], 1453173518518184431, 1688⟩)], [(157, 2564)]⟩),
  (41284013010997, ⟨0, 2, [], [(571, 1936)]⟩),
  (3614552054510785497940517237, ⟨0, 2, [], [(991, 4200)]⟩)]

private def bucket54 : List (ℕ × Row) := []

private def bucket55 : List (ℕ × Row) := [(311, ⟨4, 11, [(2, ⟨[5107], 1, 0⟩), (6, ⟨[19853], 232096537, 776⟩), (8, ⟨[5107], 1, 0⟩), (10, ⟨[369211100186859029135807], 1, 0⟩)], []⟩),
  (439, ⟨4, 8, [(4, ⟨[37226181521], 1, 0⟩), (6, ⟨[], 910093483307, 1112⟩)], [(1049, 152)]⟩),
  (503, ⟨4, 6, [(2, ⟨[19501], 1, 0⟩), (4, ⟨[64141071121], 1, 0⟩)], []⟩),
  (631, ⟨0, 8, [], [(587, 828)]⟩),
  (823, ⟨0, 4, [], []⟩),
  (887, ⟨0, 3, [(2, ⟨[60589], 1, 0⟩)], []⟩),
  (1399, ⟨0, 2, [], []⟩),
  (1783, ⟨0, 12, [(4, ⟨[4849081], 67271, 448⟩), (6, ⟨[32147832919817717593], 1, 0⟩), (10, ⟨[], 1766453229963965970785097323, 2532⟩)], [(367, 3576)]⟩),
  (1847, ⟨0, 2, [], []⟩),
  (2039, ⟨0, 2, [], []⟩),
  (2551, ⟨0, 6, [], [(3019, 1652)]⟩),
  (14071, ⟨0, 1, [], [(1013, 180)]⟩),
  (17911, ⟨0, 3, [], [(293, 1268)]⟩),
  (1940599, ⟨0, 4, [], [(167, 2628)]⟩),
  (778986167, ⟨4, 6, [(2, ⟨[606819449156338057], 1, 0⟩), (4, ⟨[], 33475440309245235533746923537320531, 3208⟩)], [(53, 5132)]⟩),
  (4499415031, ⟨0, 3, [], [(41, 2952)]⟩),
  (23582627392631, ⟨0, 1, [], [(4013, 384)]⟩),
  (93115265278967, ⟨0, 1, [], [(373, 592)]⟩),
  (27935336611728311, ⟨0, 1, [], [(45319, 1360)]⟩),
  (210988204328838971959, ⟨0, 1, [], [(293, 220)]⟩),
  (32142180034067960734115528951, ⟨0, 1, [], [(709, 1312)]⟩)]

private def bucket56 : List (ℕ × Row) := []

private def bucket57 : List (ℕ × Row) := [(313, ⟨4, 20, [(4, ⟨[875335231], 1, 0⟩), (6, ⟨[32528030679467], 1, 0⟩), (10, ⟨[199], 45496715226775242238997, 2104⟩), (12, ⟨[], 68230482393564369051965163217, 2680⟩), (16, ⟨[], 8513323650861412285292940499857514436561, 3712⟩), (18, ⟨[], 834041804751241700177864087830540831835444923, 4176⟩)], [(103, 2400)]⟩),
  (569, ⟨0, 5, [(4, ⟨[751], 1, 0⟩)], []⟩),
  (761, ⟨4, 6, [(2, ⟨[579883], 1, 0⟩)], [(67, 588)]⟩),
  (953, ⟨0, 3, [(2, ⟨[5023], 1, 0⟩)], []⟩),
  (1657, ⟨0, 2, [], []⟩),
  (1721, ⟨0, 2, [], []⟩),
  (1913, ⟨0, 2, [], []⟩),
  (2297, ⟨0, 2, [], []⟩),
  (5113, ⟨4, 11, [(4, ⟨[13080080081, 4751], 1, 0⟩), (6, ⟨[14686393], 10768274427527, 1212⟩), (10, ⟨[], 3016442826067111579027810742400547, 3112⟩)], [(71, 4036)]⟩),
  (5881, ⟨0, 3, [], [(1214826131, 732)]⟩),
  (11257, ⟨0, 1, [], [(3019, 72)]⟩),
  (18041, ⟨0, 5, [], [(13, 1940)]⟩),
  (70841, ⟨8, 8, [(2, ⟨[128341], 39103, 424⟩)], [(19, 3808)]⟩),
  (704761, ⟨0, 1, [], [(839, 368)]⟩),
  (2180921, ⟨0, 2, [], [(331, 760)]⟩),
  (4113721, ⟨0, 1, [], [(233437, 236)]⟩),
  (4849081, ⟨0, 4, [], [(1783, 2212)]⟩),
  (14686393, ⟨0, 1, [], [(5113, 620)]⟩),
  (2666986681, ⟨0, 3, [], [(227, 2668)]⟩),
  (40911050578149780601, ⟨0, 2, [], [(43, 4168)]⟩)]

private def bucket58 : List (ℕ × Row) := []

private def bucket59 : List (ℕ × Row) := [(59, ⟨12264, 11, [(2, ⟨[3541], 1, 0⟩), (4, ⟨[181, 151], 1, 0⟩), (6, ⟨[757, 4691], 1, 0⟩), (8, ⟨[3541], 1, 0⟩), (10, ⟨[], 805243954219, 1104⟩)], []⟩),
  (251, ⟨4, 17, [(2, ⟨[1471], 1, 0⟩), (6, ⟨[251059142817757], 1, 0⟩), (8, ⟨[1471], 1, 0⟩), (10, ⟨[], 996485371546731729076261, 2232⟩), (12, ⟨[62779574892815645663533519513], 1, 0⟩), (16, ⟨[], 249180043038801367302733789834105034017, 3568⟩)], [(113, 824)]⟩),
  (379, ⟨0, 9, [(4, ⟨[45869891], 1, 0⟩)], []⟩),
  (443, ⟨4, 13, [(4, ⟨[219721], 1, 0⟩), (6, ⟨[217869037], 34770289, 700⟩), (10, ⟨[], 4648227196802681694379, 2012⟩), (12, ⟨[], 4404360096179607343163757878077, 2848⟩)], [(67, 1504)]⟩),
  (571, ⟨4, 13, [(6, ⟨[41284013010997], 1, 0⟩), (10, ⟨[], 8808628862455349608700119, 2320⟩), (12, ⟨[], 3309226438105732213448334229, 2556⟩)], [(31, 1000), (461, 1240)]⟩),
  (827, ⟨4, 4, [(2, ⟨[684757], 1, 0⟩)], []⟩),
  (1019, ⟨0, 3, [], []⟩),
  (1531, ⟨0, 2, [], []⟩),
  (1723, ⟨0, 16, [(4, ⟨[1445413861], 1, 0⟩), (10, ⟨[], 1767667399325495343379133, 2252⟩), (12, ⟨[], 55226652022619479793648525108175427, 3228⟩)], [(41, 4800)]⟩),
  (1787, ⟨0, 5, [(4, ⟨[], 927574119611, 1112⟩)], [(109, 976)]⟩),
  (1979, ⟨0, 2, [], []⟩),
  (3323, ⟨4, 2, [], [(73, 500)]⟩),
  (27259, ⟨0, 2, [], [(193, 472)]⟩),
  (28411, ⟨4, 6, [], [(3500201, 2812)]⟩),
  (1424443, ⟨0, 1, [], [(1193, 44)]⟩),
  (5885051, ⟨0, 11, [(6, ⟨[], 1703364002236503286219207021380083513, 3368⟩), (10, ⟨[], 2166579082116958155313646687912286804292154256965297713469662188707, 6168⟩)], [(367, 7296)]⟩),
  (53306107, ⟨0, 5, [(4, ⟨[], 8074355653340698936673238920201, 2872⟩)], [(109, 3572)]⟩),
  (585604027, ⟨0, 7, [(4, ⟨[], 44869290061550428223518235328061, 2944⟩)], [(103, 5700)]⟩),
  (7960598843, ⟨4, 6, [(2, ⟨[63371133947133537493], 1, 0⟩), (4, ⟨[], 3159638565885970470399839957774658431, 3392⟩)], [(151, 5440)]⟩),
  (2585122674619, ⟨0, 2, [], [(101, 2236)]⟩),
  (3937230404603, ⟨4, 3, [(2, ⟨[9536078993286905341], 1, 0⟩)], [(23, 3476)]⟩)]

private def bucket60 : List (ℕ × Row) := []

private def bucket61 : List (ℕ × Row) := [(61, ⟨9468, 23, [(6, ⟨[52379047267], 1, 0⟩), (10, ⟨[4242586390571], 1, 0⟩), (12, ⟨[], 2698588123869212594293, 1992⟩), (16, ⟨[362759437743508955104646759], 1, 0⟩), (18, ⟨[607127818287731321660577427051], 1, 0⟩), (22, ⟨[], 40957844886377442763169709027626155549, 3496⟩)], []⟩),
  (317, ⟨0, 10, [(4, ⟨[2961121], 1, 0⟩), (6, ⟨[13739597803], 1, 0⟩)], []⟩),
  (509, ⟨0, 6, [(2, ⟨[6037], 1, 0⟩), (4, ⟨[6114099671], 1, 0⟩)], []⟩),
  (701, ⟨4, 17, [(2, ⟨[492103], 1, 0⟩), (8, ⟨[492103], 1, 0⟩), (10, ⟨[], 322411222976532914376077399, 2464⟩), (12, ⟨[], 14100554566988321308501374085194613, 3176⟩), (16, ⟨[], 24853508084130541684710794031038488142140841, 4036⟩)], [(89, 2880), (167, 1076)]⟩),
  (829, ⟨0, 4, [], []⟩),
  (1021, ⟨0, 3, [], []⟩),
  (1213, ⟨0, 3, [], []⟩),
  (1277, ⟨0, 2, [], []⟩),
  (1597, ⟨0, 2, [], []⟩),
  (1789, ⟨0, 2, [], []⟩),
  (2237, ⟨0, 2, [], []⟩),
  (24061, ⟨0, 9, [(6, ⟨[], 1750240756974145601201, 1972⟩)], [(109, 4008)]⟩),
  (59581, ⟨0, 11, [(6, ⟨[], 395890950235806084732638099, 2472⟩), (10, ⟨[], 1420020660872365743337308830210159373429280763, 4196⟩)], [(113, 5288)]⟩),
  (3706621, ⟨0, 2, [], [(353, 1276)]⟩),
  (37140797, ⟨4, 5, [(2, ⟨[4831], 51157, 436⟩), (4, ⟨[], 1902851459131659791479107331261, 2816⟩)], [(37, 3960)]⟩),
  (4097920381, ⟨0, 3, [], [(1087, 2200)]⟩),
  (15100497917, ⟨0, 4, [(2, ⟨[228025037356421836807], 1, 0⟩)], [(101, 3672)]⟩),
  (31130721917, ⟨0, 3, [(2, ⟨[1990436931425263], 1, 0⟩)], [(167, 2496)]⟩),
  (9536078993286905341, ⟨0, 1, [], [(3937230404603, 796)]⟩),
  (112954068984392784784168156157, ⟨0, 2, [], [(367, 5116)]⟩)]

private def bucket62 : List (ℕ × Row) := []

private def bucket63 : List (ℕ × Row) := [(127, ⟨1540, 23, [(4, ⟨[262209281], 1, 0⟩), (10, ⟨[47834644354838156839], 1, 0⟩), (12, ⟨[], 17745074512381246528093441, 2348⟩), (16, ⟨[], 4616286038541669433183364625464321, 3128⟩), (18, ⟨[], 74456077515638586287814488044114033537, 3520⟩), (22, ⟨[], 19369349555573971915591022666834837417546889857, 4304⟩)], []⟩),
  (191, ⟨0, 18, [(6, ⟨[183569, 10627], 1, 0⟩), (10, ⟨[], 64955127378814706256961, 2120⟩), (12, ⟨[], 1347929376588283529, 1684⟩), (16, ⟨[], 3153651086937051299292748168322873857, 3392⟩)], []⟩),
  (383, ⟨4, 8, [(2, ⟨[147073], 1, 0⟩), (4, ⟨[7621], 257351, 500⟩), (6, ⟨[24918639887359], 1, 0⟩)], []⟩),
  (1087, ⟨4, 11, [(4, ⟨[4097920381], 1, 0⟩), (6, ⟨[1651113709150307137], 1, 0⟩), (10, ⟨[], 381890583129299203178561, 2192⟩)], [(257, 2728)]⟩),
  (1151, ⟨0, 3, [(2, ⟨[3673], 1, 0⟩)], []⟩),
  (1279, ⟨0, 2, [], []⟩),
  (1471, ⟨0, 13, [(10, ⟨[], 4532707776990342372167053, 2292⟩), (12, ⟨[], 102718202448455962998021356542005747073, 3532⟩)], [(251, 3632)]⟩),
  (1663, ⟨0, 2, [], []⟩),
  (2111, ⟨0, 2, [], []⟩),
  (2239, ⟨0, 2, [], []⟩),
  (5503, ⟨0, 2, [], [(929, 264)]⟩),
  (10303, ⟨8, 11, [(4, ⟨[30241], 372649725281, 1076⟩), (6, ⟨[], 9419343444813078071359, 2040⟩), (10, ⟨[], 13479666657447977494975605754806702753473, 3732⟩)], [(101, 4524)]⟩),
  (86143, ⟨0, 5, [(4, ⟨[], 117916834261, 1028⟩)], [(293, 2316)]⟩),
  (103231, ⟨0, 5, [], [(709, 2632)]⟩),
  (459007, ⟨0, 2, [], [(677, 628)]⟩),
  (5064511, ⟨0, 5, [], [(283, 2916)]⟩),
  (46753151, ⟨0, 2, [], [(347, 1320)]⟩),
  (875335231, ⟨0, 5, [], [(313, 4000)]⟩),
  (3117376319, ⟨0, 2, [], [(241, 1488)]⟩),
  (502628805631, ⟨0, 3, [], [(89, 3216)]⟩),
  (24837228904511, ⟨0, 4, [], [(103, 4844)]⟩),
  (24918639887359, ⟨0, 1, [], [(383, 524)]⟩),
  (369211100186859029135807, ⟨0, 1, [], [(311, 28)]⟩)]

def table : Table := #[bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9, bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19, bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29, bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39, bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49, bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59, bucket60, bucket61, bucket62, bucket63]

def support : ℕ := fromLimbs [410696267802324741344407349237106567278424318905963539929110936472345025359, 112578325844944873132439417721100329419080007073404951607287436083535759471723, 9758687808612895948614670282223978091558900876634716982859753416481108223637, 98422459812628093922552494803184664086604024661999121968379950373956354656592, 78716325267815023022677528700076620310581158004589916014242231488586675162480, 115428346133329919948302831944986163439406224239789923215016991676871739894641, 73672250118884760322662768084344908353397220995825620905545245911135363773182, 88021415270018376377480614007641234497448016748151591788082907574268888241222, 115399419104910507541350843931540256484167410279098174805999706949987104592308, 28867108561580577601655983893106385247851168445391789906927443257865248868397, 92723724389325994872343265294283715771363236652215636360694072961003052250862, 53487317026970166294109089470322279366405013039660924712593777274697003259712, 81864319563259892698057096199288698082682052903708849621620692170840329469344, 54438313382051507459011675774551566219817030512975870808339966450864219588253, 36299792230704783942153627471157038963027926790177085523060788549414519351754, 24748688439903030287626015540871062999436152274288213507645710533198606272772, 103754612773694610732537477428348561492273052138406443416741546424212574046949, 100264073636922345226450417922841879594849475804992546042241999914425623031612, 7894214871118929666497112857570849767031983027722997205677358523252847550543, 59442348940216483639927208265821625128274849022520274181271088317455262478835, 21597575722101177098870357748056589703108337903330193537408405429826166619700, 108608500363411385687663803820321727508370211450317959413303668195600090804248, 90396203357554983491210239097209672744528713396885232570920910874634509491320, 68681847670338881221245968823426762470810977702186745305624403542112603794116, 68345875489626167868096809221532872181720740865798963135522129296977007201591, 107609682934125105677489286330982639553618247340069910881829236670679759911404, 8782936464584849861274981945437777002388066509073642023183467530060645876751, 88097645842445891258583185150777591119306746907250098683063354949827958200138, 26992369614885732413491413162712695277849650022096215717470030837379508538904, 37494649581077975444859087563932765065928368133716581764018709917574030761043, 82903391887982561134936134723754394987067184235975774085911224828460613438526, 59588159108967738903127619091151627041349834936751713882722280029347182768136, 41372421783822063996895253096397239909918354642443601510228348664845795927377, 2573010384991377109206892989041446310468753793399539225481847649064206810016, 114849706607001541208309633859893458230058570150721623177734782772700771878464, 65259874584621749920096374459648148356043417308294962200277409402472709838079, 36444465339967672650148154342776320370998095900127323166458844752744863751248, 108484908795088365763568268710762876736075695320906620615086361915068195539056, 44576216327267989437449247402741323305349800710879914061674173500879659612375, 73526299894876934472454822687369281983736652027152097005142049431947461189229, 88099484736910874646769546426341749776861805059923711338105274172816022713544, 28152413086220227275371185836866614316138422166439587873893384611560193001114, 108411538280454467211968255688142495740551991117344677682632852283280650577769, 90891116046806509344547208959800081039462054322925027772672508410628277811990, 106721582894974779529045987293023246827745660029991128952092105346202317616600, 70788989108828808621660924624354953706508253037621909496250930456481588263399, 103656425001949864578764994223774807311715398742316005319247144693762719701770, 50480135777305104653707396652549250663658417512495388138868618784449414146543, 58825552141234263925446249559295208951233441400759052291293132353936814655655, 4738570440339138762597627783721348814460316533475348004925523918956041115015, 35991931216268212163297651841308668159031842055347435315709744243182462067330, 20268408734518239737820568973313902109442153453439975707330482727960580558123, 64292834186841125216142882388616821932117457965600300888095675367759015563461, 111258423264534130902915910238518796178033010313463051319910174760671013458609, 115640616475202536712286358517180420725906612862503163566195645310735962846480, 38334360321512338416086933106336296436500915321302933396494192244653606295844, 38313613312263222320799921887749182200785311978389938131060476372184391780673, 40064687194041292933839085542915571067793765008321055983581336805538197154685, 86341269527214023375699739315288903051665226497835926349612841899275162279931, 93694099760470324897669439966457711971037043587632578675481122410850486162555, 109423438273703003935966549970238380558404515092387950371438467463356815610657, 95202891761606365141154605323117493932800208108830421320862764292159682471845, 16172777531438042196141463503217987611687819787564941549417870757224205078374, 46302054723269328284003192490650500593329334616369068110816970945387421791900, 8659866265967196945683042741642003656632941226531368719837009895740463690857, 76334425022722441190064513702452767447424244798556545055610624422150132773449, 70597585476661480796505702612342190920984744956442560785488312790890137643588, 114571883918418937174769160781823517397555417436391386831787253783080843044056, 92984587240250530161077066585805697330001160867515033515232996360690823711241, 47403027614533721060054522022002972246316224961478502522478397157703012020332, 76702482628936271101391777219108216977354829435274197014988825905206353759441, 19992005840946874525469464680644470275415716947822207610510352835001720068740, 111106792507142088526160053231396853205516126311686099285576618608761809070624, 34824893248824391074565840847253653039901634064746654672506734080089727440915, 28473518731936407793892977195729373824661502683916546937509060524783853156761, 19023669148423770186464664120524142903245257957249051809832340625599558365641, 107333680937335884589991779249568367136022262563859241102619567551419763218729, 75585182308554195157094444706916449254013232915828127477682383545498132567116, 41984795617309546924175177213346788345920761305623527655016481190234654015724, 77628619591657636859041317088439391359280831855085083594542941147854666554436, 87657587780182015295552827581956290507863823826111896575954695416602115084549, 37799442927283945124376971996224605290726062239994685508856712557010851367659, 11846509756820043524798305977915324066280009923743443470968044574877945338623, 47819940470529372134647327587160586166807072173456202088048720632374444076958, 49903139756732982362265941972502666529701643428351459435121958130634504178318, 54310334387786795604820265659487779737829110549445945990990948612702606713878, 109024348376925296072949671772081862086416916941041817808229611737640866168923, 86866268552626419197688646060769779143084978050813536692215789887934617281231, 63765728796760157390787007778853784343019386322715005321353175183456516069476, 89123705605328001063538131917387126357968661404322403515014587407092651131910, 111946302311591464400038858760626037126926904391694336959817876888732305338168, 23110417669483482803334972248654814711977846800431827748291087645833501025866, 70826907667731854405641071708323654851238297848194411562949766977385152848744, 95151755278142184923494483096133791435698932741641143385210117049699808819448, 81591246092085755341747830903555357769989113301984695559171691699896404754179, 101588250605986584773632642767707036316746959768693094496648886648420647022768, 16911801382825586335261418629810361386916827812433225339108729403984429811975, 10624694469927016275996542652345140465690373311038513801425024181490032062170, 18867897841158377998443114525994647895703707001865461761635586062602659997113, 5870038703198092081444718271024379528606322078057784118707170005179159514339, 51194788663286525341564207230590049529925136939493586744653558773542838578205, 37089513789119113265851723168225871187218741397842838229823232769293521401352, 99520729823913920283001707557016860876407091167927417215101461856963377571715, 3442656059150575750219072446207268018962292833013246187412829061365693369907, 65004141110554306250097462245234601693432296485963227181741369861608848729927, 71506523050092170119823555696283987854784768543008887017504640086884169804104, 57517769627174720922951887511645337999751839883665882441127030671212034588595, 39562792108391101668386775029212039836503372789919108472516570033391255893637, 3505602657916343063322426943248730390052910636919370489344344057352314322357, 95462073804572583746160009002886553620244282182270407896945462170878432878395, 40677775437104439587214837945126520871798849983558065610156848762432633218020, 106689680959493396223280476173907115454136341496492912333922766857146395671224, 22300054371715408338554856099321361988102436762465533528727934772227768553134, 45085100165639187315827443074914043369736586384013360481136635912647345992532, 46490623637175628226247516147769129783331492595608598389367400279101863301271, 86534547513259845838415357213787144169195473824694320860765879433820770141987, 67731015262807133448408325387134539686719778654368962653303118330203485683263, 353193739253268338639154]

private def inverse : ℕ := fromLimbs [25586096817061461492893303092011074049382546541960638733694426492696587856148, 22944691362161032060316088804172138582659423461442810276906554298582045765575, 78947298096633863630486618278160130296171073016283088596960971483454443819168, 922754616994779663877543491019039187335226061403425836585819941852277627124, 50007415095252215914474430271233870045079764732536967571529842021299385588439, 109349458927731051953938751659698663301792790708745450133927729031337706137928, 112707179647517512069936160034717422403515153141531093616227085231183092390662, 3679033318957649583938999794628172330106862519184534475418686279956914564128, 88821492353225575035059108242079013985030308612895336634226368032704322026746, 113707894098069924744880779443265956109865603496750561793584389962523225597427, 79536432982819909799326378097029629029512996214326494924236661522595507959494, 76465819460905051330975453599859687178668193251640933075040692427333762244543, 74857559575915474950342048805359981533317470256440609545045681686345191100367, 81392943613949072335270218876768041413611269582604563525005219153282657566356, 31298988374679060394399168456179541226636843790859823790206584839728357834131, 88794285833780025828162602500090758155470095897290993074826646590871982283604, 73023694983824040908884335750884744480701690191032844333957200601557074334802, 8792037048902404400801635903946073703608981318743222933391715234332471196454, 113578605443820217040012114248690354247897619339590470504137039713017615559814, 72731975811826350660783500258582032692727630810369613651211283413541333894834, 21169671468694173063960454036048299440462586522284426793584780196866678176700, 104617175614336703171100911686454491451899834858435927758895955435543425593211, 67984591629210187722313464288870728784503026751958872447103869051121626553059, 96221809053987637625397254401657962418415877606409611877115140659748251174703, 59453359845992703487810422872703982692386404625544631048999928689842197264421, 14665379458763983101955164259947702390862024410597666071379042725311954887708, 29577772948150410525998050292802517903520172022036046230508566526334833402038, 113804617309962342865540356174900176015558438015955492765710885975860451972816, 44268208474631843211074833936087053382982716187531960200344695297310270364196, 49548738613364899261388235759102552037853593995647548412724125379226748792655, 16411870932578854821037193557054098825465024331107344363627271694183898428608, 74869858399839504023843394165540558214890707756712989762480255744577628612605, 30448388344110158771519829334994203304344747653757303067498178487630649541274, 74843621151710698696355118853873067218530042036265754995242324697839601679285, 110203520697317669703038728923091162972058053971357468452753026016826065752573, 102043881843205718808152276209771428747499492728631370985551007662011079580423, 56461917331470883165049514814237165583116474075766542028610245459857800778676, 89955108023907475600960560309523928369015971427260363575842695301141983825667, 100051434322081031593270817397200518529079889679736167400927451332535766320362, 75503890374046510024334090525179964200182063195160919798797527465121191162523, 62792502106350731607028184718456453095773284261093546339486216668004117414051, 88915894333055581856436203631444738204569500626359957562222001010330424626364, 17084489167416153169539366593370224073845624838527871523620922859289337406846, 110366199978901187677864938583143288769225762763072814271794626634321906329479, 16125064974430197463631833081886270948612545601199112917361282388257622857724, 67363795120944988708267684500427766712427952241303486860425618279294160999775, 95990638989584635554170846303481063057505778687569101428444698337664770582709, 46915070148734156447484949039466000101965529505077513536625718885986624825509, 108499006962772848406201292770455242742623059317523682536230023320834761568339, 57597704785423334994944449386104289122017010691941826825282957588269536345245, 55765964818918715388851716550197458740924149074538322795955594876573984202096, 11453663137768088017498530121546141754896196883247162345070517097000430746750, 23530883486951952682527745746241328996844134829959378110116508395979893535301, 104445731366168728052405262263938465457539297630320658149926674730654137773652, 77114126454995661336996161106843854328344944477378742382237999251375582369247, 4366880873754774588395486988488850643419440160808584841307775068285700630232, 92860888539503778698256116997065194260285965025831818059282742141156946087125, 99987058259751428911394693242566113940618076903550854006111845476355478577334, 38209497974522809069584059919664514885090903538119428028672114230714244866841, 68685024133690772977708197101293971750367072628302434681450230168266813782861, 67670614832714189416709322832604358113889122979102265001957444890474375171247, 24080998932449635352410973072890034425569734401915957474380473202991513513960, 18356461835092512585775649553444402226140255678001670888767450129784201311839, 4634946485428553449634172881378295608758684058202363158731017099772190218509, 112546433430541992395655104047390533365108589415697883597451415762517326176794, 7703274983968764711760607893644482642421597263793209971568079437927373839667, 98066246652037874702496791552736184814921064373586859626223508103432140079077, 4173053671297195447475987595888838316708301713849802678449820624134514995978, 103353484950798725307582504524741428937022612200020728320114754524999617915383, 3473646972319096097657164450694346224448996298564533571144988265859843057685, 84706914170622125373863153948796475851245014475630836335774325758990837098569, 18799998515770587296186544615626406933796849522062887956529203205947916939251, 89408691211864626264419305952831243203666623695361460196298405221637135095955, 112724712210762772006517563242957676372004739574267629265549900116112736285040, 42027546773890472329134188618942979851474753761967897778242214602383371922462, 49166018870304855683019011204783788203787417452788890618363544897998408612441, 108389718340307547725930135863297175088877963475591197383529437288166965331393, 21776395181922463944249334961996633107332337808591675909730003786109383061607, 79124190789058813585385692354410303311907712746977500925412762464697756809633, 20085352718376932024653602758563731847888148460742308632784255665221441182396, 6212534673114572736928241073045029118288348323459791877339931505168923751010, 90186393311018913008717852246976671490744778338572408150011703274696050074480, 91793082210285438898289347387563474536078382279462702422630071922212250709325, 57828341211550816373532401027550841652846616294704166291114800684523435701585, 52469160032544341748094529176303728807576732352506551205345305953608823022307, 84018184662004038476312371165467581350920746264868470331640605595225979934028, 40776706153577270989245495891218348729983657145983520020824866614371419586723, 76129952944274626165199779138743306779747353022171652658919461107335360986545, 110139992793977402788102400185177639028966410509023387904117472268153742222742, 27133760452366377673524327545633411332178968536543888296909028526476770763910, 17206914760954428243202460059035554138870650811494813221316742117430291180640, 11747201791698589883890750779735800154145954582130552673938188971565641129488, 51323671480522137951829306946485159213873934734660574018398118868612788369230, 30481979533447924369694549678084228553540787453643957334142073141587907185065, 13867537794535967047170474423703699831794196460230812115936349083270715501315, 89892005886088405483007126390698046782880035505624015494235859551622322657101, 33955508288837515869866278599587569131761973677037939620858076101903680549644, 27565691843274761224781080483677191790336870300284729813634745690431492355358, 41642790423351960329067840977288299770660174275675519202395175060636153357361, 19640282223117097360889205609834350766717547144553298750711867306383814878382, 40599659979845549505705322171537769087933033318710596401509311679389112050346, 107667634840146406110736733894378229638654107692308529938455619831529449300711, 101152751165653643410225142241951489618621284662707368400470812508722848643224, 11272612142382486762029386054717680817899046588338909979434588130615308295567, 79330508210589310852781561966354579008117514486367372772570222219081293878874, 44188599251778389823635974146690360796228671821514442248756778513027396376928, 69857602470679193167504539461205363805098952837051921230331248290890849621947, 38027985575093620168508138496702382662433781027930983051294369395260575878212, 49861391922621661833086341236836262568900185730801076674568125337938386397832, 39868875686350364288365674169934590534896365743081700407491032401164807074931, 1247906616689618569792149391085003045806957759016329301634076010782179311420, 54583907594804614834765934704297626848563924660183617560552930292573319056073, 66016809306596754186737781231828816134358269945742029506359469821298814801785, 4154435814348093258054824781046748856103993620750387324573676871822795009451, 92978415573629875312366346858033168391356754960484526909779266536983161377270, 49148707501844043107501952637715408657723929797514837646307374832563305200386, 26717021402084075884661984253527839561442402434865633487570127314988630768651, 99139249133533944415819]

lemma coprime : support.Coprime (excluded table 32768) := by
  apply ResidualSupport.coprime_of_inverse (u := inverse)
  decide +kernel

lemma coverage : (List.range 2333).all (smallOK table 1785) = true := by decide +kernel

private def validPage (bs : List (ℕ × Row)) := bs.all (fun x => rowOK table known 1785 18000 4796 support x.1)
private theorem checkedPage0 : validPage bucket0 = true := by decide +kernel
private theorem checkedPage1 : validPage bucket1 = true := by decide +kernel
private theorem checkedPage2 : validPage bucket2 = true := by decide +kernel
private theorem checkedPage3 : validPage bucket3 = true := by decide +kernel
private theorem checkedPage4 : validPage bucket4 = true := by decide +kernel
private theorem checkedPage5 : validPage bucket5 = true := by decide +kernel
private theorem checkedPage6 : validPage bucket6 = true := by decide +kernel
private theorem checkedPage7 : validPage bucket7 = true := by decide +kernel
private theorem checkedPage8 : validPage bucket8 = true := by decide +kernel
private theorem checkedPage9 : validPage bucket9 = true := by decide +kernel
private theorem checkedPage10 : validPage bucket10 = true := by decide +kernel
private theorem checkedPage11 : validPage bucket11 = true := by decide +kernel
private theorem checkedPage12 : validPage bucket12 = true := by decide +kernel
private theorem checkedPage13 : validPage bucket13 = true := by decide +kernel
private theorem checkedPage14 : validPage bucket14 = true := by decide +kernel
private theorem checkedPage15 : validPage bucket15 = true := by decide +kernel
private theorem checkedPage16 : validPage bucket16 = true := by decide +kernel
private theorem checkedPage17 : validPage bucket17 = true := by decide +kernel
private theorem checkedPage18 : validPage bucket18 = true := by decide +kernel
private theorem checkedPage19 : validPage bucket19 = true := by decide +kernel
private theorem checkedPage20 : validPage bucket20 = true := by decide +kernel
private theorem checkedPage21 : validPage bucket21 = true := by decide +kernel
private theorem checkedPage22 : validPage bucket22 = true := by decide +kernel
private theorem checkedPage23 : validPage bucket23 = true := by decide +kernel
private theorem checkedPage24 : validPage bucket24 = true := by decide +kernel
private theorem checkedPage25 : validPage bucket25 = true := by decide +kernel
private theorem checkedPage26 : validPage bucket26 = true := by decide +kernel
private theorem checkedPage27 : validPage bucket27 = true := by decide +kernel
private theorem checkedPage28 : validPage bucket28 = true := by decide +kernel
private theorem checkedPage29 : validPage bucket29 = true := by decide +kernel
private theorem checkedPage30 : validPage bucket30 = true := by decide +kernel
private theorem checkedPage31 : validPage bucket31 = true := by decide +kernel
private theorem checkedPage32 : validPage bucket32 = true := by decide +kernel
private theorem checkedPage33 : validPage bucket33 = true := by decide +kernel
private theorem checkedPage34 : validPage bucket34 = true := by decide +kernel
private theorem checkedPage35 : validPage bucket35 = true := by decide +kernel
private theorem checkedPage36 : validPage bucket36 = true := by decide +kernel
private theorem checkedPage37 : validPage bucket37 = true := by decide +kernel
private theorem checkedPage38 : validPage bucket38 = true := by decide +kernel
private theorem checkedPage39 : validPage bucket39 = true := by decide +kernel
private theorem checkedPage40 : validPage bucket40 = true := by decide +kernel
private theorem checkedPage41 : validPage bucket41 = true := by decide +kernel
private theorem checkedPage42 : validPage bucket42 = true := by decide +kernel
private theorem checkedPage43 : validPage bucket43 = true := by decide +kernel
private theorem checkedPage44 : validPage bucket44 = true := by decide +kernel
private theorem checkedPage45 : validPage bucket45 = true := by decide +kernel
private theorem checkedPage46 : validPage bucket46 = true := by decide +kernel
private theorem checkedPage47 : validPage bucket47 = true := by decide +kernel
private theorem checkedPage48 : validPage bucket48 = true := by decide +kernel
private theorem checkedPage49 : validPage bucket49 = true := by decide +kernel
private theorem checkedPage50 : validPage bucket50 = true := by decide +kernel
private theorem checkedPage51 : validPage bucket51 = true := by decide +kernel
private theorem checkedPage52 : validPage bucket52 = true := by decide +kernel
private theorem checkedPage53 : validPage bucket53 = true := by decide +kernel
private theorem checkedPage54 : validPage bucket54 = true := by decide +kernel
private theorem checkedPage55 : validPage bucket55 = true := by decide +kernel
private theorem checkedPage56 : validPage bucket56 = true := by decide +kernel
private theorem checkedPage57 : validPage bucket57 = true := by decide +kernel
private theorem checkedPage58 : validPage bucket58 = true := by decide +kernel
private theorem checkedPage59 : validPage bucket59 = true := by decide +kernel
private theorem checkedPage60 : validPage bucket60 = true := by decide +kernel
private theorem checkedPage61 : validPage bucket61 = true := by decide +kernel
private theorem checkedPage62 : validPage bucket62 = true := by decide +kernel
private theorem checkedPage63 : validPage bucket63 = true := by decide +kernel

private theorem checkedPages : [bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9, bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19, bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29, bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39, bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49, bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59, bucket60, bucket61, bucket62, bucket63].all validPage = true := by
  simp only [List.all_cons, List.all_nil, checkedPage0, checkedPage1, checkedPage2, checkedPage3, checkedPage4, checkedPage5, checkedPage6, checkedPage7, checkedPage8, checkedPage9, checkedPage10, checkedPage11, checkedPage12, checkedPage13, checkedPage14, checkedPage15, checkedPage16, checkedPage17, checkedPage18, checkedPage19, checkedPage20, checkedPage21, checkedPage22, checkedPage23, checkedPage24, checkedPage25, checkedPage26, checkedPage27, checkedPage28, checkedPage29, checkedPage30, checkedPage31, checkedPage32, checkedPage33, checkedPage34, checkedPage35, checkedPage36, checkedPage37, checkedPage38, checkedPage39, checkedPage40, checkedPage41, checkedPage42, checkedPage43, checkedPage44, checkedPage45, checkedPage46, checkedPage47, checkedPage48, checkedPage49, checkedPage50, checkedPage51, checkedPage52, checkedPage53, checkedPage54, checkedPage55, checkedPage56, checkedPage57, checkedPage58, checkedPage59, checkedPage60, checkedPage61, checkedPage62, checkedPage63, Bool.true_and]

lemma checked_rows : (keys table).all (rowOK table known 1785 18000 4796 support) = true :=
  ResidualBound.all_keys (t := table) checkedPages

lemma budget : ((keys table).map (weight table)).sum = 410520 := by decide +kernel

theorem divisor {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500) : ¬n.Coprime 1785 :=
  certify (by decide : Nat.Coprime 2 1785) coverage checked_rows coprime (by decide) (large_tail (by decide) (by decide +kernel)) (by decide +kernel) budget (by decide +kernel) ho hn hs

end Cover1785

namespace Cover1995

private def bucket0 : List (ℕ × Row) := []

private def bucket1 : List (ℕ × Row) := [(193, ⟨2, 18, [(4, ⟨[1394714501], 1, 0⟩), (6, ⟨[1208179545301], 1, 0⟩), (10, ⟨[27259], 1715997346787197, 1568⟩), (12, ⟨[], 20496159531710402967268271, 2606⟩), (16, ⟨[], 1313213303729485733777638349539, 3101⟩)], []⟩),
  (257, ⟨1, 13, [(2, ⟨[1087], 1, 0⟩), (4, ⟨[398137391], 1, 0⟩), (6, ⟨[160174771], 62273, 493⟩), (8, ⟨[1087], 1, 0⟩), (10, ⟨[54865148032607481054509], 1, 0⟩), (12, ⟨[], 62808687065057200355608963, 2656⟩)], []⟩),
  (449, ⟨1, 7, [(2, ⟨[2083], 1, 0⟩), (4, ⟨[3703062191], 1, 0⟩)], []⟩),
  (577, ⟨1, 5, [(4, ⟨[77053541], 1, 0⟩)], []⟩),
  (641, ⟨0, 5, [], []⟩),
  (769, ⟨0, 4, [], []⟩),
  (1153, ⟨0, 3, [], []⟩),
  (1217, ⟨1, 3, [(2, ⟨[1482307], 1, 0⟩)], []⟩),
  (1409, ⟨0, 2, [], []⟩),
  (1601, ⟨0, 5, [(2, ⟨[673], 1, 0⟩)], [(163, 875)]⟩),
  (2113, ⟨0, 2, [], []⟩),
  (2689, ⟨0, 2, [], [(1231, 359)]⟩),
  (6529, ⟨0, 4, [], [(491, 1122)]⟩),
  (13441, ⟨0, 6, [], [(26881, 2454)]⟩),
  (20161, ⟨0, 2, [], [(613, 628)]⟩),
  (26881, ⟨0, 16, [(1, ⟨[13441], 1, 0⟩), (10, ⟨[], 2940326529998008443733812021851055130676633, 4373⟩), (12, ⟨[], 33998381749080903053820358863163617092574940526519, 5100⟩)], [(67, 7376)]⟩),
  (147073, ⟨0, 3, [], [(383, 1623)]⟩),
  (9170881, ⟨0, 7, [(6, ⟨[], 489297707644466946169672351971881801, 3675⟩)], [(139, 5089)]⟩),
  (262209281, ⟨1, 5, [(2, ⟨[1231], 1, 0⟩)], [(127, 4389)]⟩),
  (16912503169, ⟨0, 2, [], [(89, 1907)]⟩),
  (52753304641, ⟨0, 1, [], [(479, 597)]⟩),
  (11681692691969, ⟨0, 3, [(2, ⟨[], 3688160652692260097561863, 2529⟩)], [(53, 3898)]⟩),
  (24674378796673, ⟨0, 2, [], [(197, 2169)]⟩),
  (1651113709150307137, ⟨0, 1, [], [(1087, 1556)]⟩),
  (381890583129299203178561, ⟨0, 1, [], [(1087, 265)]⟩),
  (751670559138758105956097, ⟨0, 2, [], [(31, 4122)]⟩)]

private def bucket2 : List (ℕ × Row) := []

private def bucket3 : List (ℕ × Row) := [(67, ⟨4345, 42, [(4, ⟨[26881], 1, 0⟩), (6, ⟨[175897, 522061], 1, 0⟩), (10, ⟨[1890149702927663], 1, 0⟩), (12, ⟨[126867415853933, 5279], 1, 0⟩), (16, ⟨[443], 2443553221327662287419, 2202⟩), (18, ⟨[751410597400064602523400427092397], 1, 0⟩), (22, ⟨[], 15141765868890987213265947337790570432357, 4137⟩), (24, ⟨[26881], 1, 0⟩), (28, ⟨[], 163044360967198550222223840302868050243276539, 4552⟩), (30, ⟨[], 9002315813304505767134633721874848374856778467448319, 5350⟩), (34, ⟨[26881], 1, 0⟩), (36, ⟨[], 3732823847382355024030115808110850298765213653965105661908125589, 6546⟩), (40, ⟨[], 11207867168022818033774126922694924341712291668853543121663463714443460401, 7522⟩)], []⟩),
  (131, ⟨645, 26, [(2, ⟨[17293], 1, 0⟩), (6, ⟨[189967, 211093], 1, 0⟩), (10, ⟨[15401], 123210869, 833⟩), (12, ⟨[25061845458479893445539], 1, 0⟩), (16, ⟨[], 7579990718342723909594243943849697, 3488⟩), (18, ⟨[], 227811244689105928218120525955174519, 3641⟩), (20, ⟨[17293], 1, 0⟩), (22, ⟨[], 21169179259842295601898786882680246643293, 4152⟩)], []⟩),
  (643, ⟨1, 5, [(4, ⟨[4216801], 1, 0⟩)], []⟩),
  (1091, ⟨1, 3, [(2, ⟨[1191373], 1, 0⟩)], []⟩),
  (1283, ⟨0, 2, [], []⟩),
  (1667, ⟨0, 2, [], []⟩),
  (1987, ⟨0, 9, [(4, ⟨[15595887414521], 1, 0⟩), (6, ⟨[], 5369774066233711, 1619⟩)], [(647, 2684)]⟩),
  (2179, ⟨0, 2, [], []⟩),
  (2243, ⟨0, 2, [], []⟩),
  (10243, ⟨0, 3, [], [(563, 893)]⟩),
  (10627, ⟨0, 7, [(4, ⟨[], 25977783867691, 1381⟩)], [(191, 2907)]⟩),
  (14083, ⟨0, 8, [(4, ⟨[], 50368674550301, 1411⟩), (6, ⟨[], 7801927585025353459681093, 2563⟩)], [(30941, 3116)]⟩),
  (1482307, ⟨0, 1, [], [(1217, 27)]⟩),
  (45869891, ⟨0, 2, [], [(379, 1099)]⟩),
  (58735811, ⟨0, 2, [], [(1301, 1145)]⟩),
  (745603139, ⟨1, 4, [(2, ⟨[], 17933033601040531, 1673⟩)], [(137, 3560)]⟩),
  (17615988547, ⟨0, 3, [], [(41, 2788)]⟩),
  (1812169199976451, ⟨0, 1, [], [(349, 763)]⟩),
  (13627953404099290499, ⟨0, 2, [], [(139, 3722)]⟩),
  (2346320474383711003267, ⟨0, 2, [], [(137, 3095)]⟩)]

private def bucket4 : List (ℕ × Row) := []

private def bucket5 : List (ℕ × Row) := [(197, ⟨0, 19, [(4, ⟨[2311], 1, 0⟩), (10, ⟨[24674378796673], 1, 0⟩), (12, ⟨[], 3434036198152417405310170981, 2835⟩), (16, ⟨[9685006281551157807362016979], 1, 0⟩), (18, ⟨[], 1050918067319996757153479109431053593137, 4018⟩)], [(262321, 379)]⟩),
  (389, ⟨1, 8, [(4, ⟨[126631], 1, 0⟩), (6, ⟨[148933], 1, 0⟩)], []⟩),
  (709, ⟨1, 15, [(4, ⟨[103231], 222841, 550⟩), (6, ⟨[8407757], 351837221, 880⟩), (10, ⟨[32142180034067960734115528951], 1, 0⟩), (12, ⟨[], 16157263201705316569785928208618341, 3522⟩)], [(227, 3168)]⟩),
  (773, ⟨0, 4, [(2, ⟨[598303], 1, 0⟩)], []⟩),
  (1093, ⟨0, 4, [], [(941, 251)]⟩),
  (1669, ⟨0, 2, [], []⟩),
  (1733, ⟨0, 2, [], []⟩),
  (1861, ⟨0, 2, [], []⟩),
  (2053, ⟨0, 2, [], []⟩),
  (2309, ⟨0, 2, [], []⟩),
  (7621, ⟨0, 2, [], [(383, 517)]⟩),
  (148933, ⟨0, 1, [], [(389, 487)]⟩),
  (1353733, ⟨0, 1, [], [(1163, 63)]⟩),
  (43435141, ⟨0, 2, [], [(269, 1258)]⟩),
  (1394714501, ⟨0, 4, [], [(193, 3345)]⟩),
  (15798461357509, ⟨0, 3, [], [(13, 3079)]⟩),
  (120547934639675608922684101, ⟨0, 2, [], [(149, 2824)]⟩)]

private def bucket6 : List (ℕ × Row) := []

private def bucket7 : List (ℕ × Row) := [(71, ⟨7138, 24, [(2, ⟨[5113], 1, 0⟩), (8, ⟨[5113], 1, 0⟩), (10, ⟨[143554218709131407], 1, 0⟩), (12, ⟨[], 16644106779792822721873, 2288⟩), (16, ⟨[], 1769685071205156724258530383, 2805⟩), (18, ⟨[], 2132114804102901616229953146908089, 3432⟩), (22, ⟨[], 24527216503956734742426433686815072137, 3850⟩)], []⟩),
  (199, ⟨1, 20, [(4, ⟨[22199431], 1, 0⟩), (6, ⟨[11552213, 883], 1, 0⟩), (10, ⟨[], 8898687692644312818091, 2260⟩), (12, ⟨[], 3876366244480481751001438801, 2841⟩), (16, ⟨[], 6079069502027441361285577335138558401, 3787⟩), (18, ⟨[], 574551864796631755007804649281198212979, 3991⟩)], [(4271, 518)]⟩),
  (263, ⟨1, 13, [(4, ⟨[4802611441], 1, 0⟩), (6, ⟨[7211, 192750517], 1, 0⟩), (10, ⟨[3124914562747294549], 1, 0⟩), (12, ⟨[], 162380835016318135643005373, 2699⟩)], []⟩),
  (647, ⟨1, 12, [(2, ⟨[1987, 211], 1, 0⟩), (4, ⟨[15954977651], 1, 0⟩), (6, ⟨[73467869634582697], 1, 0⟩), (8, ⟨[1987], 1, 0⟩), (10, ⟨[], 11762466692611173836837, 2272⟩)], [(43, 2112)]⟩),
  (839, ⟨1, 4, [(2, ⟨[704761], 1, 0⟩)], []⟩),
  (967, ⟨0, 4, [], [(97, 188)]⟩),
  (1031, ⟨0, 3, [], []⟩),
  (1223, ⟨0, 3, [], []⟩),
  (1543, ⟨0, 2, [], []⟩),
  (1607, ⟨0, 2, [], []⟩),
  (2311, ⟨0, 12, [(10, ⟨[], 395179798291065175284761540803051, 3356⟩)], [(197, 3633)]⟩),
  (4231, ⟨0, 4, [], [(262321, 1139)]⟩),
  (8647, ⟨0, 2, [], [(17293, 389)]⟩),
  (45319, ⟨0, 9, [(4, ⟨[27935336611728311], 1, 0⟩)], [(11, 3985)]⟩),
  (492103, ⟨0, 8, [(4, ⟨[], 58644182018092057118321, 2344⟩), (6, ⟨[], 142911953984678538540659380141, 3002⟩)], [(701, 4391)]⟩),
  (12865927, ⟨0, 2, [], [(13, 1506)]⟩),
  (22199431, ⟨0, 5, [], [(199, 3727)]⟩),
  (123518407, ⟨0, 2, [], [(73, 1618)]⟩),
  (251101831, ⟨0, 4, [], [(229, 3149)]⟩),
  (10768274427527, ⟨0, 1, [], [(5113, 1315)]⟩),
  (178250690949465223, ⟨0, 3, [], [(53, 4936)]⟩),
  (228025037356421836807, ⟨0, 1, [], [(15100497917, 1725)]⟩)]

private def bucket8 : List (ℕ × Row) := []

private def bucket9 : List (ℕ × Row) := [(73, ⟨6783, 24, [(4, ⟨[28792661], 1, 0⟩), (6, ⟨[153436090543], 1, 0⟩), (10, ⟨[123518407, 3323], 461561, 583⟩), (12, ⟨[], 23220132047135956749181, 2303⟩), (16, ⟨[], 4813218291433505544005977993, 2850⟩), (18, ⟨[], 3514000717681733693029076371283563, 3454⟩), (22, ⟨[], 99791439254898834712459730799116101807103, 4222⟩)], []⟩),
  (137, ⟨723, 24, [(4, ⟨[319411], 1, 0⟩), (6, ⟨[745603139, 8933], 1, 0⟩), (10, ⟨[2346320474383711003267], 1, 0⟩), (12, ⟨[], 44038088983707871820318461, 2640⟩), (16, ⟨[8859813646194068340402291825431], 1, 0⟩), (18, ⟨[], 291173513911804236660449587340421782827, 3961⟩), (22, ⟨[], 74274623263518725293909712384249177000468947, 4517⟩)], []⟩),
  (457, ⟨1, 7, [(4, ⟨[43713558101], 1, 0⟩), (6, ⟨[1590233913227], 1, 0⟩)], []⟩),
  (521, ⟨0, 6, [(2, ⟨[283], 1, 0⟩)], []⟩),
  (1033, ⟨0, 3, [], []⟩),
  (1097, ⟨0, 3, [(2, ⟨[1204507], 1, 0⟩)], []⟩),
  (1289, ⟨0, 2, [], [(23, 16)]⟩),
  (1481, ⟨0, 2, [], []⟩),
  (1609, ⟨1, 8, [(4, ⟨[], 14870228231, 1047⟩), (6, ⟨[], 17362260351137681071, 1981⟩)], [(37140797, 1894)]⟩),
  (1801, ⟨0, 2, [], []⟩),
  (1993, ⟨0, 2, [], []⟩),
  (14281, ⟨0, 4, [], [(727, 1618)]⟩),
  (1793161, ⟨0, 6, [], [(157, 3662)]⟩),
  (606819449156338057, ⟨0, 2, [], [(778986167, 3778)]⟩),
  (1050148826719336195721, ⟨0, 2, [], [(173, 2438)]⟩)]

private def bucket10 : List (ℕ × Row) := []

private def bucket11 : List (ℕ × Row) := [(11, ⟨74554, 42, [(6, ⟨[45319], 1, 0⟩), (10, ⟨[1806113], 1, 0⟩), (12, ⟨[3158528101], 1, 0⟩), (16, ⟨[50544702849929377], 1, 0⟩), (18, ⟨[6115909044841454629], 1, 0⟩), (22, ⟨[829], 108013298342006920657, 2063⟩), (28, ⟨[303309617049998388989376043], 1, 0⟩), (30, ⟨[], 19194342495775048050414684129181, 3221⟩), (36, ⟨[], 13123870546568020030583052192426167, 3513⟩), (40, ⟨[], 180061185392796762724830899873297, 3321⟩)], []⟩),
  (139, ⟨1, 27, [(4, ⟨[9170881], 1, 0⟩), (6, ⟨[87683177, 2857], 1, 0⟩), (10, ⟨[13627953404099290499], 1, 0⟩), (12, ⟨[6449], 8124954544332435409289, 2256⟩), (16, ⟨[], 19560165178137036206087495923461281, 3531⟩), (18, ⟨[], 901961697868223571689299543525526039, 3702⟩), (22, ⟨[], 6133854690300195978932877329503506178292181307, 4715⟩), (24, ⟨[9170881], 1, 0⟩)], []⟩),
  (331, ⟨1, 23, [(6, ⟨[604842197, 2180921], 1, 0⟩), (10, ⟨[703207451121161180833], 1, 0⟩), (12, ⟨[], 32732118109864405795854003701, 2936⟩), (16, ⟨[], 67830275161005444367425472761751089371, 3895⟩), (18, ⟨[], 2281486702512879669534227181923814808490872549, 4670⟩), (22, ⟨[], 77701375233225267106715861535707412585647494961321, 5137⟩)], [(4271, 3636)]⟩),
  (523, ⟨0, 6, [(4, ⟨[], 21472771, 755⟩)], []⟩),
  (587, ⟨1, 5, [(2, ⟨[631], 1, 0⟩), (4, ⟨[], 10811854811, 1033⟩)], []⟩),
  (907, ⟨0, 3, [], []⟩),
  (971, ⟨1, 3, [(2, ⟨[919], 1, 0⟩)], []⟩),
  (1163, ⟨1, 3, [(2, ⟨[1353733], 1, 0⟩)], []⟩),
  (1291, ⟨0, 2, [], []⟩),
  (1483, ⟨0, 3, [], [(191, 377)]⟩),
  (1867, ⟨0, 2, [], []⟩),
  (1931, ⟨0, 2, [], []⟩),
  (2251, ⟨0, 2, [], []⟩),
  (8011, ⟨0, 11, [(6, ⟨[], 709205509254418541, 1838⟩), (10, ⟨[], 1088733366587280456916289190237894007061, 4020⟩)], [(89, 4224)]⟩),
  (8971, ⟨0, 2, [], [(409, 446)]⟩),
  (735307, ⟨0, 1, [], [(857, 347)]⟩),
  (7908811, ⟨0, 5, [], [(31, 3622)]⟩),
  (95483851, ⟨0, 4, [], [(233, 2568)]⟩),
  (215227848907, ⟨0, 3, [], [(229, 2647)]⟩),
  (1590233913227, ⟨0, 1, [], [(457, 124)]⟩)]

private def bucket12 : List (ℕ × Row) := []

private def bucket13 : List (ℕ × Row) := [(13, ⟨61542, 42, [(4, ⟨[30941], 1, 0⟩), (6, ⟨[5229043], 1, 0⟩), (10, ⟨[18041, 859], 1, 0⟩), (12, ⟨[264031], 1803647, 644⟩), (16, ⟨[15798461357509], 1, 0⟩), (18, ⟨[12865927], 9468940004449, 1336⟩), (22, ⟨[2519545342349331183143], 1, 0⟩), (24, ⟨[30941], 1, 0⟩), (28, ⟨[], 846041103974872866961, 2155⟩), (30, ⟨[], 8170509011431363408568150369, 2874⟩), (34, ⟨[30941], 1, 0⟩), (36, ⟨[], 9250553746651728190158865521747632981, 3806⟩), (40, ⟨[], 391287702091575733090747617444785169589677401, 4592⟩)], []⟩),
  (269, ⟨804, 9, [(2, ⟨[151], 1, 0⟩), (4, ⟨[43435141], 1, 0⟩), (6, ⟨[631], 1, 0⟩), (8, ⟨[151], 1, 0⟩)], []⟩),
  (397, ⟨0, 8, [(4, ⟨[24903325661], 1, 0⟩), (6, ⟨[], 1065704114609, 1238⟩)], []⟩),
  (461, ⟨0, 8, [(2, ⟨[571, 373], 1, 0⟩), (6, ⟨[9619414659135667], 1, 0⟩)], [(23, 386)]⟩),
  (653, ⟨0, 5, [(4, ⟨[534027881], 1, 0⟩)], []⟩),
  (1229, ⟨0, 3, [], []⟩),
  (1549, ⟨0, 2, [], []⟩),
  (1613, ⟨0, 2, [], []⟩),
  (1741, ⟨0, 2, [], []⟩),
  (1933, ⟨0, 2, [], []⟩),
  (1997, ⟨0, 2, [], []⟩),
  (5581, ⟨0, 16, [(1, ⟨[2791], 1, 0⟩), (6, ⟨[30223862073379814571187], 1, 0⟩), (10, ⟨[], 29322301079715516700458494403797892911, 3858⟩), (12, ⟨[], 6023215009534896223606007151546520223941, 4096⟩)], [(53, 6035)]⟩),
  (17293, ⟨1, 12, [(1, ⟨[8647], 1, 0⟩), (4, ⟨[384481], 232611722621, 1170⟩), (6, ⟨[], 26745280894946221262915443, 2618⟩), (10, ⟨[], 217438200001868983714525970991485987709613, 4256⟩)], [(131, 5273)]⟩),
  (522061, ⟨0, 5, [], [(67, 2786)]⟩),
  (1191373, ⟨0, 1, [], [(1091, 116)]⟩),
  (5336717, ⟨0, 8, [(2, ⟨[70671349069], 1, 0⟩), (4, ⟨[811141785630879065603160541], 1, 0⟩)], [(23, 5211)]⟩),
  (8407757, ⟨0, 3, [(2, ⟨[], 71332377577, 1117⟩)], [(709, 1643)]⟩),
  (48063373, ⟨0, 1, [], [(409, 368)]⟩),
  (70671349069, ⟨0, 4, [], [(5336717, 3781)]⟩),
  (81042426245204504653, ⟨0, 2, [], [(149, 3286)]⟩)]

private def bucket14 : List (ℕ × Row) := []

private def bucket15 : List (ℕ × Row) := [(79, ⟨5936, 24, [(4, ⟨[39449441], 1, 0⟩), (6, ⟨[2017], 1, 0⟩), (10, ⟨[1750258119644519], 1, 0⟩), (12, ⟨[], 4603776500495323586917, 2230⟩), (16, ⟨[], 22632301735946234172923888087, 2919⟩), (18, ⟨[], 14548564098806166089741452511749681, 3518⟩), (22, ⟨[], 86739285180191668834361372170565364637, 3906⟩)], []⟩),
  (271, ⟨1, 12, [(6, ⟨[9170197], 43355341, 786⟩), (10, ⟨[], 1047564066355114845263, 2164⟩)], []⟩),
  (463, ⟨1, 7, [(4, ⟨[52274161], 1, 0⟩)], []⟩),
  (719, ⟨1, 4, [(2, ⟨[1063], 1, 0⟩)], []⟩),
  (911, ⟨1, 3, [(2, ⟨[830833], 1, 0⟩)], []⟩),
  (1039, ⟨0, 3, [], []⟩),
  (1103, ⟨0, 3, [], []⟩),
  (1231, ⟨1, 10, [(6, ⟨[2689], 1487682491, 944⟩)], [(262209281, 2599)]⟩),
  (1423, ⟨0, 2, [], []⟩),
  (1487, ⟨0, 2, [], []⟩),
  (1871, ⟨0, 2, [], []⟩),
  (1999, ⟨0, 2, [], []⟩),
  (2063, ⟨0, 2, [], []⟩),
  (189967, ⟨0, 7, [(4, ⟨[], 3151839472091351, 1596⟩)], [(131, 3836)]⟩),
  (510031, ⟨0, 3, [], [(349, 1303)]⟩),
  (55918991, ⟨0, 1, [], [(499, 520)]⟩),
  (947963087, ⟨0, 3, [(2, ⟨[], 898634015262532657, 1848⟩)], [(227, 2166)]⟩),
  (4338835663, ⟨0, 5, [(4, ⟨[], 490687113908765247030042113775491, 3366⟩)], [(181, 4230)]⟩),
  (119632792496207, ⟨0, 1, [], [(227, 576)]⟩),
  (143554218709131407, ⟨0, 2, [], [(71, 2682)]⟩)]

private def bucket16 : List (ℕ × Row) := []

private def bucket17 : List (ℕ × Row) := [(17, ⟨48221, 17, [(2, ⟨[307], 1, 0⟩), (4, ⟨[88741], 1, 0⟩), (6, ⟨[25646167], 1, 0⟩), (10, ⟨[2141993519227], 1, 0⟩), (12, ⟨[2919196853], 212057, 548⟩), (14, ⟨[307], 1, 0⟩), (16, ⟨[], 4722122236541789, 1614⟩)], []⟩),
  (337, ⟨0, 10, [(4, ⟨[12936304421], 1, 0⟩)], []⟩),
  (401, ⟨0, 8, [(6, ⟨[], 426503616659, 1197⟩)], []⟩),
  (593, ⟨1, 5, [(2, ⟨[2161], 1, 0⟩), (4, ⟨[56277101], 1, 0⟩)], []⟩),
  (977, ⟨0, 3, [], []⟩),
  (1297, ⟨0, 2, [], []⟩),
  (1361, ⟨0, 2, [], []⟩),
  (1489, ⟨0, 2, [], []⟩),
  (1553, ⟨0, 2, [], []⟩),
  (1873, ⟨0, 2, [], []⟩),
  (2129, ⟨0, 5, [(2, ⟨[4534771], 1, 0⟩), (4, ⟨[], 47690229611, 1099⟩)], [(23, 1291)]⟩),
  (212561, ⟨0, 1, [], [(619, 157)]⟩),
  (292561, ⟨0, 10, [(6, ⟨[], 688306226466406670842286517497, 3072⟩)], [(23, 5501)]⟩),
  (13080080081, ⟨0, 3, [(2, ⟨[], 21261152595806269, 1681⟩)], [(5113, 2842)]⟩),
  (37226181521, ⟨0, 1, [], [(439, 922)]⟩),
  (64141071121, ⟨0, 1, [], [(503, 505)]⟩),
  (1855860368209, ⟨0, 3, [], [(37, 3120)]⟩),
  (8224356155341457, ⟨0, 3, [(2, ⟨[], 54122137740931733949577, 2341⟩)], [(97, 4504)]⟩),
  (52198426022458982993, ⟨0, 2, [], [(181, 3270)]⟩),
  (20390887542170848365521, ⟨0, 1, [], [(307, 1436)]⟩),
  (62065212901958868055012327674641, ⟨0, 2, [], [(97, 3660)]⟩)]

private def bucket18 : List (ℕ × Row) := []

private def bucket19 : List (ℕ × Row) := [(83, ⟨2021, 40, [(4, ⟨[48037081], 1, 0⟩), (6, ⟨[11411291417], 1, 0⟩), (10, ⟨[15991874273], 75527, 502⟩), (12, ⟨[1396513, 1249], 62028878243593, 1420⟩), (16, ⟨[8161], 1221859590609954454331, 2171⟩), (18, ⟨[11933], 443158482123528695131558369, 2744⟩), (22, ⟨[], 35717776412461579780294661897628959210459, 4176⟩), (24, ⟨[48037081], 1, 0⟩), (28, ⟨[], 548846408341430561173644534233476209064433838750797161, 5534⟩), (30, ⟨[], 12157565617569502044775682303326101621366188794708172483, 5672⟩), (34, ⟨[48037081], 1, 0⟩), (36, ⟨[], 1236162502144816210161001234239461249716989088080888974929169918503321, 7115⟩)], []⟩),
  (211, ⟨0, 18, [(10, ⟨[], 3693170746409441903, 1912⟩), (12, ⟨[], 59728461534428847978185603, 2654⟩), (16, ⟨[], 473657018821793557815477348357239, 3364⟩)], [(107, 320), (647, 115)]⟩),
  (467, ⟨1, 7, [(4, ⟨[3409261], 1, 0⟩), (6, ⟨[], 23151860995733, 1376⟩)], []⟩),
  (659, ⟨1, 5, [(2, ⟨[33457], 1, 0⟩), (4, ⟨[993821], 1, 0⟩)], []⟩),
  (787, ⟨0, 4, [], []⟩),
  (1171, ⟨0, 3, [], []⟩),
  (1427, ⟨0, 2, [], []⟩),
  (1619, ⟨0, 2, [], []⟩),
  (1747, ⟨0, 2, [], []⟩),
  (1811, ⟨0, 2, [], []⟩),
  (2003, ⟨0, 2, [], []⟩),
  (2131, ⟨0, 2, [], []⟩),
  (4051, ⟨0, 2, [], [(797, 426)]⟩),
  (4691, ⟨0, 2, [], [(59, 603)]⟩),
  (627091, ⟨0, 6, [], [(107, 3696)]⟩),
  (6038099, ⟨0, 7, [(4, ⟨[], 40097912790644244031, 2018⟩), (6, ⟨[], 229677785935338392195790262700798641591, 3950⟩)], [(43, 4572)]⟩),
  (130298323, ⟨0, 2, [], [(277, 1435)]⟩),
  (1214826131, ⟨1, 4, [(2, ⟨[5881], 32508283, 773⟩)], [(107, 3585)]⟩),
  (2157039208787, ⟨0, 2, [], [(283, 2397)]⟩),
  (548604002128702866067, ⟨0, 1, [], [(2861, 1641)]⟩),
  (9685006281551157807362016979, ⟨0, 1, [], [(197, 706)]⟩)]

private def bucket20 : List (ℕ × Row) := []

private def bucket21 : List (ℕ × Row) := [(149, ⟨0, 25, [(4, ⟨[2861, 691], 1, 0⟩), (6, ⟨[11016462577051], 1, 0⟩), (10, ⟨[81042426245204504653], 1, 0⟩), (12, ⟨[120547934639675608922684101], 1, 0⟩), (16, ⟨[59416196556663663338167408436938801], 1, 0⟩), (18, ⟨[], 642522639919381388100659831811241267, 3687⟩), (22, ⟨[], 13833261925446870758906494404386428658340416933, 4751⟩), (24, ⟨[2861], 1, 0⟩)], []⟩),
  (277, ⟨1, 14, [(4, ⟨[5908670381], 1, 0⟩), (6, ⟨[130298323], 119981, 523⟩), (10, ⟨[], 39837637452925553691341, 2327⟩), (12, ⟨[654310030787252914425733357], 1, 0⟩)], [(4271, 511)]⟩),
  (661, ⟨0, 5, [], []⟩),
  (853, ⟨0, 4, [], []⟩),
  (1109, ⟨0, 3, [], []⟩),
  (1237, ⟨0, 3, [], []⟩),
  (1301, ⟨1, 12, [(2, ⟨[1699, 997], 1, 0⟩), (6, ⟨[58735811], 66256471, 805⟩), (10, ⟨[], 93125252803846423904024227, 2674⟩)], [(163, 3298)]⟩),
  (1429, ⟨0, 2, [], []⟩),
  (1493, ⟨0, 2, [], []⟩),
  (1621, ⟨1, 12, [(6, ⟨[], 86036678157556057, 1743⟩), (10, ⟨[], 9721743673055936532037339027, 2882⟩)], [(307, 3278)]⟩),
  (1877, ⟨0, 2, [], []⟩),
  (2069, ⟨0, 2, [], []⟩),
  (3541, ⟨0, 5, [], [(59, 1443)]⟩),
  (6037, ⟨0, 3, [], [(509, 1059)]⟩),
  (51157, ⟨0, 3, [], [(37140797, 1405)]⟩),
  (211093, ⟨0, 1, [], [(131, 537)]⟩),
  (684757, ⟨0, 1, [], [(827, 385)]⟩),
  (1768661, ⟨0, 2, [], [(433, 1256)]⟩),
  (9170197, ⟨0, 1, [], [(271, 734)]⟩),
  (11552213, ⟨0, 3, [(2, ⟨[], 219857721169, 1168⟩)], [(199, 1821)]⟩),
  (28792661, ⟨0, 5, [], [(73, 3888)]⟩),
  (604842197, ⟨1, 4, [(2, ⟨[], 365834083876629007, 1808⟩)], [(331, 3676)]⟩),
  (2229158741, ⟨0, 1, [], [(607, 187)]⟩),
  (43713558101, ⟨0, 1, [], [(457, 689)]⟩),
  (145159381141, ⟨0, 1, [], [(617, 161)]⟩),
  (1208179545301, ⟨0, 3, [], [(193, 2859)]⟩),
  (3124914562747294549, ⟨0, 1, [], [(263, 593)]⟩),
  (63371133947133537493, ⟨0, 2, [], [(7960598843, 3681)]⟩)]

private def bucket22 : List (ℕ × Row) := []

private def bucket23 : List (ℕ × Row) := [(23, ⟨30861, 42, [(4, ⟨[292561], 1, 0⟩), (6, ⟨[5336717], 1, 0⟩), (10, ⟨[3937230404603], 1, 0⟩), (12, ⟨[480393499], 47691619, 790⟩), (16, ⟨[62246266355102810647], 1, 0⟩), (18, ⟨[2129], 1593054163875287385497, 2183⟩), (22, ⟨[461, 1289], 1597216194112486480522357, 2492⟩), (24, ⟨[292561], 1, 0⟩), (28, ⟨[], 346361707161442899450733625059757, 3350⟩), (30, ⟨[], 74325910099840061343679988572167405743833, 4208⟩), (34, ⟨[292561], 1, 0⟩), (36, ⟨[], 11002902177363902238826201639790642566112031151441, 5050⟩), (40, ⟨[], 37097146364044479113438109555188592847510324210245947, 5413⟩)], []⟩),
  (151, ⟨1, 32, [(6, ⟨[7960598843, 1499], 1, 0⟩), (10, ⟨[18145704541823], 14864609, 738⟩), (12, ⟨[141451988078598368963321713], 1, 0⟩), (16, ⟨[], 73538851834886948286116255722820417, 3590⟩), (18, ⟨[], 551384202790942883219906855223948809, 3680⟩), (22, ⟨[], 159764764739136995908858213297392839887603, 4243⟩), (28, ⟨[], 10333327940128053377465393536117755205850522803739374960650929, 6283⟩), (30, ⟨[], 235610210362859745059588438017020936448597770448061488477801832281, 6732⟩)], [(269, 1775)]⟩),
  (599, ⟨0, 5, [(4, ⟨[], 5278271, 692⟩)], []⟩),
  (727, ⟨2, 12, [(4, ⟨[14281], 19587401, 750⟩), (6, ⟨[19481464031], 1, 0⟩), (10, ⟨[], 3754474972017656226859415227, 2839⟩)], [(281, 2442)]⟩),
  (919, ⟨0, 4, [], [(971, 221)]⟩),
  (983, ⟨0, 3, [(2, ⟨[9391], 1, 0⟩)], []⟩),
  (1303, ⟨0, 5, [(4, ⟨[], 15326501, 739⟩)], [(359, 688)]⟩),
  (1367, ⟨0, 2, [], []⟩),
  (1559, ⟨0, 2, [], []⟩),
  (1879, ⟨0, 2, [], []⟩),
  (30103, ⟨1, 10, [(4, ⟨[5695679040941], 1, 0⟩), (6, ⟨[], 242624280173460781009, 2099⟩)], [(173, 4342)]⟩),
  (25646167, ⟨0, 2, [], [(17, 1375)]⟩),
  (127473943, ⟨0, 4, [], [(150332843, 2725)]⟩),
  (208097431, ⟨0, 1, [], [(547, 53)]⟩),
  (6114099671, ⟨0, 1, [], [(509, 483)]⟩),
  (1274564409623, ⟨0, 3, [], [(307, 3023)]⟩),
  (62246266355102810647, ⟨0, 2, [], [(23, 3764)]⟩),
  (26550464126812634441687, ⟨0, 1, [], [(239, 956)]⟩),
  (398341412240537151131351, ⟨0, 1, [], [(229, 1643)]⟩),
  (8859813646194068340402291825431, ⟨0, 1, [], [(137, 1732)]⟩)]

private def bucket24 : List (ℕ × Row) := []

private def bucket25 : List (ℕ × Row) := [(89, ⟨4752, 23, [(2, ⟨[8011], 1, 0⟩), (4, ⟨[701], 1, 0⟩), (6, ⟨[502628805631], 1, 0⟩), (8, ⟨[8011], 1, 0⟩), (10, ⟨[16912503169], 2530067, 659⟩), (12, ⟨[29785404613009501], 1, 0⟩), (14, ⟨[8011], 1, 0⟩), (16, ⟨[], 38319879329876787695150038009, 2943⟩), (18, ⟨[], 124144491546329200451312931487339291, 3613⟩), (20, ⟨[8011], 1, 0⟩), (22, ⟨[], 6671454799265669539165762088410058393, 3792⟩)], []⟩),
  (281, ⟨0, 12, [(2, ⟨[727], 1, 0⟩), (8, ⟨[727], 1, 0⟩), (10, ⟨[], 3080431016586387089431411, 2521⟩)], []⟩),
  (409, ⟨1, 8, [(4, ⟨[8971], 44041, 478⟩), (6, ⟨[48063373], 1, 0⟩)], []⟩),
  (601, ⟨0, 5, [], []⟩),
  (857, ⟨0, 4, [(2, ⟨[735307], 1, 0⟩)], []⟩),
  (1049, ⟨1, 3, [(2, ⟨[439], 1, 0⟩)], []⟩),
  (1433, ⟨0, 2, [], []⟩),
  (1753, ⟨0, 2, [], []⟩),
  (2137, ⟨0, 2, [], []⟩),
  (2393, ⟨0, 5, [(2, ⟨[571], 1, 0⟩), (4, ⟨[], 331141, 568⟩)], [(48037081, 1170)]⟩),
  (28057, ⟨0, 10, [(4, ⟨[26383494491], 1, 0⟩)], [(167, 4518)]⟩),
  (175897, ⟨1, 8, [(4, ⟨[], 15693014057476936601, 1976⟩)], [(67, 4202)]⟩),
  (552793, ⟨0, 1, [], [(743, 509)]⟩),
  (48037081, ⟨0, 9, [(1, ⟨[2393, 10037], 1, 0⟩)], [(83, 7237)]⟩),
  (232096537, ⟨0, 2, [], [(311, 1086)]⟩),
  (11411291417, ⟨1, 7, [(2, ⟨[156841], 86123299, 817⟩), (4, ⟨[], 37597818199417207659191916514063308391, 3869⟩)], [(83, 6829)]⟩),
  (100648118041, ⟨0, 1, [], [(563, 308)]⟩),
  (62779574892815645663533519513, ⟨0, 1, [], [(251, 1794)]⟩)]

private def bucket26 : List (ℕ × Row) := []

private def bucket27 : List (ℕ × Row) := [(283, ⟨1, 16, [(4, ⟨[5064511], 1, 0⟩), (6, ⟨[2157039208787], 1, 0⟩), (10, ⟨[], 554545101166212048751, 2136⟩), (12, ⟨[], 128034808568577646348913, 2379⟩)], [(521, 1019)]⟩),
  (347, ⟨1, 9, [(4, ⟨[46753151], 1, 0⟩), (6, ⟨[], 1750774549374397, 1569⟩)], []⟩),
  (859, ⟨1, 7, [(4, ⟨[], 4772771, 687⟩), (6, ⟨[], 398633408201869, 1503⟩)], [(13, 967)]⟩),
  (1051, ⟨0, 4, [], [(307, 273)]⟩),
  (1307, ⟨0, 2, [], []⟩),
  (1499, ⟨1, 2, [], [(151, 121)]⟩),
  (1627, ⟨0, 2, [], []⟩),
  (2011, ⟨0, 2, [], []⟩),
  (2203, ⟨0, 2, [], []⟩),
  (2267, ⟨0, 2, [], []⟩),
  (2971, ⟨0, 2, [], [(87683177, 227)]⟩),
  (3931, ⟨0, 3, [], [(617, 755)]⟩),
  (412891, ⟨0, 4, [], [(293, 1792)]⟩),
  (1204507, ⟨0, 1, [], [(1097, 112)]⟩),
  (5076443, ⟨0, 4, [(2, ⟨[], 25770278608693, 1381⟩)], [(223, 2237)]⟩),
  (480393499, ⟨0, 4, [], [(23, 3552)]⟩),
  (26383494491, ⟨0, 3, [], [(28057, 2657)]⟩),
  (11016462577051, ⟨0, 4, [], [(149, 4210)]⟩)]

private def bucket28 : List (ℕ × Row) := []

private def bucket29 : List (ℕ × Row) := [(29, ⟨28850, 2, [], []⟩),
  (157, ⟨715, 20, [(4, ⟨[1793161], 1, 0⟩), (6, ⟨[1205476469], 1, 0⟩), (10, ⟨[], 9157387208097346279007, 2261⟩), (12, ⟨[], 17363110560953191417787977, 2599⟩), (16, ⟨[], 137141688616858069571325203831551601, 3618⟩), (18, ⟨[], 3380405482716934556863594949243915413207, 4070⟩)], []⟩),
  (349, ⟨1, 9, [(4, ⟨[510031], 1, 0⟩), (6, ⟨[1812169199976451], 1, 0⟩)], []⟩),
  (541, ⟨0, 6, [], []⟩),
  (733, ⟨0, 4, [], []⟩),
  (797, ⟨1, 4, [(2, ⟨[4051], 1, 0⟩)], []⟩),
  (1117, ⟨0, 3, [], []⟩),
  (1181, ⟨0, 3, [(2, ⟨[1395943], 1, 0⟩)], []⟩),
  (1373, ⟨0, 2, [], []⟩),
  (1693, ⟨0, 4, [], [(1259, 832)]⟩),
  (1949, ⟨0, 2, [], []⟩),
  (2141, ⟨0, 2, [], []⟩),
  (2269, ⟨0, 2, [], []⟩),
  (11933, ⟨1, 4, [(2, ⟨[], 142408423, 839⟩)], [(83, 1637)]⟩),
  (30941, ⟨1, 10, [(2, ⟨[14083, 433], 1, 0⟩)], [(13, 4500)]⟩),
  (993821, ⟨0, 1, [], [(659, 63)]⟩),
  (11078936989, ⟨0, 5, [(4, ⟨[], 1840702974385933760521482297331511, 3425⟩)], [(991, 5061)]⟩),
  (24903325661, ⟨0, 1, [], [(397, 991)]⟩),
  (96427561501, ⟨0, 1, [], [(557, 326)]⟩),
  (814027235869, ⟨0, 1, [], [(479, 27)]⟩),
  (251059142817757, ⟨0, 3, [], [(251, 3325)]⟩),
  (29785404613009501, ⟨0, 2, [], [(89, 2152)]⟩),
  (811141785630879065603160541, ⟨0, 1, [], [(5336717, 2351)]⟩)]

private def bucket30 : List (ℕ × Row) := []

private def bucket31 : List (ℕ × Row) := [(31, ⟨20590, 42, [(6, ⟨[917087137], 1, 0⟩), (10, ⟨[150332843], 1, 0⟩), (12, ⟨[7908811], 102912841123, 1134⟩), (16, ⟨[751670559138758105956097], 1, 0⟩), (18, ⟨[571], 88770666332610762169, 2054⟩), (22, ⟨[], 667110388134976008804624141476513, 3380⟩), (28, ⟨[], 157239352376340524231485994405813969, 3624⟩), (30, ⟨[], 568972471024107865287021434301977158534824481, 4608⟩), (36, ⟨[], 803277538685749780369220805955965254302726549607, 4933⟩), (40, ⟨[], 5618625683912324853701642103898398248745324816485601140827, 5947⟩)], []⟩),
  (223, ⟨1, 15, [(4, ⟨[30431], 1, 0⟩), (6, ⟨[5076443], 1, 0⟩), (10, ⟨[1676483623], 379721, 574⟩), (12, ⟨[], 192301713437249830660141039, 2706⟩)], []⟩),
  (479, ⟨1, 7, [(2, ⟨[5347], 1, 0⟩), (4, ⟨[52753304641], 1, 0⟩), (6, ⟨[814027235869], 1, 0⟩)], []⟩),
  (607, ⟨0, 5, [(4, ⟨[2229158741], 1, 0⟩)], []⟩),
  (863, ⟨0, 4, [], []⟩),
  (991, ⟨2, 25, [(6, ⟨[11078936989], 85581973, 816⟩), (10, ⟨[3614552054510785497940517237], 1, 0⟩), (12, ⟨[76245442970561142995885817173227], 1, 0⟩), (16, ⟨[], 447252277644063885250270822477529928428173, 4289⟩), (18, ⟨[], 4453801665849590448512230498737182143291673202554399, 5318⟩), (22, ⟨[], 4463475802162202365730165345008683689093228430965524623320729, 6245⟩)], [(113, 6950)]⟩),
  (1439, ⟨0, 2, [], []⟩),
  (1567, ⟨0, 2, [], []⟩),
  (1759, ⟨0, 2, [], []⟩),
  (1823, ⟨0, 2, [], []⟩),
  (1951, ⟨1, 9, [(6, ⟨[], 4765137847, 996⟩)], [(113, 2669)]⟩),
  (2143, ⟨0, 2, [], []⟩),
  (2207, ⟨0, 2, [], []⟩),
  (5023, ⟨0, 2, [], [(953, 239)]⟩),
  (5279, ⟨0, 1, [], [(67, 148)]⟩),
  (30431, ⟨0, 6, [], [(223, 2736)]⟩),
  (264031, ⟨0, 6, [], [(13, 2908)]⟩),
  (598303, ⟨0, 1, [], [(773, 462)]⟩),
  (19481464031, ⟨0, 2, [], [(727, 1761)]⟩),
  (13625956967612438879, ⟨0, 1, [], [(241, 923)]⟩),
  (434995922491317607327, ⟨0, 1, [], [(465900166691, 657)]⟩)]

private def bucket32 : List (ℕ × Row) := []

private def bucket33 : List (ℕ × Row) := [(97, ⟨1574, 34, [(4, ⟨[262321], 1, 0⟩), (6, ⟨[20241187, 967], 1, 0⟩), (10, ⟨[837197335075000483], 1, 0⟩), (12, ⟨[8224356155341457], 1, 0⟩), (16, ⟨[62065212901958868055012327674641], 1, 0⟩), (18, ⟨[], 27246376531261652103280501613899, 3237⟩), (22, ⟨[], 1099969889942338651814361473424613507172281, 4329⟩), (24, ⟨[262321], 1, 0⟩), (28, ⟨[], 43063473855579661053230277441618438645892773629932925021, 5729⟩), (30, ⟨[], 405184225507149030849843680448187889219205107084038891522687, 6138⟩)], []⟩),
  (353, ⟨1, 9, [(4, ⟨[4201], 3706621, 676⟩), (6, ⟨[1940350890330343], 1, 0⟩)], []⟩),
  (673, ⟨1, 7, [(4, ⟨[421], 192811, 544⟩)], [(1601, 713)]⟩),
  (929, ⟨0, 3, [(2, ⟨[5503], 1, 0⟩)], []⟩),
  (1249, ⟨1, 8, [(4, ⟨[], 2435553122501, 1275⟩), (6, ⟨[], 385458588480743, 1502⟩)], [(83, 1927)]⟩),
  (1697, ⟨0, 2, [], []⟩),
  (1889, ⟨0, 2, [], []⟩),
  (2017, ⟨0, 11, [(4, ⟨[617341], 1, 0⟩), (10, ⟨[], 4419297420801248089593523, 2537⟩)], [(79, 3441)]⟩),
  (2081, ⟨0, 2, [], []⟩),
  (2273, ⟨0, 2, [], []⟩),
  (8161, ⟨0, 7, [(6, ⟨[], 295470063999360671787367, 2416⟩)], [(83, 2617)]⟩),
  (13537, ⟨0, 4, [], [(419, 1428)]⟩),
  (30241, ⟨0, 5, [], [(10303, 1924)]⟩),
  (384481, ⟨0, 4, [], [(17293, 2349)]⟩),
  (1396513, ⟨0, 4, [], [(83, 2258)]⟩),
  (1806113, ⟨0, 6, [(4, ⟨[], 2626743532615027891591, 2205⟩)], [(11, 3542)]⟩),
  (2961121, ⟨0, 3, [], [(317, 1562)]⟩),
  (4216801, ⟨0, 1, [], [(643, 99)]⟩),
  (39449441, ⟨0, 5, [], [(79, 3845)]⟩),
  (917087137, ⟨0, 6, [(1, ⟨[], 28729, 459⟩), (4, ⟨[], 707363113097541065394066657400343621, 3691⟩)], [(31, 5707)]⟩),
  (3276517921, ⟨0, 3, [], [(239, 2473)]⟩),
  (15991874273, ⟨0, 6, [(4, ⟨[], 1072179827487467434499215621360083081001, 4019⟩)], [(83, 5510)]⟩),
  (50544702849929377, ⟨0, 2, [], [(11, 2878)]⟩),
  (703207451121161180833, ⟨0, 2, [], [(331, 3472)]⟩),
  (298001434996696772340986314384801, ⟨0, 1, [], [(107, 1427)]⟩)]

private def bucket34 : List (ℕ × Row) := []

private def bucket35 : List (ℕ × Row) := [(163, ⟨1, 22, [(4, ⟨[1301, 1601], 1, 0⟩), (6, ⟨[18871143464293], 1, 0⟩), (10, ⟨[579189657172292026411], 1, 0⟩), (12, ⟨[], 353935270032444417543418921, 2734⟩), (16, ⟨[], 1045385229073696091726753742628399, 3400⟩), (18, ⟨[], 6638186796150908519200060724906649994573, 4100⟩)], []⟩),
  (227, ⟨1, 15, [(2, ⟨[709], 1, 0⟩), (4, ⟨[2666986681], 1, 0⟩), (6, ⟨[947963087], 1, 0⟩), (8, ⟨[709], 1, 0⟩), (10, ⟨[119632792496207], 517243, 588⟩), (12, ⟨[], 63305062436853931201, 2039⟩), (14, ⟨[709], 1, 0⟩)], []⟩),
  (419, ⟨1, 8, [(2, ⟨[13537], 1, 0⟩), (4, ⟨[996625831], 1, 0⟩), (6, ⟨[], 713406215047, 1220⟩)], []⟩),
  (547, ⟨0, 6, [(4, ⟨[431, 208097431], 1, 0⟩)], []⟩),
  (739, ⟨0, 4, [], []⟩),
  (1123, ⟨0, 3, [], []⟩),
  (1187, ⟨0, 3, [], []⟩),
  (1571, ⟨0, 2, [], []⟩),
  (1699, ⟨1, 8, [(4, ⟨[], 18486413651, 1057⟩), (6, ⟨[], 1624699112891177, 1566⟩)], [(1301, 1942)]⟩),
  (2083, ⟨0, 5, [(4, ⟨[28070044711], 1, 0⟩)], [(449, 1289)]⟩),
  (2531, ⟨0, 6, [], [(107, 1773)]⟩),
  (5347, ⟨0, 4, [], [(479, 1167)]⟩),
  (15971, ⟨0, 7, [(6, ⟨[], 16596627690138319525731877, 2597⟩)], [(443, 3047)]⟩),
  (20241187, ⟨1, 8, [(4, ⟨[], 1120844070837654791899961, 2476⟩)], [(97, 5583)]⟩),
  (52379047267, ⟨0, 3, [], [(61, 3346)]⟩),
  (465900166691, ⟨1, 3, [(2, ⟨[434995922491317607327], 1, 0⟩)], [(179, 3138)]⟩),
  (555085255645420259, ⟨0, 3, [], [(113, 5204)]⟩),
  (837197335075000483, ⟨0, 3, [], [(97, 4927)]⟩),
  (25061845458479893445539, ⟨0, 2, [], [(131, 3023)]⟩),
  (3016442826067111579027810742400547, ⟨0, 1, [], [(5113, 476)]⟩)]

private def bucket36 : List (ℕ × Row) := []

private def bucket37 : List (ℕ × Row) := [(37, ⟨16861, 36, [(4, ⟨[4271], 1, 0⟩), (6, ⟨[37140797], 1, 0⟩), (10, ⟨[1855860368209, 2663], 1, 0⟩), (12, ⟨[6765811783780036261], 1, 0⟩), (16, ⟨[613], 20685514809952653407837, 2298⟩), (18, ⟨[], 17359221971967836881896586927, 2908⟩), (22, ⟨[], 692212272557557726349195515994581, 3381⟩), (24, ⟨[4271], 1, 0⟩), (28, ⟨[], 358254435586854489522308696526647569025677, 4279⟩), (30, ⟨[], 114274925100188084504357461091980461625103372467, 4846⟩), (34, ⟨[4271], 1, 0⟩)], []⟩),
  (101, ⟨3102, 25, [(2, ⟨[10303], 1, 0⟩), (6, ⟨[15100497917], 1, 0⟩), (10, ⟨[2585122674619], 1876403, 646⟩), (12, ⟨[2891083442729], 60919, 492⟩), (16, ⟨[], 495524866683236613273561451103, 3057⟩), (18, ⟨[], 170902383709652215219813338051451, 3319⟩), (20, ⟨[10303], 1, 0⟩), (22, ⟨[], 2674814932656234398364682705905741356866709, 4369⟩)], []⟩),
  (229, ⟨1, 17, [(4, ⟨[251101831], 1, 0⟩), (6, ⟨[215227848907], 1, 0⟩), (10, ⟨[398341412240537151131351], 1, 0⟩), (12, ⟨[], 20889421999306008742479178021, 2916⟩), (16, ⟨[], 606897874772911305624676553055473, 3375⟩)], [(53, 515)]⟩),
  (293, ⟨1, 11, [(2, ⟨[86143], 1, 0⟩), (4, ⟨[412891], 1, 0⟩), (6, ⟨[2197609], 6718489, 703⟩), (8, ⟨[86143], 1, 0⟩), (10, ⟨[210988204328838971959], 1, 0⟩)], []⟩),
  (421, ⟨0, 8, [], [(673, 202)]⟩),
  (613, ⟨1, 8, [(4, ⟨[20161], 53551, 486⟩), (6, ⟨[], 17407848371831, 1363⟩)], [(37, 943)]⟩),
  (677, ⟨0, 5, [(2, ⟨[459007], 1, 0⟩), (4, ⟨[], 193811, 544⟩)], []⟩),
  (997, ⟨0, 7, [(4, ⟨[], 461955121, 892⟩), (6, ⟨[], 983120539989861547, 1852⟩)], [(1301, 1333)]⟩),
  (1061, ⟨0, 3, [], []⟩),
  (1381, ⟨0, 2, [], []⟩),
  (1637, ⟨0, 2, [], []⟩),
  (2213, ⟨0, 2, [], []⟩),
  (8933, ⟨0, 2, [], [(137, 443)]⟩),
  (19301, ⟨0, 9, [(6, ⟨[], 1782803049176515245950183, 2497⟩)], [(167, 4046)]⟩),
  (88741, ⟨0, 4, [], [(17, 1636)]⟩),
  (77053541, ⟨0, 1, [], [(577, 267)]⟩),
  (1445413861, ⟨0, 5, [], [(1723, 4128)]⟩),
  (3158528101, ⟨0, 4, [], [(11, 3321)]⟩),
  (11488911589, ⟨0, 2, [], [(233, 2064)]⟩),
  (12936304421, ⟨0, 2, [], [(337, 1395)]⟩),
  (18871143464293, ⟨0, 3, [], [(163, 3703)]⟩),
  (6115909044841454629, ⟨0, 2, [], [(11, 2657)]⟩),
  (6765811783780036261, ⟨0, 2, [], [(37, 3908)]⟩),
  (2664128404134007786366568953129253, ⟨0, 1, [], [(109, 1219)]⟩)]

private def bucket38 : List (ℕ × Row) := []

private def bucket39 : List (ℕ × Row) := [(103, ⟨1495, 31, [(4, ⟨[10332211], 1, 0⟩), (6, ⟨[585604027], 1, 0⟩), (10, ⟨[24837228904511], 1, 0⟩), (12, ⟨[313], 4599804903375193615897, 2230⟩), (16, ⟨[], 9531993265696373376448650946993, 3190⟩), (18, ⟨[], 1719123581448138027562643544243028633, 3731⟩), (22, ⟨[], 382096079363662483730835826588152283, 3664⟩), (24, ⟨[10332211], 1, 0⟩), (28, ⟨[], 1493658648664006489393998788649990081056477, 4343⟩), (30, ⟨[], 2451059162083676616472308112358774921203735525684331027359273, 6218⟩)], []⟩),
  (167, ⟨1, 22, [(2, ⟨[28057], 1, 0⟩), (4, ⟨[19301], 1, 0⟩), (6, ⟨[31130721917], 1, 0⟩), (8, ⟨[28057], 1, 0⟩), (10, ⟨[1940599], 32099, 464⟩), (12, ⟨[], 473375783427855652553947921, 2747⟩), (14, ⟨[28057], 1, 0⟩), (16, ⟨[], 67575223230561311592283823, 2659⟩), (18, ⟨[], 10268449314768133715916636356439123166297, 4120⟩), (20, ⟨[28057], 1, 0⟩)], []⟩),
  (359, ⟨1, 9, [(4, ⟨[16656709681], 1, 0⟩), (6, ⟨[1303], 1, 0⟩)], []⟩),
  (487, ⟨1, 6, [(4, ⟨[2573621], 1, 0⟩)], []⟩),
  (743, ⟨0, 4, [(2, ⟨[552793], 1, 0⟩)], []⟩),
  (1063, ⟨0, 5, [(4, ⟨[], 989955251, 926⟩)], [(719, 549)]⟩),
  (1319, ⟨0, 2, [], []⟩),
  (1447, ⟨0, 2, [], []⟩),
  (1511, ⟨0, 2, [], []⟩),
  (1831, ⟨0, 2, [], []⟩),
  (2087, ⟨0, 2, [], []⟩),
  (2663, ⟨1, 4, [(2, ⟨[], 7094233, 705⟩)], [(37, 1122)]⟩),
  (2791, ⟨0, 5, [], [(5581, 1304)]⟩),
  (126631, ⟨0, 2, [], [(389, 1038)]⟩),
  (1395943, ⟨0, 1, [], [(1181, 51)]⟩),
  (996625831, ⟨0, 1, [], [(419, 871)]⟩),
  (1676483623, ⟨0, 1, [], [(223, 664)]⟩),
  (28070044711, ⟨0, 1, [], [(2083, 277)]⟩),
  (1750258119644519, ⟨0, 2, [], [(79, 2634)]⟩),
  (1940350890330343, ⟨0, 1, [], [(353, 732)]⟩),
  (47834644354838156839, ⟨0, 2, [], [(127, 3047)]⟩),
  (2519545342349331183143, ⟨0, 2, [], [(13, 2368)]⟩),
  (362759437743508955104646759, ⟨0, 1, [], [(61, 1448)]⟩)]

private def bucket40 : List (ℕ × Row) := []

private def bucket41 : List (ℕ × Row) := [(41, ⟨15156, 32, [(2, ⟨[1723], 1, 0⟩), (6, ⟨[113229229], 1, 0⟩), (8, ⟨[1723], 1, 0⟩), (10, ⟨[4499415031], 132947, 527⟩), (12, ⟨[17615988547], 110969, 519⟩), (16, ⟨[], 65353006687519380705093457, 2658⟩), (18, ⟨[], 8759939737000245511941799, 2568⟩), (20, ⟨[1723], 1, 0⟩), (22, ⟨[], 310433594228487172056958000515803743, 3654⟩), (26, ⟨[1723], 1, 0⟩), (28, ⟨[], 71613420061852753096102806653829320929859, 4207⟩), (30, ⟨[], 6645547020165572320541862496329566324277124747, 4718⟩)], []⟩),
  (233, ⟨1, 15, [(4, ⟨[95483851], 1, 0⟩), (6, ⟨[11488911589], 1, 0⟩), (10, ⟨[], 20592037022359530080981, 2297⟩), (12, ⟨[], 8906195099362022915492443, 2569⟩)], []⟩),
  (617, ⟨1, 5, [(2, ⟨[3931], 1, 0⟩), (4, ⟨[145159381141], 1, 0⟩)], []⟩),
  (809, ⟨0, 4, [], []⟩),
  (937, ⟨0, 3, [], []⟩),
  (1129, ⟨0, 3, [], []⟩),
  (1193, ⟨0, 3, [(2, ⟨[1424443], 1, 0⟩)], []⟩),
  (1321, ⟨0, 2, [], []⟩),
  (2089, ⟨0, 2, [], []⟩),
  (2153, ⟨0, 2, [], []⟩),
  (2281, ⟨0, 2, [], []⟩),
  (2857, ⟨0, 6, [(4, ⟨[], 66648901959701, 1423⟩)], [(139, 1843)]⟩),
  (4201, ⟨0, 3, [], [(353, 598)]⟩),
  (15401, ⟨0, 7, [], [(131, 2640)]⟩),
  (156841, ⟨0, 8, [(6, ⟨[], 14885395730097038452031960789647, 3210⟩)], [(11411291417, 3873)]⟩),
  (2197609, ⟨0, 1, [], [(293, 565)]⟩),
  (3500201, ⟨1, 10, [(2, ⟨[28411], 238639, 553⟩), (6, ⟨[], 1838899655129319885229541111772954904207, 4043⟩), (8, ⟨[28411], 1, 0⟩)], [(43, 6598)]⟩),
  (87683177, ⟨1, 4, [(2, ⟨[2971], 309804289, 874⟩)], [(139, 2790)]⟩),
  (534027881, ⟨0, 1, [], [(653, 77)]⟩),
  (2891083442729, ⟨0, 2, [], [(101, 2118)]⟩),
  (73467869634582697, ⟨0, 1, [], [(647, 1604)]⟩)]

private def bucket42 : List (ℕ × Row) := []

private def bucket43 : List (ℕ × Row) := [(43, ⟨12262, 42, [(4, ⟨[3500201], 1, 0⟩), (10, ⟨[6038099], 3664405207, 984⟩), (12, ⟨[40911050578149780601], 1, 0⟩), (16, ⟨[647], 216177342546567307679383, 2403⟩), (18, ⟨[46399], 2137444528747943, 1578⟩), (22, ⟨[], 884148445987561332939645066201750893, 3701⟩), (24, ⟨[3500201], 1, 0⟩), (28, ⟨[], 1017855896372638698662525606765955653113, 4017⟩), (30, ⟨[], 1461890523671284075011765886003354761707899297, 4651⟩), (36, ⟨[], 65325623877055709952347792740871875927457800749857638861801, 6056⟩), (40, ⟨[], 17799897046027093188873562299377182616774420711039614696609883, 6307⟩)], []⟩),
  (107, ⟨2925, 23, [(4, ⟨[627091, 211], 1, 0⟩), (6, ⟨[1214826131], 1, 0⟩), (10, ⟨[2531], 1170978015274541, 1551⟩), (12, ⟨[], 17354493736051281660371, 2290⟩), (16, ⟨[298001434996696772340986314384801], 1, 0⟩), (18, ⟨[], 1458367844971174212254357, 2488⟩), (22, ⟨[], 447219798394099649308051042990396148865680557, 4598⟩)], []⟩),
  (491, ⟨1, 6, [(2, ⟨[6529], 1, 0⟩)], []⟩),
  (619, ⟨0, 5, [(4, ⟨[212561], 1, 0⟩)], []⟩),
  (683, ⟨0, 5, [(4, ⟨[], 189340631, 852⟩)], []⟩),
  (811, ⟨0, 4, [], []⟩),
  (1259, ⟨1, 5, [(2, ⟨[1693], 1, 0⟩), (4, ⟨[], 64012601, 803⟩)], [(113, 831)]⟩),
  (1451, ⟨0, 2, [], []⟩),
  (1579, ⟨0, 2, [], []⟩),
  (2027, ⟨0, 2, [], []⟩),
  (7211, ⟨1, 4, [(2, ⟨[], 65581, 496⟩)], [(263, 1201)]⟩),
  (95531, ⟨0, 8, [(6, ⟨[], 1805462172200657056568965897, 2806⟩)], [(173, 3866)]⟩),
  (579883, ⟨0, 1, [], [(761, 480)]⟩),
  (93853931, ⟨0, 5, [], [(179, 3617)]⟩),
  (150332843, ⟨0, 6, [(2, ⟨[127473943], 840241, 610⟩), (4, ⟨[], 510758361936547368035080662373801, 3368⟩)], [(31, 5073)]⟩),
  (13739597803, ⟨0, 1, [], [(317, 1030)]⟩),
  (4242586390571, ⟨0, 2, [], [(61, 2587)]⟩),
  (32528030679467, ⟨0, 3, [(2, ⟨[], 1058072779884378909726083557, 2782⟩)], [(313, 2883)]⟩),
  (579189657172292026411, ⟨0, 2, [], [(163, 2762)]⟩),
  (303309617049998388989376043, ⟨0, 1, [], [(11, 1550)]⟩),
  (607127818287731321660577427051, ⟨0, 1, [], [(61, 1068)]⟩),
  (76245442970561142995885817173227, ⟨0, 2, [], [(991, 3967)]⟩)]

private def bucket44 : List (ℕ × Row) := []

private def bucket45 : List (ℕ × Row) := [(109, ⟨2543, 24, [(4, ⟨[24061], 1, 0⟩), (6, ⟨[53306107], 1, 0⟩), (10, ⟨[9967], 23971944503021153, 1686⟩), (12, ⟨[], 2838707974206810175409941, 2518⟩), (16, ⟨[400706797255068758036954693985521], 1, 0⟩), (18, ⟨[2664128404134007786366568953129253], 1, 0⟩), (22, ⟨[], 17292468164115937822775139251397028589, 3834⟩)], []⟩),
  (173, ⟨1, 21, [(2, ⟨[30103], 1, 0⟩), (4, ⟨[95531], 1, 0⟩), (6, ⟨[8576317], 3144079, 669⟩), (8, ⟨[30103], 1, 0⟩), (10, ⟨[1050148826719336195721], 1, 0⟩), (12, ⟨[], 4604380875173944579871833, 2539⟩), (14, ⟨[30103], 1, 0⟩), (16, ⟨[], 576601210794774030777521445754267, 3373⟩), (18, ⟨[], 12135078677104344006949726606153368979, 3818⟩), (20, ⟨[30103], 1, 0⟩)], []⟩),
  (557, ⟨0, 6, [(4, ⟨[96427561501], 1, 0⟩)], []⟩),
  (877, ⟨0, 4, [], []⟩),
  (941, ⟨1, 3, [(2, ⟨[1093], 1, 0⟩)], []⟩),
  (1069, ⟨0, 3, [], []⟩),
  (1453, ⟨0, 2, [], []⟩),
  (1709, ⟨0, 2, [], []⟩),
  (1901, ⟨0, 2, [], []⟩),
  (2029, ⟨0, 2, [], []⟩),
  (2221, ⟨0, 2, [], []⟩),
  (2861, ⟨0, 11, [(6, ⟨[548604002128702866067], 1, 0⟩), (10, ⟨[], 145281354936331105117552100448187, 3312⟩)], [(149, 3555)]⟩),
  (4013, ⟨0, 6, [(4, ⟨[23582627392631], 1, 0⟩)], [(53, 2076)]⟩),
  (19501, ⟨0, 3, [], [(503, 1079)]⟩),
  (60589, ⟨0, 1, [], [(887, 311)]⟩),
  (3409261, ⟨0, 1, [], [(467, 646)]⟩),
  (56277101, ⟨0, 1, [], [(593, 223)]⟩),
  (113229229, ⟨0, 6, [(4, ⟨[], 14943128090790341631100983283831, 3210⟩)], [(41, 4336)]⟩),
  (217869037, ⟨0, 3, [], [(443, 2258)]⟩),
  (5908670381, ⟨0, 3, [(2, ⟨[], 456651611803531, 1509⟩)], [(277, 2477)]⟩),
  (19408913261, ⟨0, 2, [], [(373, 1269)]⟩),
  (5695679040941, ⟨0, 2, [], [(30103, 2465)]⟩),
  (126867415853933, ⟨1, 4, [(2, ⟨[], 98744424573342927503113021, 2676⟩)], [(67, 5675)]⟩),
  (54865148032607481054509, ⟨0, 1, [], [(257, 678)]⟩),
  (654310030787252914425733357, ⟨0, 1, [], [(277, 400)]⟩),
  (751410597400064602523400427092397, ⟨0, 2, [], [(67, 4659)]⟩)]

private def bucket46 : List (ℕ × Row) := []

private def bucket47 : List (ℕ × Row) := [(47, ⟨17516, 2, [], []⟩),
  (239, ⟨0, 14, [(4, ⟨[3276517921], 1, 0⟩), (10, ⟨[26550464126812634441687], 1, 0⟩), (12, ⟨[], 1505656684590852648797983, 2489⟩)], []⟩),
  (367, ⟨0, 9, [(4, ⟨[5885051], 1, 0⟩), (6, ⟨[], 21682178771009, 1373⟩)], []⟩),
  (431, ⟨2, 8, [(6, ⟨[], 238267, 553⟩)], [(547, 304)]⟩),
  (751, ⟨0, 5, [], [(569, 290)]⟩),
  (1327, ⟨0, 2, [], []⟩),
  (1583, ⟨0, 2, [], []⟩),
  (2287, ⟨0, 2, [], []⟩),
  (4271, ⟨0, 15, [(2, ⟨[331, 199, 277], 1, 0⟩), (8, ⟨[331], 1, 0⟩), (10, ⟨[], 1580041359719490877472554303, 2800⟩), (12, ⟨[], 36851617394195859751942847381549575627157473, 4486⟩)], [(37, 5242)]⟩),
  (9391, ⟨0, 1, [], [(983, 210)]⟩),
  (9967, ⟨0, 4, [], [(109, 1265)]⟩),
  (398137391, ⟨0, 3, [(2, ⟨[], 601479790507, 1213⟩)], [(257, 2215)]⟩),
  (3703062191, ⟨0, 1, [], [(449, 725)]⟩),
  (153436090543, ⟨0, 3, [], [(73, 3492)]⟩),
  (1890149702927663, ⟨0, 4, [], [(67, 6212)]⟩)]

private def bucket48 : List (ℕ × Row) := []

private def bucket49 : List (ℕ × Row) := [(113, ⟨1, 34, [(2, ⟨[991], 1, 0⟩), (4, ⟨[59581, 251], 1, 0⟩), (8, ⟨[991], 1, 0⟩), (10, ⟨[555085255645420259], 1, 0⟩), (12, ⟨[1951, 68147], 802198966531, 1225⟩), (14, ⟨[991], 1, 0⟩), (16, ⟨[1259], 566356365970842946503877118579, 3063⟩), (18, ⟨[], 9104841786285852222140180721263281123, 3806⟩), (22, ⟨[], 1484520425576434196455942238665054573307722183, 4651⟩), (24, ⟨[59581], 1, 0⟩), (26, ⟨[991], 1, 0⟩), (28, ⟨[], 3090699901812715724400209560241181333420642869189106280381, 5920⟩), (30, ⟨[], 126897578926837836285743652330288245808515076516642116058473, 6086⟩), (32, ⟨[991], 1, 0⟩)], []⟩),
  (241, ⟨1, 14, [(6, ⟨[3117376319], 63113, 494⟩), (10, ⟨[13625956967612438879], 1, 0⟩), (12, ⟨[], 1698257678577380445298567, 2495⟩)], []⟩),
  (433, ⟨1, 9, [(4, ⟨[1768661], 1, 0⟩), (6, ⟨[], 1706822489, 950⟩)], [(30941, 456)]⟩),
  (881, ⟨0, 4, [], []⟩),
  (1009, ⟨0, 3, [], []⟩),
  (1201, ⟨0, 3, [], []⟩),
  (1777, ⟨0, 2, [], []⟩),
  (2161, ⟨0, 4, [], [(593, 813)]⟩),
  (6449, ⟨0, 3, [], [(139, 1010)]⟩),
  (33457, ⟨0, 2, [], [(659, 663)]⟩),
  (262321, ⟨1, 11, [(1, ⟨[4231], 1, 0⟩), (6, ⟨[197], 85888626950341377279671, 2361⟩), (10, ⟨[], 920352797740949236348338921720525914292584563211, 4939⟩)], [(97, 6194)]⟩),
  (830833, ⟨0, 1, [], [(911, 283)]⟩),
  (52274161, ⟨0, 1, [], [(463, 663)]⟩),
  (4802611441, ⟨0, 3, [], [(263, 2137)]⟩),
  (16656709681, ⟨0, 2, [], [(359, 1232)]⟩),
  (141451988078598368963321713, ⟨0, 2, [], [(151, 4517)]⟩),
  (400706797255068758036954693985521, ⟨0, 1, [], [(109, 1652)]⟩),
  (59416196556663663338167408436938801, ⟨0, 1, [], [(149, 1900)]⟩)]

private def bucket50 : List (ℕ × Row) := []

private def bucket51 : List (ℕ × Row) := [(179, ⟨81, 20, [(4, ⟨[93853931], 1, 0⟩), (6, ⟨[465900166691], 1, 0⟩), (10, ⟨[], 1476506973452541937787, 2180⟩), (12, ⟨[], 13773436437177678648842599, 2588⟩), (16, ⟨[], 8614271778343053099690062630693, 3185⟩), (18, ⟨[], 35792133474583554973841412894654212574781, 4176⟩)], []⟩),
  (307, ⟨1, 18, [(4, ⟨[1621, 1051], 1, 0⟩), (6, ⟨[1274564409623], 1, 0⟩), (10, ⟨[], 12135499643725165489, 1965⟩), (12, ⟨[20390887542170848365521], 1, 0⟩), (16, ⟨[], 22053675034602274485575902995876173, 3536⟩)], [(17, 1898)]⟩),
  (499, ⟨0, 6, [(4, ⟨[55918991], 1, 0⟩)], []⟩),
  (563, ⟨0, 6, [(2, ⟨[10243], 1, 0⟩), (4, ⟨[100648118041], 1, 0⟩)], []⟩),
  (691, ⟨0, 8, [(6, ⟨[], 17816270082563, 1364⟩)], [(149, 1117)]⟩),
  (883, ⟨0, 8, [(4, ⟨[], 55327652971, 1106⟩)], [(199, 1417)]⟩),
  (947, ⟨0, 3, [], []⟩),
  (1459, ⟨0, 2, [], []⟩),
  (1523, ⟨0, 2, [], []⟩),
  (1907, ⟨0, 2, [], []⟩),
  (2099, ⟨0, 2, [], []⟩),
  (68147, ⟨0, 2, [], [(113, 873)]⟩),
  (319411, ⟨0, 8, [], [(137, 4458)]⟩),
  (4534771, ⟨0, 2, [], [(2129, 974)]⟩),
  (5229043, ⟨0, 6, [(4, ⟨[], 4951217315114730776265551, 2543⟩)], [(13, 4263)]⟩),
  (10332211, ⟨0, 8, [], [(103, 5758)]⟩),
  (160174771, ⟨0, 2, [], [(257, 1209)]⟩),
  (15954977651, ⟨0, 3, [], [(647, 2202)]⟩),
  (9619414659135667, ⟨0, 1, [], [(461, 492)]⟩),
  (30223862073379814571187, ⟨0, 2, [], [(5581, 3795)]⟩)]

private def bucket52 : List (ℕ × Row) := []

private def bucket53 : List (ℕ × Row) := [(53, ⟨9062, 37, [(4, ⟨[5581], 1, 0⟩), (6, ⟨[778986167], 1, 0⟩), (10, ⟨[178250690949465223], 1, 0⟩), (12, ⟨[11681692691969], 3297113, 671⟩), (16, ⟨[4013], 121936356626073149, 1759⟩), (18, ⟨[229], 48462152114082501880441639027, 2954⟩), (22, ⟨[], 370555349068349587926562507, 2736⟩), (24, ⟨[5581], 1, 0⟩), (28, ⟨[], 557561594627818128454615555736113703293876861, 4607⟩), (30, ⟨[], 5451909197716512648567801549394409749475252856973123, 5327⟩), (34, ⟨[5581], 1, 0⟩), (36, ⟨[], 120838084300705448509353018182383428941167922570541284445173581, 6393⟩)], []⟩),
  (181, ⟨0, 24, [(6, ⟨[4338835663], 1, 0⟩), (10, ⟨[52198426022458982993], 1, 0⟩), (12, ⟨[], 1243222805588133145313080453, 2790⟩), (16, ⟨[], 1334330052880007782765169510725896497, 3720⟩), (18, ⟨[], 43713986862401934971169718340891095138399, 4185⟩), (22, ⟨[], 101773284709396412846629241478530447963663365783, 4840⟩)], [(59, 1066)]⟩),
  (373, ⟨1, 9, [(4, ⟨[19408913261], 1, 0⟩), (6, ⟨[93115265278967], 1, 0⟩)], [(461, 132)]⟩),
  (757, ⟨0, 4, [], [(59, 86)]⟩),
  (821, ⟨0, 4, [], []⟩),
  (1013, ⟨0, 3, [(2, ⟨[14071], 1, 0⟩)], []⟩),
  (1973, ⟨0, 2, [], []⟩),
  (2293, ⟨0, 2, [], []⟩),
  (10037, ⟨1, 2, [], [(48037081, 768)]⟩),
  (2573621, ⟨0, 1, [], [(487, 565)]⟩),
  (192750517, ⟨0, 1, [], [(263, 421)]⟩),
  (1205476469, ⟨0, 4, [(2, ⟨[], 1453173518518184431, 1870⟩)], [(157, 3195)]⟩),
  (2919196853, ⟨0, 1, [], [(17, 41)]⟩),
  (41284013010997, ⟨0, 3, [], [(571, 3741)]⟩),
  (3614552054510785497940517237, ⟨0, 2, [], [(991, 4604)]⟩)]

private def bucket54 : List (ℕ × Row) := []

private def bucket55 : List (ℕ × Row) := [(311, ⟨1, 11, [(6, ⟨[232096537], 1, 0⟩), (10, ⟨[369211100186859029135807], 1, 0⟩)], []⟩),
  (439, ⟨0, 8, [(4, ⟨[37226181521], 1, 0⟩), (6, ⟨[], 910093483307, 1231⟩)], [(1049, 150)]⟩),
  (503, ⟨1, 6, [(2, ⟨[19501], 1, 0⟩), (4, ⟨[64141071121], 1, 0⟩)], []⟩),
  (631, ⟨0, 10, [], [(269, 742), (587, 828)]⟩),
  (823, ⟨0, 4, [], []⟩),
  (887, ⟨0, 3, [(2, ⟨[60589], 1, 0⟩)], []⟩),
  (1399, ⟨0, 2, [], []⟩),
  (1783, ⟨0, 2, [], []⟩),
  (1847, ⟨0, 2, [], []⟩),
  (2039, ⟨0, 2, [], []⟩),
  (14071, ⟨0, 1, [], [(1013, 182)]⟩),
  (1940599, ⟨0, 4, [], [(167, 2164)]⟩),
  (778986167, ⟨1, 6, [(2, ⟨[606819449156338057], 1, 0⟩), (4, ⟨[], 33475440309245235533746923537320531, 3555⟩)], [(53, 5669)]⟩),
  (4499415031, ⟨0, 4, [], [(41, 3123)]⟩),
  (23582627392631, ⟨0, 1, [], [(4013, 751)]⟩),
  (93115265278967, ⟨0, 1, [], [(373, 722)]⟩),
  (27935336611728311, ⟨0, 2, [], [(45319, 2024)]⟩),
  (210988204328838971959, ⟨0, 1, [], [(293, 219)]⟩),
  (32142180034067960734115528951, ⟨0, 1, [], [(709, 1311)]⟩)]

private def bucket56 : List (ℕ × Row) := []

private def bucket57 : List (ℕ × Row) := [(313, ⟨1, 17, [(4, ⟨[875335231], 1, 0⟩), (6, ⟨[32528030679467], 1, 0⟩), (10, ⟨[], 45496715226775242238997, 2333⟩), (12, ⟨[], 68230482393564369051965163217, 2969⟩), (16, ⟨[], 8513323650861412285292940499857514436561, 4111⟩)], [(103, 1815)]⟩),
  (569, ⟨1, 5, [(4, ⟨[751], 1, 0⟩)], []⟩),
  (761, ⟨1, 4, [(2, ⟨[579883], 1, 0⟩)], []⟩),
  (953, ⟨1, 3, [(2, ⟨[5023], 1, 0⟩)], []⟩),
  (1657, ⟨0, 2, [], []⟩),
  (1721, ⟨0, 2, [], []⟩),
  (1913, ⟨0, 2, [], []⟩),
  (2297, ⟨0, 2, [], []⟩),
  (5113, ⟨1, 12, [(4, ⟨[13080080081], 1, 0⟩), (6, ⟨[10768274427527], 14686393, 738⟩), (10, ⟨[3016442826067111579027810742400547], 1, 0⟩)], [(71, 4256)]⟩),
  (5881, ⟨0, 3, [], [(1214826131, 880)]⟩),
  (18041, ⟨0, 7, [(6, ⟨[], 231220111734218208743, 2097⟩)], [(13, 2822)]⟩),
  (704761, ⟨0, 1, [], [(839, 369)]⟩),
  (2180921, ⟨0, 2, [], [(331, 868)]⟩),
  (2666986681, ⟨0, 3, [], [(227, 2667)]⟩),
  (15595887414521, ⟨0, 2, [], [(1987, 1700)]⟩),
  (40911050578149780601, ⟨0, 3, [], [(43, 5209)]⟩)]

private def bucket58 : List (ℕ × Row) := []

private def bucket59 : List (ℕ × Row) := [(59, ⟨12387, 10, [(2, ⟨[3541], 1, 0⟩), (4, ⟨[181], 1, 0⟩), (6, ⟨[4691, 757], 1, 0⟩), (8, ⟨[3541], 1, 0⟩)], []⟩),
  (251, ⟨1, 20, [(2, ⟨[1471], 1, 0⟩), (6, ⟨[251059142817757], 1, 0⟩), (10, ⟨[], 996485371546731729076261, 2471⟩), (12, ⟨[62779574892815645663533519513], 1, 0⟩), (16, ⟨[], 249180043038801367302733789834105034017, 3954⟩), (18, ⟨[], 1207214305487490710839975196313994249, 3715⟩)], [(113, 1538)]⟩),
  (379, ⟨1, 9, [(4, ⟨[45869891], 1, 0⟩)], []⟩),
  (443, ⟨1, 17, [(4, ⟨[15971], 219721, 550⟩), (6, ⟨[217869037], 34770289, 776⟩), (10, ⟨[], 4648227196802681694379, 2231⟩), (12, ⟨[], 4404360096179607343163757878077, 3155⟩), (16, ⟨[], 50656081042653485336569077077586023, 3573⟩)], [(67, 2844)]⟩),
  (571, ⟨2, 19, [(6, ⟨[41284013010997], 1, 0⟩), (10, ⟨[], 8808628862455349608700119, 2568⟩), (12, ⟨[], 3309226438105732213448334229, 2833⟩), (16, ⟨[], 127920157219911700633452265518208659917429537, 4542⟩)], [(31, 1751), (461, 1493), (2393, 799)]⟩),
  (827, ⟨1, 4, [(2, ⟨[684757], 1, 0⟩)], []⟩),
  (1019, ⟨0, 3, [], []⟩),
  (1531, ⟨0, 2, [], []⟩),
  (1723, ⟨1, 16, [(4, ⟨[1445413861], 1, 0⟩), (10, ⟨[], 1767667399325495343379133, 2496⟩), (12, ⟨[], 55226652022619479793648525108175427, 3577⟩)], [(41, 5022)]⟩),
  (1787, ⟨0, 2, [], []⟩),
  (1979, ⟨0, 2, [], []⟩),
  (3323, ⟨1, 2, [], [(73, 499)]⟩),
  (27259, ⟨0, 1, [], [(193, 318)]⟩),
  (28411, ⟨0, 10, [(6, ⟨[], 18135787117613230353787073, 2601⟩)], [(3500201, 4653)]⟩),
  (1424443, ⟨0, 1, [], [(1193, 43)]⟩),
  (5885051, ⟨0, 2, [], [(367, 1177)]⟩),
  (53306107, ⟨0, 5, [(4, ⟨[], 8074355653340698936673238920201, 3182⟩)], [(109, 3818)]⟩),
  (585604027, ⟨0, 6, [(4, ⟨[], 44869290061550428223518235328061, 3259⟩)], [(103, 5330)]⟩),
  (7960598843, ⟨1, 6, [(2, ⟨[63371133947133537493], 1, 0⟩), (4, ⟨[], 3159638565885970470399839957774658431, 3758⟩)], [(151, 5786)]⟩),
  (2141993519227, ⟨0, 1, [], [(17, 852)]⟩),
  (2585122674619, ⟨0, 2, [], [(101, 2391)]⟩),
  (3937230404603, ⟨1, 4, [(2, ⟨[9536078993286905341], 1, 0⟩)], [(23, 4632)]⟩)]

private def bucket60 : List (ℕ × Row) := []

private def bucket61 : List (ℕ × Row) := [(61, ⟨9253, 24, [(6, ⟨[52379047267], 1, 0⟩), (10, ⟨[4242586390571], 1, 0⟩), (12, ⟨[], 2698588123869212594293, 2206⟩), (16, ⟨[362759437743508955104646759], 1, 0⟩), (18, ⟨[607127818287731321660577427051], 1, 0⟩), (22, ⟨[], 40957844886377442763169709027626155549, 3873⟩)], []⟩),
  (317, ⟨1, 10, [(4, ⟨[2961121], 1, 0⟩), (6, ⟨[13739597803], 1, 0⟩)], []⟩),
  (509, ⟨1, 6, [(2, ⟨[6037], 1, 0⟩), (4, ⟨[6114099671], 1, 0⟩)], []⟩),
  (701, ⟨1, 17, [(2, ⟨[492103], 1, 0⟩), (10, ⟨[], 322411222976532914376077399, 2729⟩), (12, ⟨[], 14100554566988321308501374085194613, 3516⟩), (16, ⟨[], 24853508084130541684710794031038488142140841, 4468⟩)], [(89, 3810)]⟩),
  (829, ⟨0, 7, [(4, ⟨[], 93249971, 820⟩), (6, ⟨[], 4577127690644741, 1612⟩)], [(11, 919)]⟩),
  (1021, ⟨0, 3, [], []⟩),
  (1213, ⟨0, 3, [], []⟩),
  (1277, ⟨0, 2, [], []⟩),
  (1597, ⟨0, 2, [], []⟩),
  (1789, ⟨0, 2, [], []⟩),
  (2237, ⟨0, 2, [], []⟩),
  (24061, ⟨0, 10, [(6, ⟨[], 1750240756974145601201, 2187⟩)], [(109, 4251)]⟩),
  (59581, ⟨0, 10, [(6, ⟨[], 395890950235806084732638099, 2739⟩)], [(113, 4976)]⟩),
  (617341, ⟨0, 4, [], [(2017, 2448)]⟩),
  (8576317, ⟨0, 4, [], [(173, 2721)]⟩),
  (37140797, ⟨1, 7, [(2, ⟨[1609, 51157], 1, 0⟩), (4, ⟨[], 1902851459131659791479107331261, 3118⟩)], [(37, 4909)]⟩),
  (4097920381, ⟨0, 3, [], [(1087, 2201)]⟩),
  (15100497917, ⟨0, 4, [(2, ⟨[228025037356421836807], 1, 0⟩)], [(101, 3889)]⟩),
  (31130721917, ⟨0, 4, [(2, ⟨[], 1990436931425263, 1575⟩)], [(167, 3573)]⟩),
  (9536078993286905341, ⟨0, 1, [], [(3937230404603, 1954)]⟩)]

private def bucket62 : List (ℕ × Row) := []

private def bucket63 : List (ℕ × Row) := [(127, ⟨1286, 24, [(4, ⟨[262209281], 1, 0⟩), (10, ⟨[47834644354838156839], 1, 0⟩), (12, ⟨[], 17745074512381246528093441, 2600⟩), (16, ⟨[], 4616286038541669433183364625464321, 3466⟩), (18, ⟨[], 74456077515638586287814488044114033537, 3900⟩), (22, ⟨[], 19369349555573971915591022666834837417546889857, 4766⟩)], []⟩),
  (191, ⟨1, 18, [(6, ⟨[10627], 1, 0⟩), (10, ⟨[], 64955127378814706256961, 2349⟩), (12, ⟨[1483], 1347929376588283529, 1866⟩), (16, ⟨[], 3153651086937051299292748168322873857, 3758⟩)], []⟩),
  (383, ⟨1, 8, [(2, ⟨[147073], 1, 0⟩), (4, ⟨[7621], 257351, 557⟩), (6, ⟨[24918639887359], 1, 0⟩)], []⟩),
  (1087, ⟨0, 11, [(4, ⟨[4097920381], 1, 0⟩), (6, ⟨[1651113709150307137], 1, 0⟩), (10, ⟨[381890583129299203178561], 1, 0⟩)], [(257, 2727)]⟩),
  (1151, ⟨0, 3, [], []⟩),
  (1279, ⟨0, 2, [], []⟩),
  (1471, ⟨0, 15, [(10, ⟨[], 4532707776990342372167053, 2539⟩), (12, ⟨[], 102718202448455962998021356542005747073, 3914⟩)], [(251, 4345)]⟩),
  (1663, ⟨0, 2, [], []⟩),
  (2111, ⟨0, 2, [], []⟩),
  (2239, ⟨0, 2, [], []⟩),
  (5503, ⟨0, 2, [], [(929, 264)]⟩),
  (10303, ⟨2, 12, [(4, ⟨[30241], 372649725281, 1191⟩), (6, ⟨[], 9419343444813078071359, 2262⟩), (10, ⟨[], 13479666657447977494975605754806702753473, 4132⟩)], [(101, 4742)]⟩),
  (46399, ⟨0, 6, [(4, ⟨[], 4634937078179747201, 1922⟩)], [(43, 2589)]⟩),
  (86143, ⟨0, 5, [(4, ⟨[], 117916834261, 1140⟩)], [(293, 2317)]⟩),
  (103231, ⟨0, 5, [], [(709, 2578)]⟩),
  (459007, ⟨0, 2, [], [(677, 627)]⟩),
  (5064511, ⟨0, 5, [], [(283, 2918)]⟩),
  (46753151, ⟨0, 2, [], [(347, 1318)]⟩),
  (875335231, ⟨0, 4, [], [(313, 3413)]⟩),
  (3117376319, ⟨0, 2, [], [(241, 1442)]⟩),
  (502628805631, ⟨0, 3, [], [(89, 3395)]⟩),
  (18145704541823, ⟨0, 4, [], [(151, 4242)]⟩),
  (24837228904511, ⟨0, 4, [], [(103, 4474)]⟩),
  (24918639887359, ⟨0, 1, [], [(383, 525)]⟩),
  (369211100186859029135807, ⟨0, 1, [], [(311, 26)]⟩)]

def table : Table := #[bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9, bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19, bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29, bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39, bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49, bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59, bucket60, bucket61, bucket62, bucket63]

def support : ℕ := fromLimbs [54093979439105390310151276838677534328611240186408272280659066849768424786913, 65316476396489553993566566370415705399487637089680382753267598103356294744247, 62977072486940099231736711902429533975152395515972878862280816909178196791602, 93690148217068854851948092575667454416148506071498945002325132330012651713734, 43137010082491492129484531051637346649077007415301156617047287125888046148117, 47882008562521919304283907212943056555706603353403901680311023491772909835344, 17372612631219872966408368365349217221621194712032210703679730139919791647942, 11616419239974122420433604280546735007805931669203437111478753925846680542651, 15338131906617871061337991600457504097843376390783674752807746293891379144118, 85112017853114573747041705878084702828842312287434264367825550048169483072859, 41144057931238973732332579563636194813244695222309325380764896366310354378057, 92990852859496713347099131559248107627056848575387897400032517375185854618980, 11686305737100317520301054866289289279570008102634529629097072146662229021348, 80667032117952428936934700074515995779052850023387127143541793447431637645493, 52508480886380477497926547323507483976646894925683357068774955469712248817266, 641181656511349048481756639029745361776691897010021926218580948555612443628, 6934247748468030045055542973087396488082918592018500764516554447198707732070, 38605207366757986548332652400898336256124949602952743800638412233345685135625, 109063229215419958180629169000505264266845844258696026122188754701256288337360, 21500786215644928140424392177475090532602752263856305909827816082743339498239, 82165684171481153404864401014165473576376931651181697595729546791194693216950, 99634648775107337111165144429006139718820069329568311114701260643188215030975, 19644232731505469323351743062234456356675788866947886498570646648711329198317, 35780554372953835060486572261606044220073270916994891395943788662475851890874, 89191756182817897934464681425696748055985272824058886839910523571459001953003, 30491151656629545602358469494739838808226599727599232307927048132395255754989, 96257810654204703770044847064248266440311403127789566174437755213446384260802, 29587807733595972058687068821824289870434264447834043350063080798627893187316, 101640603219334731516685214837317835680172576955245108470331939689424810236052, 38001605381056036325831980914512865913266784005008516447063096552507544913928, 113009095222137129298956501804593690500816685765869374311819238076637756820930, 3414552131516970563233155178653521524975250661975470023260098386280725269033, 96990268555795760508766796616166355045138811128590782540344246265281929800707, 43824342737977326310176305406600596104586133257260996258626030956858919122087, 68034832230088410638006665686458948363289414141629928265555469854302129178504, 9963175328211780123507940881186839893515128182608926197736004885343414241769, 65052661974465684116400893155478854363321673541711859468223028231126970315913, 75538473261505873692379217433626449612391399058885741812911101599710057502904, 90750384859926479857981905600926825596735519160817730011632039236092997787827, 66710409193297328882702542660831205227440694153185403730002575220126828268276, 112705619464790046580444926675561714914748587148733142371238089265758897262744, 40772628222317855347839655396654465109831548688706457534299841173079884040098, 107879155355925185924257846154678224006255831616818357835778825332881925480207, 91442670822795002885694207785494147667952815184352976483475459264958664385707, 74330830389666857781577104242463980622056662022451752340548084227472125283658, 102403769913293182090271452903774692810849524872976532974579133544174545583081, 17722508443626841991918516820619172053645481296327062954642191485377731716362, 114991861789948890097380509616482124010931768864165014916730285043035382345440, 103239808720518571254293131422715515291408160815133099161797708518824918449269, 35635981098494316653595086130559293278473600379413772180381378240819929664084, 90282277666714452949110680738341935859409459508149077109837698336660435828189, 33493947127790601976675455633551614357393740045449072529108167414814227310072, 52083423657304639558114206235426553637373464800258931002433493977085665066637, 70544744969968741214526398704821651197782507674062998622654154509808377215828, 37056086858315462544867547028969157098417298258592976815236592557346161478704, 58598191047906971710364723993799173968426798025144928997197902010460699192382, 19990439531428918533483948234952305161256037253889515742336644004980952307109, 77678767285879542797197060380361575248654022292365169961216727714770444279421, 44675580119544754242895414493383147217627765019400508039983689692573879173216, 54420124193927543806191908833603564123054107887489270082523229806031632896268, 3701135879594837428924206746034034809669272717627143662400839428521825181520, 11760656660427846185624219302828400454929111407978264111828649614460564837716, 9194533019220179366441548793007119462173623447554809803319924303252976236520, 55454249551701272968734307377181268738908543865549402421398246086971544204405, 18505013854186114636586802926512742518144420879213625818000604047598679563225, 58136752916718247014543704470629899060524589774527011968400576274802554212737, 26264695187975111494222735622401730058072779901773026935042174589465772406412, 65142285026355303672837110921354507245214241564509564704934308382735978603312, 46648807452593831464058663079649143914114568995279484460383284404799344640444, 48023882826408627627490297399231930107586044821291550450188200722215738062381, 35308794010679002241242219863602441823710046954099930049469415447453059359268, 89236233738082060236361886326070200168149239329446692855253303400102234045286, 27272303951689499153254094800434242210329785417740143793945955774029530576916, 32110558115298801665523592569952798279092794421496754147074313303022561991604, 46074416095259081549749172226166188504429754491225363847112547311475141520526, 34730067688604024551397486430101495781600889928585398184292095458281053795637, 69268556501285933131173231448924814413337609907799547591936657420900931616598, 1273872644500173894213310303652781228184852444529104602886070474788463541918, 8420466399404068452824189560452368558949055433709385922935336858903414258035, 36835524277529289492237127268532646347596568089729085011285217576344975829663, 94587892622611353442352494814394560588907615735438574233118896107019783960086, 103832242683262332535574784812619954609118831046163222089182093013465082310678, 72781360816375765688096749798363193755099144993771896032548548790401213068002, 63850123100191968608600991723583513859061003334414692217962557889405535989820, 39801808928188432043839894219532821833119450357727308252572380951277931994177, 7663180843229874622631301656352568468338712315833206441793728740028108312866, 105685852551127480626665443600400613658569057952635225574679116329215186837917, 51786500076482926697153012112921692122394393268796690899866867269621670394115, 2802183911102562541798396108252886859542067968763616951037925257084678629461, 65035412370179067735662329779068125265121745953586278081099278268202919402205, 52970703217761614434169304681860687938810642399785971843832694732974620269119, 52871949140013080588466886570823645028666366690998622448697353047581444368624, 47111142496789134204727440374910112465982378801171389451670639133452285944449, 33371541452322455656223462400370013918897907937103629687631598470488990176174, 95184551322361377844323394969363636959969115988477845310623624295244507489544, 43407192815281431485561422215400755020404872302446261581825273986887926806867, 105868081330572149759197574456730870619274813954008201016105260570789847250078, 26108293836735913920693080972697340010079708541644736663026066291121186164977, 9098502166678832965539174427639062442208853384209303704071289613473935227293, 104355093477919716738115966521198060377203409922895894123327081198350522799138, 62122818719245044379114293765922719928880491119101527137374081089871102058764, 66070526557581909705574930552147053209064387039117684146500308800457744235720, 95360104255949533950951680885234437779716436249724514183938274750068352882470, 70609583262840015720573310309641880408161382841101971195012972637748966035947, 69323531319308639795009097623916569226207925126953102417550284640638590742133, 37365325795639023526785762417907239381443548998043115373517826901442472954519, 107464437729303443978955544507545757191696914136511738787864317336622176222384, 26331970674650920954957076953189427827604975542283036616699159868251980854814, 25230119925821436443842377155777154244070938518414320082258496508045317409279, 43437665041610856975041356066472897188046409075229320185168966790334427597881, 9784049296373934993886544408245250834122502600912226560739265153172865624770, 96171627835665475471366226325535502334067220894451709242552297660493307776943, 46450176588137925364115918392631483891678587482509180169801133270580428517021, 85795746554938102671644230980280082619259841754062257468685835265907960832751, 113194869303749380326692336193597870355044645754995010586017669742799382502315, 7565605273734968089424291473389506026631626145415236034674216941666565108545, 23294217589166359867368499458279109078563853750483408504281422322970429492554, 102945993012702092992679628793829068454495497356675018308300986084946251639698, 43988904669890421601090732132023529381834734661253349754379089186247364496869, 19690597868426889368391734583294744618315741226016362774021998231940769799140, 31219305338028412228660133422556416617634735535959918146657125813673567692528, 39971047376386599812624313718949717876528589750381639264613187836084739469524, 68162806452358022879068342752240987851391452487335269123202570943663398850116, 57360035503072522836783030565274023277195515199606248868572308522920993592561, 317368494429554125663596351143434725851016000094065864955181606462624616327, 167270085267690333420500742794039763209980]

private def inverse : ℕ := fromLimbs [105281307212832015646624367169558185093015302843287313392017117172364038500339, 38045440207892537213891869019177260274651169901338921940693719489845306930959, 12448756283110227609212802124885293264437525416139164917101531178272164190807, 41884828590421852214225821446019660524453019486631393407417190453018426979218, 62985358583940095256034996169984332938562387642178084634140588058712644350749, 2451824604145982980042939233957933415483456261243229392411808569419739282574, 85351297304206604752083982244007499383160863200897982707262451988502294465578, 31171044878604495045688958101945129913069618499440068541280740993169396708766, 107184011031925105086646280796399150176606694969236436430591355285256665074647, 66842360224794391525582506769347150496234791605407302828513439916781492904307, 24765239248357031316257756801435989419365218852226956494292561132800260218585, 89769776886777213651275137637956289329117558728470342511134252966452301871569, 57381689070615023594139346578555210788149940218848464298704362940173378394726, 111638482936187522283346476907570485209497327746638335380203979636971089962296, 115496675705862808312426380605406098838315071064401584696724684364566806055448, 48275828951241244864930608958016131136188839799796075492920424651664893857587, 93611359107988863970478400108064871215668735355863522414775884155348423068697, 95652759028373204128726935312554356437248111643589466752199408916250160277705, 66918678431476377645474431563977506618906863086431557812618885949344430043324, 31881240340069313880975599342742033028422898021600843075980947981716225147806, 1279646298243325475216998298209291240059528506692538271858970159193912800237, 31850807694905980055280580849312569878648723315405463234428254007057353783173, 103918252713354984237236319281972939974948250679528331828823728017865281268991, 20302495242814585394177614542468756665130696476276598628564503117319365146486, 99348991076636291429126031810595051157366521643679515185591294003687650977933, 73182061749969283578896374874579830356329486236713067542096493498565469711504, 18976015018811479612237054743791377552261067435494693131332767850807112085276, 36713879225317310213438708948988483076003389812855649229917835041332106067810, 63145845009534400812944754764445904877127721355584608378438926138818457269001, 53888731591005687809748363307878837993774793139117061601034626190344515702305, 7489491180699656056986174738056919272036854475568813089627010071973635432493, 25373528985018041001728186847832992896715384146182487336058443769878728806017, 39477187783799098188212454839520827940767041873529686132750788355362881400315, 34779584703878863674082514903959072703776412121104805474589391091038651834973, 46880914043433356969479276035975442694253180605970463007558047941185752646379, 24415669482736122463736184856097038091526268765140550635966347848058970754723, 8794595395461291543937482223571325633073970665372021100800381336429050945688, 72852652148780103731951219526774122766218995225018797640778996508310936828534, 53365321947942112704491400133970483902492551181061729895568567510275045863609, 42954875325309115109463791787132612873042925473543049907433546854551880619562, 37427127677531011009862092311317109226260323454323618389837676689652543007973, 66604161693453465209183542308507644173461718382545164055305250009861232552159, 79799949289854895758425085723991755214339137628414272310234630354283111862453, 18323301154210022421502080150340319843910312737611434113843116243851230937026, 68905989508714497146895577300894263543763141790338384556965005410715570740569, 31159948315963718411936327361297169831932297819586726864986358742170543604042, 23014818787245536800800889317090222899544654740882127468234179602521852321719, 74247090157597804901055615400718937145758711543609132724783088467681039064271, 54596845655571079664084633429786081542230455962181315169887634554767707913305, 66498341232454344340174112948093501373221885438448176882576949275094963964203, 69293835269720749882665144756974778927376306454485173340251307048951497801715, 43367983087473509222719621287095595156623550999623046971043056973560370965209, 67333925801480545040767651565928603078170113469560260725347506401027596826036, 26049234141240774503840426427365453330295226557285113888314512422582293701129, 85117631669386224137051818828603468795192049351021750717880711690207633776425, 33149103137094771056076159154474487699362982371160216975853814564798632594181, 28757508037858240222963388641500308962409587178530257034205668333608899278563, 101190464088304679365779393186755075880891840374363609580516168233322950696229, 6898516244774923575426580424920037190503460811041692587035532075251912975695, 88661302665088571449791281386163837384956823197191062469083497681708579844393, 28879556981458280665151091443814514789726792720900706875565137841966272694697, 39394552483258244790728298998579623843153057044577236074031974968742210705586, 5686896897683000330005013862863203991190544259523703667224930741387064439997, 12439977610437189189722905089306907489927336407116733210832577577554065485674, 87222079865669993254992574763762346289514764299195961509095837412967236371079, 22059740116071980817254817641667908309154109307520527416845469546061089389608, 106930576782866147075822044339995990024385519635512643088683985255089926500372, 9411891488755672265558354610284790881721618941099932630030237319615739631256, 49781772296926112217279397733292581696785205150378320925612970153599211518431, 80802719065204120937813087536837691002015189755168847372165848633759642639679, 56981103728878777559544667679143993138834101172362773180533658133349980293341, 94695932428684175341742850792746187641738600927756121821315485149450465431406, 97858695658747078935212527552025028569953121419703337781950379127958854231094, 43555787021193509434680774262747407148673198541731473852041375690487807502273, 82483730378405679898954303024252403416419016861501026353996715563363407323258, 114194500093027576332312844674015743885363608822632394342994366025500483663429, 9970105724329853638291690054525648593284066451710292664209903478297196274499, 24917538420491736519550383309026242776701478450171172513257160620239084470997, 82598644165896151861341064414462149244634378100761251388936794102862399157977, 31599399326633736707209503434717932925255946509902994379249901981418304915230, 54881941474391179532224434929674179714158865171280875208194260861647110691568, 45658501265901650701472243761728071794209446655510170494749299500256584744895, 82475747447119098336101199329439264828225545392925728775172360040334515617049, 57126528909284923803091239274806696751402001754224260746826272761278182491969, 112988386048212387686606525858949567456417788189936311693973117224712407046029, 15583924706043184879370943841605638495189052130980069581445921328030944797452, 44681384724217807723982322315447988196929527319158851951071848341605667348544, 20683227772054625105239613830289429684676985809349482866695357691449634325035, 97602206898404215373689401184540582024491925384173570340098535501829591707149, 98873831323754033888393638418643221431276023030801682838349528794900831948426, 111135573077181815850017534382145719666037023602785147109881979766358149833392, 69756386234387314055058827563857091326814671551407148838454694043109300666021, 79150559701229985193735890150430174918013663734423437053379457256977753440411, 109576642617690522918726362064937252354918324182968378694511706270587534185068, 15037885710621726862887012638775837068758036043473135874485833970674348824864, 588334030195696707672882377755465158496769328154576547368691697586582557645, 2517963858111916655019716397736711605968233212323211409028169716845262400970, 109569570524220016437723029179560337556983324927512389591481931961629372887286, 64404368038494931990290100771156952154791973063461769996558017817979916594255, 40244052434687611380357087666317093271107916540726478075471969603724434117664, 31321797671347631820789378819542512988732876673770522273259078859368073355552, 8275135245950420047818229958645196518623935310619673549555366749065142827726, 99070357430494394947644735509971097168913525874346750299816959558839044133689, 31408387380910654962416367601836362644989880475055404247194312960922150837879, 42797978840116680455413014972120406543272453204828516960055849184455019309577, 25280687551017130935646636387756330874041371360267463185109332901164382272703, 62357793109632403244228676125543757801770639472549545089862048212285530787759, 45987815784370718849105350976879335840310728739466791520596693999144416960679, 75538474334940586188043886691316558213784723079549795259197549389902621594605, 191225906564712701894876838173074541088063551389835340662516427585636222426, 55059307466622728079985211777468368362298792326807916110583777522360171829198, 76290729894450644639951229687533023636982619804317630607589990220488182390636, 22961824281767702878245460677126942608525202119735779353789620564891793306285, 76669887569178513172723106953988028923365836575993380970264633153916591955463, 107777028109805333171679156499985459130435550055815584182394954446316448229098, 37171278857028110161219551659102199510574896714609510113064164809772894436117, 32733232489343571709611670659786887035571453449668346260105995020078331909103, 8840255824938216457499164850289057712434665704920299388596298056584758070754, 78195550550685732722432354288294336707665481914752330259708616022826482835975, 79360730036190374332923215699800087454718462033664478557247090160614113231952, 1411473915654307288057582287172294434265369172196519011018705404416910462614, 43909124744061273504701519852228369752396538484932690383021951906916948224263, 16652661912398202511601657923247740649518977400579514224520162147113402138195, 81955282697373387467495512767921527091056879924066058895435408297161594621133, 64485237151590050266587699101588529499186027363128889355503836601683142696442, 82423612278062986474891339684367943203854]

lemma coprime : support.Coprime (excluded table 28115) := by
  apply ResidualSupport.coprime_of_inverse (u := inverse)
  decide +kernel

lemma coverage : (List.range 2333).all (smallOK table 1995) = true := by decide +kernel

private def validPage (bs : List (ℕ × Row)) := bs.all (fun x => rowOK table known 1995 18000 4483 support x.1)
private theorem checkedPage0 : validPage bucket0 = true := by decide +kernel
private theorem checkedPage1 : validPage bucket1 = true := by decide +kernel
private theorem checkedPage2 : validPage bucket2 = true := by decide +kernel
private theorem checkedPage3 : validPage bucket3 = true := by decide +kernel
private theorem checkedPage4 : validPage bucket4 = true := by decide +kernel
private theorem checkedPage5 : validPage bucket5 = true := by decide +kernel
private theorem checkedPage6 : validPage bucket6 = true := by decide +kernel
private theorem checkedPage7 : validPage bucket7 = true := by decide +kernel
private theorem checkedPage8 : validPage bucket8 = true := by decide +kernel
private theorem checkedPage9 : validPage bucket9 = true := by decide +kernel
private theorem checkedPage10 : validPage bucket10 = true := by decide +kernel
private theorem checkedPage11 : validPage bucket11 = true := by decide +kernel
private theorem checkedPage12 : validPage bucket12 = true := by decide +kernel
private theorem checkedPage13 : validPage bucket13 = true := by decide +kernel
private theorem checkedPage14 : validPage bucket14 = true := by decide +kernel
private theorem checkedPage15 : validPage bucket15 = true := by decide +kernel
private theorem checkedPage16 : validPage bucket16 = true := by decide +kernel
private theorem checkedPage17 : validPage bucket17 = true := by decide +kernel
private theorem checkedPage18 : validPage bucket18 = true := by decide +kernel
private theorem checkedPage19 : validPage bucket19 = true := by decide +kernel
private theorem checkedPage20 : validPage bucket20 = true := by decide +kernel
private theorem checkedPage21 : validPage bucket21 = true := by decide +kernel
private theorem checkedPage22 : validPage bucket22 = true := by decide +kernel
private theorem checkedPage23 : validPage bucket23 = true := by decide +kernel
private theorem checkedPage24 : validPage bucket24 = true := by decide +kernel
private theorem checkedPage25 : validPage bucket25 = true := by decide +kernel
private theorem checkedPage26 : validPage bucket26 = true := by decide +kernel
private theorem checkedPage27 : validPage bucket27 = true := by decide +kernel
private theorem checkedPage28 : validPage bucket28 = true := by decide +kernel
private theorem checkedPage29 : validPage bucket29 = true := by decide +kernel
private theorem checkedPage30 : validPage bucket30 = true := by decide +kernel
private theorem checkedPage31 : validPage bucket31 = true := by decide +kernel
private theorem checkedPage32 : validPage bucket32 = true := by decide +kernel
private theorem checkedPage33 : validPage bucket33 = true := by decide +kernel
private theorem checkedPage34 : validPage bucket34 = true := by decide +kernel
private theorem checkedPage35 : validPage bucket35 = true := by decide +kernel
private theorem checkedPage36 : validPage bucket36 = true := by decide +kernel
private theorem checkedPage37 : validPage bucket37 = true := by decide +kernel
private theorem checkedPage38 : validPage bucket38 = true := by decide +kernel
private theorem checkedPage39 : validPage bucket39 = true := by decide +kernel
private theorem checkedPage40 : validPage bucket40 = true := by decide +kernel
private theorem checkedPage41 : validPage bucket41 = true := by decide +kernel
private theorem checkedPage42 : validPage bucket42 = true := by decide +kernel
private theorem checkedPage43 : validPage bucket43 = true := by decide +kernel
private theorem checkedPage44 : validPage bucket44 = true := by decide +kernel
private theorem checkedPage45 : validPage bucket45 = true := by decide +kernel
private theorem checkedPage46 : validPage bucket46 = true := by decide +kernel
private theorem checkedPage47 : validPage bucket47 = true := by decide +kernel
private theorem checkedPage48 : validPage bucket48 = true := by decide +kernel
private theorem checkedPage49 : validPage bucket49 = true := by decide +kernel
private theorem checkedPage50 : validPage bucket50 = true := by decide +kernel
private theorem checkedPage51 : validPage bucket51 = true := by decide +kernel
private theorem checkedPage52 : validPage bucket52 = true := by decide +kernel
private theorem checkedPage53 : validPage bucket53 = true := by decide +kernel
private theorem checkedPage54 : validPage bucket54 = true := by decide +kernel
private theorem checkedPage55 : validPage bucket55 = true := by decide +kernel
private theorem checkedPage56 : validPage bucket56 = true := by decide +kernel
private theorem checkedPage57 : validPage bucket57 = true := by decide +kernel
private theorem checkedPage58 : validPage bucket58 = true := by decide +kernel
private theorem checkedPage59 : validPage bucket59 = true := by decide +kernel
private theorem checkedPage60 : validPage bucket60 = true := by decide +kernel
private theorem checkedPage61 : validPage bucket61 = true := by decide +kernel
private theorem checkedPage62 : validPage bucket62 = true := by decide +kernel
private theorem checkedPage63 : validPage bucket63 = true := by decide +kernel

private theorem checkedPages : [bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9, bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19, bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29, bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39, bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49, bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59, bucket60, bucket61, bucket62, bucket63].all validPage = true := by
  simp only [List.all_cons, List.all_nil, checkedPage0, checkedPage1, checkedPage2, checkedPage3, checkedPage4, checkedPage5, checkedPage6, checkedPage7, checkedPage8, checkedPage9, checkedPage10, checkedPage11, checkedPage12, checkedPage13, checkedPage14, checkedPage15, checkedPage16, checkedPage17, checkedPage18, checkedPage19, checkedPage20, checkedPage21, checkedPage22, checkedPage23, checkedPage24, checkedPage25, checkedPage26, checkedPage27, checkedPage28, checkedPage29, checkedPage30, checkedPage31, checkedPage32, checkedPage33, checkedPage34, checkedPage35, checkedPage36, checkedPage37, checkedPage38, checkedPage39, checkedPage40, checkedPage41, checkedPage42, checkedPage43, checkedPage44, checkedPage45, checkedPage46, checkedPage47, checkedPage48, checkedPage49, checkedPage50, checkedPage51, checkedPage52, checkedPage53, checkedPage54, checkedPage55, checkedPage56, checkedPage57, checkedPage58, checkedPage59, checkedPage60, checkedPage61, checkedPage62, checkedPage63, Bool.true_and]

lemma checked_rows : (keys table).all (rowOK table known 1995 18000 4483 support) = true :=
  ResidualBound.all_keys (t := table) checkedPages

lemma budget : ((keys table).map (weight table)).sum = 404102 := by decide +kernel

theorem divisor {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500) : ¬n.Coprime 1995 :=
  certify (by decide : Nat.Coprime 2 1995) coverage checked_rows coprime (by decide) (large_tail (by decide) (by decide +kernel)) (by decide +kernel) budget (by decide +kernel) ho hn hs

end Cover1995

namespace Cover2415

private def bucket0 : List (ℕ × Row) := []

private def bucket1 : List (ℕ × Row) := [(193, ⟨1, 18, [(4, ⟨[1394714501], 1, 0⟩), (6, ⟨[1208179545301], 1, 0⟩), (12, ⟨[], 20496159531710402967268271, 2606⟩), (16, ⟨[], 1313213303729485733777638349539, 3101⟩)], []⟩),
  (257, ⟨1, 13, [(2, ⟨[1087], 1, 0⟩), (4, ⟨[398137391], 1, 0⟩), (6, ⟨[160174771], 62273, 493⟩), (8, ⟨[1087], 1, 0⟩), (12, ⟨[], 62808687065057200355608963, 2656⟩)], []⟩),
  (449, ⟨1, 7, [(2, ⟨[2083], 1, 0⟩), (4, ⟨[3703062191], 1, 0⟩)], []⟩),
  (577, ⟨1, 5, [(4, ⟨[77053541], 1, 0⟩)], []⟩),
  (641, ⟨0, 5, [], []⟩),
  (769, ⟨0, 4, [], []⟩),
  (1153, ⟨0, 3, [], []⟩),
  (1217, ⟨1, 3, [(2, ⟨[1482307], 1, 0⟩)], []⟩),
  (1409, ⟨0, 2, [], []⟩),
  (1601, ⟨0, 6, [(2, ⟨[673], 1, 0⟩)], [(163, 1220)]⟩),
  (2113, ⟨0, 2, [], []⟩),
  (6529, ⟨0, 4, [], [(491, 1122)]⟩),
  (26881, ⟨0, 12, [(10, ⟨[], 2940326529998008443733812021851055130676633, 4373⟩)], [(67, 5554)]⟩),
  (40897, ⟨0, 1, [], [(881, 318)]⟩),
  (147073, ⟨0, 3, [], [(383, 1623)]⟩),
  (9170881, ⟨0, 7, [(6, ⟨[], 489297707644466946169672351971881801, 3675⟩)], [(139, 5089)]⟩),
  (262209281, ⟨1, 5, [(2, ⟨[4296301150081], 1, 0⟩)], [(127, 4389)]⟩),
  (16912503169, ⟨0, 2, [], [(89, 1907)]⟩),
  (52753304641, ⟨0, 1, [], [(479, 597)]⟩),
  (4296301150081, ⟨0, 2, [], [(262209281, 2599)]⟩),
  (11681692691969, ⟨0, 3, [(2, ⟨[], 3688160652692260097561863, 2529⟩)], [(53, 3898)]⟩),
  (1651113709150307137, ⟨0, 1, [], [(1087, 1556)]⟩),
  (751670559138758105956097, ⟨0, 2, [], [(31, 4122)]⟩)]

private def bucket2 : List (ℕ × Row) := []

private def bucket3 : List (ℕ × Row) := [(67, ⟨4345, 42, [(4, ⟨[26881, 761], 1, 0⟩), (6, ⟨[522061, 175897], 1, 0⟩), (10, ⟨[1890149702927663], 1, 0⟩), (12, ⟨[126867415853933, 5279], 1, 0⟩), (16, ⟨[443], 2443553221327662287419, 2202⟩), (18, ⟨[751410597400064602523400427092397], 1, 0⟩), (22, ⟨[], 15141765868890987213265947337790570432357, 4137⟩), (24, ⟨[26881], 1, 0⟩), (28, ⟨[], 163044360967198550222223840302868050243276539, 4552⟩), (30, ⟨[], 9002315813304505767134633721874848374856778467448319, 5350⟩), (34, ⟨[522061], 1, 0⟩), (36, ⟨[], 3732823847382355024030115808110850298765213653965105661908125589, 6546⟩), (40, ⟨[], 11207867168022818033774126922694924341712291668853543121663463714443460401, 7522⟩)], []⟩),
  (131, ⟨645, 26, [(2, ⟨[17293], 1, 0⟩), (6, ⟨[211093, 189967], 1, 0⟩), (8, ⟨[17293], 1, 0⟩), (12, ⟨[25061845458479893445539], 1, 0⟩), (16, ⟨[], 7579990718342723909594243943849697, 3488⟩), (18, ⟨[], 227811244689105928218120525955174519, 3641⟩), (20, ⟨[17293], 1, 0⟩), (22, ⟨[], 21169179259842295601898786882680246643293, 4152⟩)], []⟩),
  (643, ⟨0, 5, [(4, ⟨[], 4216801, 682⟩)], []⟩),
  (1091, ⟨1, 3, [(2, ⟨[1191373], 1, 0⟩)], []⟩),
  (1283, ⟨0, 2, [], []⟩),
  (1667, ⟨0, 2, [], []⟩),
  (1987, ⟨0, 5, [(4, ⟨[15595887414521], 1, 0⟩)], [(647, 1128)]⟩),
  (2179, ⟨0, 2, [], []⟩),
  (2243, ⟨0, 2, [], []⟩),
  (10243, ⟨0, 3, [], [(563, 893)]⟩),
  (10627, ⟨0, 6, [(4, ⟨[], 25977783867691, 1381⟩)], [(191, 2365)]⟩),
  (14083, ⟨0, 8, [(4, ⟨[], 50368674550301, 1411⟩), (6, ⟨[], 7801927585025353459681093, 2563⟩)], [(30941, 3116)]⟩),
  (26371, ⟨0, 6, [], [(2053, 2460)]⟩),
  (78787, ⟨0, 1, [], [(1223, 23)]⟩),
  (1482307, ⟨0, 1, [], [(1217, 27)]⟩),
  (3044803, ⟨0, 2, [], [(19, 1337)]⟩),
  (3482179, ⟨0, 2, [], [(2053, 1190)]⟩),
  (21472771, ⟨0, 1, [], [(523, 434)]⟩),
  (45869891, ⟨0, 2, [], [(379, 1099)]⟩),
  (745603139, ⟨0, 3, [(2, ⟨[17933033601040531], 1, 0⟩)], [(137, 2596)]⟩),
  (17615988547, ⟨0, 3, [], [(41, 2788)]⟩),
  (1812169199976451, ⟨0, 1, [], [(349, 763)]⟩),
  (13627953404099290499, ⟨0, 2, [], [(139, 3722)]⟩),
  (2346320474383711003267, ⟨0, 2, [], [(137, 3095)]⟩)]

private def bucket4 : List (ℕ × Row) := []

private def bucket5 : List (ℕ × Row) := [(197, ⟨1, 19, [(2, ⟨[2053], 1, 0⟩), (4, ⟨[661, 2311], 1, 0⟩), (8, ⟨[2053], 1, 0⟩), (12, ⟨[], 3434036198152417405310170981, 2835⟩), (14, ⟨[2053], 1, 0⟩), (16, ⟨[9685006281551157807362016979], 1, 0⟩), (18, ⟨[], 1050918067319996757153479109431053593137, 4018⟩)], [(262321, 379)]⟩),
  (389, ⟨1, 8, [(4, ⟨[126631], 1, 0⟩), (6, ⟨[148933], 1, 0⟩)], []⟩),
  (709, ⟨1, 15, [(4, ⟨[103231], 222841, 550⟩), (6, ⟨[351837221], 8407757, 713⟩), (10, ⟨[32142180034067960734115528951], 1, 0⟩), (12, ⟨[], 16157263201705316569785928208618341, 3522⟩)], [(227, 3168)]⟩),
  (773, ⟨0, 4, [(2, ⟨[598303], 1, 0⟩)], []⟩),
  (1093, ⟨0, 4, [], [(941, 251)]⟩),
  (1669, ⟨0, 2, [], []⟩),
  (1733, ⟨0, 2, [], []⟩),
  (1861, ⟨0, 2, [], []⟩),
  (2053, ⟨1, 13, [(4, ⟨[26371], 2398471, 657⟩), (6, ⟨[3482179], 741816004973, 1222⟩), (12, ⟨[], 5608916637762804392160121986403692383461, 4093⟩)], [(197, 4120)]⟩),
  (2309, ⟨0, 2, [], []⟩),
  (10949, ⟨1, 2, [], [(17, 783)]⟩),
  (148933, ⟨0, 1, [], [(389, 487)]⟩),
  (1353733, ⟨0, 1, [], [(1163, 63)]⟩),
  (43435141, ⟨0, 2, [], [(269, 1258)]⟩),
  (1394714501, ⟨0, 4, [(2, ⟨[], 243183965582497, 1481⟩)], [(193, 3345)]⟩),
  (15798461357509, ⟨0, 3, [], [(13, 3079)]⟩),
  (120547934639675608922684101, ⟨0, 2, [], [(149, 2824)]⟩)]

private def bucket6 : List (ℕ × Row) := []

private def bucket7 : List (ℕ × Row) := [(71, ⟨7138, 24, [(2, ⟨[5113], 1, 0⟩), (8, ⟨[5113], 1, 0⟩), (12, ⟨[], 16644106779792822721873, 2288⟩), (16, ⟨[], 1769685071205156724258530383, 2805⟩), (18, ⟨[], 2132114804102901616229953146908089, 3432⟩), (22, ⟨[], 24527216503956734742426433686815072137, 3850⟩)], []⟩),
  (199, ⟨1, 18, [(4, ⟨[22199431], 1, 0⟩), (6, ⟨[883, 11552213], 1, 0⟩), (10, ⟨[], 8898687692644312818091, 2260⟩), (12, ⟨[], 3876366244480481751001438801, 2841⟩), (16, ⟨[], 6079069502027441361285577335138558401, 3787⟩)], []⟩),
  (263, ⟨1, 13, [(4, ⟨[4802611441], 1, 0⟩), (6, ⟨[192750517], 1, 0⟩), (10, ⟨[3124914562747294549], 1, 0⟩), (12, ⟨[], 162380835016318135643005373, 2699⟩)], []⟩),
  (647, ⟨1, 12, [(2, ⟨[211, 1987], 1, 0⟩), (4, ⟨[15954977651], 1, 0⟩), (6, ⟨[73467869634582697], 1, 0⟩), (8, ⟨[211], 1, 0⟩)], [(43, 2112)]⟩),
  (839, ⟨1, 4, [(2, ⟨[704761], 1, 0⟩)], []⟩),
  (967, ⟨1, 8, [(4, ⟨[], 875296605041, 1229⟩)], [(97, 1537), (1109, 102)]⟩),
  (1031, ⟨0, 3, [], []⟩),
  (1223, ⟨1, 3, [(2, ⟨[78787], 1, 0⟩)], []⟩),
  (1543, ⟨0, 2, [], []⟩),
  (1607, ⟨0, 2, [], []⟩),
  (2311, ⟨0, 6, [], [(197, 1668)]⟩),
  (4231, ⟨0, 2, [], [(262321, 507)]⟩),
  (45319, ⟨0, 9, [(4, ⟨[27935336611728311], 1, 0⟩)], [(11, 3985)]⟩),
  (257351, ⟨0, 2, [], [(383, 1074)]⟩),
  (492103, ⟨1, 8, [(4, ⟨[], 58644182018092057118321, 2344⟩), (6, ⟨[], 142911953984678538540659380141, 3002⟩)], [(701, 4763)]⟩),
  (22199431, ⟨0, 5, [], [(199, 3209)]⟩),
  (251101831, ⟨0, 4, [], [(229, 3149)]⟩),
  (10768274427527, ⟨0, 1, [], [(5113, 1315)]⟩),
  (178250690949465223, ⟨0, 3, [], [(53, 4936)]⟩),
  (228025037356421836807, ⟨0, 1, [], [(15100497917, 1725)]⟩)]

private def bucket8 : List (ℕ × Row) := []

private def bucket9 : List (ℕ × Row) := [(73, ⟨6783, 24, [(4, ⟨[28792661], 1, 0⟩), (6, ⟨[153436090543], 1, 0⟩), (12, ⟨[], 23220132047135956749181, 2303⟩), (16, ⟨[], 4813218291433505544005977993, 2850⟩), (18, ⟨[], 3514000717681733693029076371283563, 3454⟩), (22, ⟨[], 99791439254898834712459730799116101807103, 4222⟩)], []⟩),
  (137, ⟨723, 24, [(4, ⟨[319411], 1, 0⟩), (6, ⟨[745603139, 8933], 1, 0⟩), (10, ⟨[2346320474383711003267], 1, 0⟩), (12, ⟨[], 44038088983707871820318461, 2640⟩), (16, ⟨[8859813646194068340402291825431], 1, 0⟩), (18, ⟨[], 291173513911804236660449587340421782827, 3961⟩), (22, ⟨[], 74274623263518725293909712384249177000468947, 4517⟩)], []⟩),
  (457, ⟨1, 7, [(4, ⟨[43713558101], 1, 0⟩), (6, ⟨[], 1590233913227, 1256⟩)], []⟩),
  (521, ⟨0, 6, [(2, ⟨[283], 1, 0⟩)], []⟩),
  (1033, ⟨0, 3, [], []⟩),
  (1097, ⟨0, 3, [(2, ⟨[1204507], 1, 0⟩)], []⟩),
  (1289, ⟨0, 2, [], [(79, 16)]⟩),
  (1481, ⟨0, 2, [], []⟩),
  (1609, ⟨1, 8, [(4, ⟨[], 14870228231, 1047⟩), (6, ⟨[], 17362260351137681071, 1981⟩)], [(37140797, 1894)]⟩),
  (1801, ⟨0, 2, [], []⟩),
  (1993, ⟨0, 2, [], []⟩),
  (14281, ⟨0, 5, [], [(727, 2140)]⟩),
  (44041, ⟨0, 2, [], [(409, 924)]⟩),
  (1793161, ⟨0, 6, [], [(157, 3662)]⟩),
  (606819449156338057, ⟨0, 2, [], [(778986167, 3778)]⟩),
  (26552618219228090162977481, ⟨0, 1, [], [(17, 2440)]⟩)]

private def bucket10 : List (ℕ × Row) := []

private def bucket11 : List (ℕ × Row) := [(11, ⟨74553, 42, [(6, ⟨[45319], 1, 0⟩), (10, ⟨[1806113, 15797], 1, 0⟩), (12, ⟨[3158528101], 1, 0⟩), (16, ⟨[50544702849929377], 1, 0⟩), (18, ⟨[6115909044841454629], 1, 0⟩), (22, ⟨[829], 108013298342006920657, 2063⟩), (28, ⟨[], 303309617049998388989376043, 2727⟩), (30, ⟨[], 19194342495775048050414684129181, 3221⟩), (36, ⟨[], 13123870546568020030583052192426167, 3513⟩), (40, ⟨[], 180061185392796762724830899873297, 3321⟩)], []⟩),
  (139, ⟨1, 27, [(4, ⟨[9170881], 1, 0⟩), (6, ⟨[2857, 87683177], 1, 0⟩), (10, ⟨[13627953404099290499], 1, 0⟩), (12, ⟨[6449], 8124954544332435409289, 2256⟩), (16, ⟨[], 19560165178137036206087495923461281, 3531⟩), (18, ⟨[], 901961697868223571689299543525526039, 3702⟩), (24, ⟨[9170881], 1, 0⟩)], []⟩),
  (331, ⟨1, 23, [(6, ⟨[604842197, 2180921], 1, 0⟩), (12, ⟨[], 32732118109864405795854003701, 2936⟩), (16, ⟨[], 67830275161005444367425472761751089371, 3895⟩), (18, ⟨[], 2281486702512879669534227181923814808490872549, 4670⟩), (22, ⟨[], 77701375233225267106715861535707412585647494961321, 5137⟩)], [(4271, 3636)]⟩),
  (523, ⟨1, 6, [(4, ⟨[21472771], 1, 0⟩)], []⟩),
  (587, ⟨1, 5, [(2, ⟨[631], 1, 0⟩), (4, ⟨[], 10811854811, 1033⟩)], []⟩),
  (907, ⟨0, 3, [], []⟩),
  (971, ⟨1, 3, [(2, ⟨[919], 1, 0⟩)], []⟩),
  (1163, ⟨1, 3, [(2, ⟨[1353733], 1, 0⟩)], []⟩),
  (1291, ⟨0, 2, [], []⟩),
  (1483, ⟨0, 2, [], []⟩),
  (1867, ⟨0, 2, [], []⟩),
  (1931, ⟨0, 2, [], []⟩),
  (2251, ⟨0, 2, [], []⟩),
  (3019, ⟨1, 13, [(4, ⟨[2551], 855641, 610⟩), (6, ⟨[21570026591], 43933, 478⟩), (12, ⟨[], 332164346234222221862169720642731003, 3657⟩)], [(239, 4297)]⟩),
  (8011, ⟨0, 11, [(6, ⟨[], 709205509254418541, 1838⟩), (10, ⟨[], 1088733366587280456916289190237894007061, 4020⟩)], [(89, 4224)]⟩),
  (735307, ⟨0, 1, [], [(857, 347)]⟩),
  (7908811, ⟨0, 5, [], [(31, 3622)]⟩),
  (95483851, ⟨0, 4, [], [(233, 2568)]⟩),
  (215227848907, ⟨0, 3, [], [(229, 2647)]⟩)]

private def bucket12 : List (ℕ × Row) := []

private def bucket13 : List (ℕ × Row) := [(13, ⟨61543, 42, [(4, ⟨[30941], 1, 0⟩), (6, ⟨[5229043], 1, 0⟩), (12, ⟨[264031], 1803647, 644⟩), (16, ⟨[15798461357509], 1, 0⟩), (18, ⟨[9468940004449], 12865927, 732⟩), (22, ⟨[1381], 2519545342349331183143, 2203⟩), (24, ⟨[30941], 1, 0⟩), (28, ⟨[], 846041103974872866961, 2155⟩), (30, ⟨[], 8170509011431363408568150369, 2874⟩), (34, ⟨[30941], 1, 0⟩), (36, ⟨[], 9250553746651728190158865521747632981, 3806⟩), (40, ⟨[], 391287702091575733090747617444785169589677401, 4592⟩)], []⟩),
  (269, ⟨804, 9, [(2, ⟨[151], 1, 0⟩), (4, ⟨[43435141], 1, 0⟩), (6, ⟨[631], 1, 0⟩), (8, ⟨[151], 1, 0⟩)], []⟩),
  (397, ⟨0, 8, [(4, ⟨[24903325661], 1, 0⟩), (6, ⟨[], 1065704114609, 1238⟩)], []⟩),
  (461, ⟨1, 7, [(2, ⟨[571], 1, 0⟩), (6, ⟨[9619414659135667], 1, 0⟩)], []⟩),
  (653, ⟨0, 5, [(4, ⟨[534027881], 1, 0⟩)], []⟩),
  (1229, ⟨0, 3, [], []⟩),
  (1549, ⟨0, 2, [], []⟩),
  (1613, ⟨0, 2, [], []⟩),
  (1741, ⟨0, 2, [], []⟩),
  (1933, ⟨0, 2, [], []⟩),
  (1997, ⟨0, 2, [], []⟩),
  (5581, ⟨0, 16, [(1, ⟨[2791], 1, 0⟩), (6, ⟨[30223862073379814571187], 1, 0⟩), (10, ⟨[], 29322301079715516700458494403797892911, 3858⟩), (12, ⟨[], 6023215009534896223606007151546520223941, 4096⟩)], [(53, 6035)]⟩),
  (17293, ⟨1, 12, [(4, ⟨[384481], 232611722621, 1170⟩), (6, ⟨[], 26745280894946221262915443, 2618⟩), (10, ⟨[], 217438200001868983714525970991485987709613, 4256⟩)], [(131, 5273)]⟩),
  (522061, ⟨0, 11, [(1, ⟨[], 261031, 557⟩), (10, ⟨[], 1931928526763698181130533652480584851317532778843, 4972⟩)], [(67, 6278)]⟩),
  (1191373, ⟨0, 1, [], [(1091, 116)]⟩),
  (81042426245204504653, ⟨0, 2, [], [(149, 3286)]⟩)]

private def bucket14 : List (ℕ × Row) := []

private def bucket15 : List (ℕ × Row) := [(79, ⟨5936, 24, [(4, ⟨[39449441], 1, 0⟩), (6, ⟨[2017, 1289], 1, 0⟩), (10, ⟨[5479], 1750258119644519, 1569⟩), (12, ⟨[], 4603776500495323586917, 2230⟩), (16, ⟨[], 22632301735946234172923888087, 2919⟩), (18, ⟨[], 14548564098806166089741452511749681, 3518⟩), (22, ⟨[], 86739285180191668834361372170565364637, 3906⟩)], []⟩),
  (271, ⟨1, 12, [(6, ⟨[9170197], 43355341, 786⟩)], []⟩),
  (463, ⟨1, 7, [(4, ⟨[52274161], 1, 0⟩)], []⟩),
  (719, ⟨1, 4, [(2, ⟨[1063], 1, 0⟩)], []⟩),
  (911, ⟨0, 17, [(2, ⟨[830833], 1, 0⟩), (8, ⟨[830833], 1, 0⟩), (10, ⟨[], 5882825302415039208094793083, 2859⟩), (12, ⟨[], 506685755999483649233531029001, 3058⟩), (16, ⟨[], 165543788931117927824524680022311579852222257, 4553⟩)], [(19, 4410)]⟩),
  (1039, ⟨0, 3, [], []⟩),
  (1103, ⟨0, 3, [], []⟩),
  (1231, ⟨0, 3, [], []⟩),
  (1423, ⟨0, 2, [], []⟩),
  (1487, ⟨0, 2, [], []⟩),
  (1871, ⟨0, 2, [], []⟩),
  (1999, ⟨0, 2, [], []⟩),
  (2063, ⟨0, 2, [], []⟩),
  (189967, ⟨0, 1, [], [(131, 27)]⟩),
  (510031, ⟨0, 3, [], [(349, 1303)]⟩),
  (55918991, ⟨0, 1, [], [(499, 520)]⟩),
  (947963087, ⟨0, 3, [(2, ⟨[], 898634015262532657, 1848⟩)], [(227, 2166)]⟩),
  (4338835663, ⟨0, 5, [(4, ⟨[], 490687113908765247030042113775491, 3366⟩)], [(181, 4230)]⟩)]

private def bucket16 : List (ℕ × Row) := []

private def bucket17 : List (ℕ × Row) := [(17, ⟨45063, 41, [(2, ⟨[307], 1, 0⟩), (4, ⟨[88741], 1, 0⟩), (6, ⟨[25646167], 1, 0⟩), (8, ⟨[307], 1, 0⟩), (10, ⟨[2141993519227], 1, 0⟩), (12, ⟨[2919196853], 212057, 548⟩), (14, ⟨[307], 1, 0⟩), (16, ⟨[1749233, 10949], 2699538733, 971⟩), (18, ⟨[202607147], 291973723, 871⟩), (20, ⟨[307], 1, 0⟩), (22, ⟨[26552618219228090162977481], 1, 0⟩), (24, ⟨[88741], 1, 0⟩), (26, ⟨[307], 1, 0⟩), (28, ⟨[], 70980109561960974754677308863, 2971⟩), (30, ⟨[], 2126938024353332128961306155165339, 3432⟩), (32, ⟨[307], 1, 0⟩), (34, ⟨[88741], 1, 0⟩), (36, ⟨[], 6324103615286161747754979450061760532143, 4098⟩), (38, ⟨[307], 1, 0⟩), (40, ⟨[], 211450005839810694313384498570810940129973166547, 4873⟩)], []⟩),
  (337, ⟨0, 10, [(4, ⟨[12936304421], 1, 0⟩)], []⟩),
  (401, ⟨0, 8, [(6, ⟨[], 426503616659, 1197⟩)], []⟩),
  (593, ⟨1, 5, [(2, ⟨[2161], 1, 0⟩), (4, ⟨[56277101], 1, 0⟩)], []⟩),
  (977, ⟨0, 3, [], []⟩),
  (1297, ⟨0, 2, [], []⟩),
  (1361, ⟨0, 2, [], []⟩),
  (1489, ⟨0, 2, [], []⟩),
  (1553, ⟨0, 2, [], []⟩),
  (1873, ⟨0, 2, [], []⟩),
  (2129, ⟨0, 2, [], []⟩),
  (628561, ⟨0, 4, [], [(93853931, 2003)]⟩),
  (13080080081, ⟨0, 3, [(2, ⟨[], 21261152595806269, 1681⟩)], [(5113, 2842)]⟩),
  (37226181521, ⟨0, 1, [], [(439, 922)]⟩),
  (64141071121, ⟨0, 1, [], [(503, 505)]⟩),
  (1855860368209, ⟨0, 2, [], [(37, 2492)]⟩),
  (8224356155341457, ⟨0, 3, [(2, ⟨[], 54122137740931733949577, 2341⟩)], [(97, 4504)]⟩),
  (52198426022458982993, ⟨0, 2, [], [(181, 3270)]⟩),
  (20390887542170848365521, ⟨0, 2, [], [(307, 4594)]⟩),
  (62065212901958868055012327674641, ⟨0, 2, [], [(97, 3660)]⟩)]

private def bucket18 : List (ℕ × Row) := []

private def bucket19 : List (ℕ × Row) := [(19, ⟨39977, 37, [(4, ⟨[911], 1, 0⟩), (6, ⟨[70841, 701], 1, 0⟩), (10, ⟨[104281], 62060021, 802⟩), (12, ⟨[133338869, 599], 29251, 459⟩), (16, ⟨[3044803], 99995282631947, 1441⟩), (18, ⟨[109912203092239643840221], 1, 0⟩), (22, ⟨[], 22032686660724825185699, 2300⟩), (24, ⟨[911], 1, 0⟩), (28, ⟨[], 49020077085866095408697255245043, 3263⟩), (30, ⟨[], 243270318891483838103593381595151809701, 3952⟩), (34, ⟨[911], 1, 0⟩), (36, ⟨[], 76811184385240272220435704046396659168661109, 4519⟩)], []⟩),
  (83, ⟨2272, 39, [(2, ⟨[367], 1, 0⟩), (4, ⟨[48037081], 1, 0⟩), (6, ⟨[11411291417], 1, 0⟩), (8, ⟨[367], 1, 0⟩), (10, ⟨[15991874273], 75527, 502⟩), (12, ⟨[1423319], 60860660781311, 1419⟩), (14, ⟨[367], 1, 0⟩), (16, ⟨[8161], 1221859590609954454331, 2171⟩), (18, ⟨[11933], 443158482123528695131558369, 2744⟩), (20, ⟨[367], 1, 0⟩), (22, ⟨[], 35717776412461579780294661897628959210459, 4176⟩), (24, ⟨[48037081], 1, 0⟩), (26, ⟨[367], 1, 0⟩), (28, ⟨[], 548846408341430561173644534233476209064433838750797161, 5534⟩), (30, ⟨[], 12157565617569502044775682303326101621366188794708172483, 5672⟩), (32, ⟨[367], 1, 0⟩), (34, ⟨[48037081], 1, 0⟩), (36, ⟨[], 1236162502144816210161001234239461249716989088080888974929169918503321, 7115⟩), (38, ⟨[367], 1, 0⟩)], []⟩),
  (211, ⟨1, 23, [(12, ⟨[], 59728461534428847978185603, 2654⟩), (16, ⟨[], 473657018821793557815477348357239, 3364⟩), (18, ⟨[], 690474041631161319343806375039280390284829, 4308⟩), (22, ⟨[], 4940801521382556687648259851642941517088906489889, 5014⟩)], [(647, 1672)]⟩),
  (467, ⟨1, 7, [(2, ⟨[11503], 1, 0⟩), (4, ⟨[3409261], 1, 0⟩), (6, ⟨[], 23151860995733, 1376⟩)], []⟩),
  (659, ⟨1, 7, [(2, ⟨[33457], 1, 0⟩), (4, ⟨[], 993821, 617⟩)], [(307, 554)]⟩),
  (787, ⟨0, 4, [], []⟩),
  (1171, ⟨0, 3, [], []⟩),
  (1427, ⟨0, 2, [], []⟩),
  (1619, ⟨0, 2, [], []⟩),
  (1747, ⟨0, 2, [], []⟩),
  (1811, ⟨1, 4, [(2, ⟨[], 3281533, 671⟩)], [(433, 905)]⟩),
  (2003, ⟨0, 2, [], []⟩),
  (2131, ⟨0, 2, [], []⟩),
  (4051, ⟨0, 2, [], [(797, 426)]⟩),
  (4691, ⟨0, 1, [], [(59, 70)]⟩),
  (6163, ⟨0, 5, [(4, ⟨[], 1847515585661, 1263⟩)], [(39449441, 1700)]⟩),
  (627091, ⟨0, 7, [(6, ⟨[], 2096940470909067558575566985954393, 3431⟩)], [(107, 4016)]⟩),
  (130298323, ⟨0, 2, [], [(277, 1325)]⟩),
  (1214826131, ⟨1, 4, [(2, ⟨[5881], 32508283, 773⟩)], [(107, 3585)]⟩),
  (2157039208787, ⟨0, 2, [], [(283, 2397)]⟩),
  (17933033601040531, ⟨0, 1, [], [(745603139, 710)]⟩),
  (9685006281551157807362016979, ⟨0, 1, [], [(197, 706)]⟩)]

private def bucket20 : List (ℕ × Row) := []

private def bucket21 : List (ℕ × Row) := [(149, ⟨0, 25, [(4, ⟨[691, 2861], 1, 0⟩), (6, ⟨[11016462577051], 1, 0⟩), (10, ⟨[81042426245204504653], 1, 0⟩), (12, ⟨[120547934639675608922684101], 1, 0⟩), (16, ⟨[59416196556663663338167408436938801], 1, 0⟩), (18, ⟨[], 642522639919381388100659831811241267, 3687⟩), (22, ⟨[], 13833261925446870758906494404386428658340416933, 4751⟩), (24, ⟨[691], 1, 0⟩)], []⟩),
  (277, ⟨0, 14, [(4, ⟨[5908670381], 1, 0⟩), (6, ⟨[130298323], 119981, 523⟩), (10, ⟨[], 39837637452925553691341, 2327⟩), (12, ⟨[], 654310030787252914425733357, 2761⟩)], [(4271, 400)]⟩),
  (661, ⟨1, 11, [(6, ⟨[], 66988434315461, 1423⟩), (10, ⟨[], 87505542458134989902803, 2362⟩)], [(197, 1964)]⟩),
  (853, ⟨0, 4, [], []⟩),
  (1109, ⟨1, 3, [(2, ⟨[967], 1, 0⟩)], []⟩),
  (1237, ⟨0, 3, [], []⟩),
  (1301, ⟨1, 11, [(2, ⟨[1699, 997], 1, 0⟩), (6, ⟨[], 3891627558182981, 1605⟩), (8, ⟨[1699], 1, 0⟩)], [(163, 2953)]⟩),
  (1429, ⟨0, 2, [], []⟩),
  (1493, ⟨0, 2, [], []⟩),
  (1621, ⟨0, 3, [], [(307, 465)]⟩),
  (1877, ⟨0, 2, [], []⟩),
  (2069, ⟨0, 2, [], []⟩),
  (3541, ⟨0, 5, [], [(59, 1443)]⟩),
  (6037, ⟨0, 3, [], [(509, 1059)]⟩),
  (51157, ⟨0, 2, [], [(37140797, 777)]⟩),
  (128341, ⟨0, 3, [], [(70841, 1182)]⟩),
  (211093, ⟨0, 8, [(4, ⟨[], 180511427344192836391, 2086⟩)], [(131, 4346)]⟩),
  (684757, ⟨0, 1, [], [(827, 385)]⟩),
  (1768661, ⟨0, 1, [], [(433, 351)]⟩),
  (9170197, ⟨0, 1, [], [(271, 734)]⟩),
  (11552213, ⟨0, 2, [], [(199, 1303)]⟩),
  (28792661, ⟨0, 5, [], [(73, 3888)]⟩),
  (604842197, ⟨1, 4, [(2, ⟨[], 365834083876629007, 1808⟩)], [(331, 3676)]⟩),
  (2229158741, ⟨0, 1, [], [(607, 187)]⟩),
  (43713558101, ⟨0, 1, [], [(457, 689)]⟩),
  (145159381141, ⟨0, 1, [], [(617, 161)]⟩),
  (1208179545301, ⟨0, 3, [], [(193, 2859)]⟩),
  (3124914562747294549, ⟨0, 1, [], [(263, 593)]⟩),
  (63371133947133537493, ⟨0, 2, [], [(7960598843, 3681)]⟩)]

private def bucket22 : List (ℕ × Row) := []

private def bucket23 : List (ℕ × Row) := [(151, ⟨1, 32, [(6, ⟨[7960598843, 1499], 1, 0⟩), (12, ⟨[141451988078598368963321713], 1, 0⟩), (16, ⟨[], 73538851834886948286116255722820417, 3590⟩), (18, ⟨[], 551384202790942883219906855223948809, 3680⟩), (22, ⟨[], 159764764739136995908858213297392839887603, 4243⟩), (28, ⟨[], 10333327940128053377465393536117755205850522803739374960650929, 6283⟩), (30, ⟨[], 235610210362859745059588438017020936448597770448061488477801832281, 6732⟩)], [(269, 1775)]⟩),
  (599, ⟨1, 7, [(4, ⟨[], 5278271, 692⟩), (6, ⟨[], 46268622795238201, 1716⟩)], [(19, 485)]⟩),
  (727, ⟨2, 14, [(4, ⟨[14281], 19587401, 750⟩), (6, ⟨[19481464031], 1, 0⟩), (10, ⟨[], 3754474972017656226859415227, 2839⟩), (12, ⟨[], 37383924394683041135267816627, 2942⟩)], [(281, 2964)]⟩),
  (919, ⟨0, 4, [], [(971, 221)]⟩),
  (983, ⟨0, 3, [(2, ⟨[9391], 1, 0⟩)], []⟩),
  (1303, ⟨0, 5, [(4, ⟨[], 15326501, 739⟩)], [(359, 688)]⟩),
  (1367, ⟨0, 2, [], []⟩),
  (1559, ⟨0, 2, [], []⟩),
  (1879, ⟨0, 2, [], []⟩),
  (30103, ⟨1, 10, [(4, ⟨[5695679040941], 1, 0⟩), (6, ⟨[], 242624280173460781009, 2099⟩)], [(173, 4342)]⟩),
  (1423319, ⟨0, 7, [(4, ⟨[], 802532160486361, 1534⟩), (6, ⟨[], 42203411643724008576561879479607653, 3565⟩)], [(83, 3934)]⟩),
  (25646167, ⟨0, 6, [(4, ⟨[], 432603352447066404368458165841, 3051⟩)], [(17, 4532)]⟩),
  (208097431, ⟨0, 1, [], [(547, 53)]⟩),
  (3664405207, ⟨0, 5, [(4, ⟨[], 180307572501648190201522541825134219601, 3939⟩)], [(43, 4858)]⟩),
  (6114099671, ⟨0, 1, [], [(509, 483)]⟩),
  (1274564409623, ⟨1, 5, [(2, ⟨[1220002291], 332144352187, 1186⟩), (4, ⟨[], 369045888292326602028059961517376213869538111, 4589⟩)], [(307, 5626)]⟩),
  (398341412240537151131351, ⟨0, 1, [], [(229, 1643)]⟩),
  (8859813646194068340402291825431, ⟨0, 1, [], [(137, 1732)]⟩)]

private def bucket24 : List (ℕ × Row) := []

private def bucket25 : List (ℕ × Row) := [(89, ⟨4752, 23, [(2, ⟨[8011], 1, 0⟩), (4, ⟨[701, 691], 1, 0⟩), (6, ⟨[502628805631], 1, 0⟩), (8, ⟨[8011], 1, 0⟩), (10, ⟨[16912503169], 2530067, 659⟩), (12, ⟨[29785404613009501], 1, 0⟩), (14, ⟨[8011], 1, 0⟩), (16, ⟨[], 38319879329876787695150038009, 2943⟩), (18, ⟨[], 124144491546329200451312931487339291, 3613⟩), (20, ⟨[8011], 1, 0⟩), (22, ⟨[], 6671454799265669539165762088410058393, 3792⟩)], []⟩),
  (281, ⟨0, 14, [(2, ⟨[727], 1, 0⟩), (8, ⟨[727], 1, 0⟩), (10, ⟨[], 3080431016586387089431411, 2521⟩), (12, ⟨[], 4589319122654296433369691401, 2848⟩)], [(367, 522)]⟩),
  (409, ⟨0, 8, [(4, ⟨[44041], 1, 0⟩), (6, ⟨[], 48063373, 791⟩)], []⟩),
  (601, ⟨0, 5, [], []⟩),
  (857, ⟨0, 4, [(2, ⟨[735307], 1, 0⟩)], []⟩),
  (1049, ⟨1, 3, [(2, ⟨[439], 1, 0⟩)], []⟩),
  (1433, ⟨0, 2, [], []⟩),
  (1753, ⟨0, 2, [], []⟩),
  (2137, ⟨0, 2, [], []⟩),
  (2393, ⟨0, 4, [(2, ⟨[571], 1, 0⟩)], [(48037081, 1055)]⟩),
  (3673, ⟨0, 1, [], [(1151, 71)]⟩),
  (28057, ⟨0, 10, [(4, ⟨[26383494491], 1, 0⟩)], [(167, 4518)]⟩),
  (104281, ⟨0, 6, [], [(19, 2792)]⟩),
  (175897, ⟨0, 2, [], [(67, 710)]⟩),
  (552793, ⟨0, 1, [], [(743, 509)]⟩),
  (6718489, ⟨0, 1, [], [(293, 615)]⟩),
  (48037081, ⟨0, 9, [(1, ⟨[2393], 1, 0⟩)], [(83, 6986)]⟩),
  (232096537, ⟨0, 2, [], [(311, 1086)]⟩),
  (1706822489, ⟨0, 1, [], [(433, 696)]⟩),
  (11411291417, ⟨0, 7, [(2, ⟨[86123299], 156841, 535⟩), (4, ⟨[], 37597818199417207659191916514063308391, 3869⟩)], [(83, 6578)]⟩),
  (100648118041, ⟨0, 1, [], [(563, 308)]⟩),
  (32147832919817717593, ⟨0, 2, [], [(1783, 3021)]⟩),
  (62779574892815645663533519513, ⟨0, 1, [], [(251, 1162)]⟩)]

private def bucket26 : List (ℕ × Row) := []

private def bucket27 : List (ℕ × Row) := [(283, ⟨1, 16, [(4, ⟨[5064511], 1, 0⟩), (6, ⟨[2157039208787], 1, 0⟩), (10, ⟨[], 554545101166212048751, 2136⟩), (12, ⟨[], 128034808568577646348913, 2379⟩)], [(521, 1019)]⟩),
  (347, ⟨1, 9, [(4, ⟨[46753151], 1, 0⟩), (6, ⟨[], 1750774549374397, 1569⟩)], []⟩),
  (859, ⟨1, 7, [(4, ⟨[], 4772771, 687⟩), (6, ⟨[], 398633408201869, 1503⟩)], [(61, 967)]⟩),
  (1051, ⟨1, 22, [(12, ⟨[], 7714415213973352899431949839243, 3180⟩), (16, ⟨[], 825637113753483895467081549630095482550640991, 4625⟩), (18, ⟨[], 180625258012936744828483251836038547949061223811307, 5175⟩)], [(307, 6244)]⟩),
  (1307, ⟨0, 2, [], []⟩),
  (1499, ⟨1, 2, [], [(151, 121)]⟩),
  (1627, ⟨0, 2, [], []⟩),
  (2011, ⟨0, 2, [], []⟩),
  (2203, ⟨0, 2, [], []⟩),
  (2267, ⟨0, 2, [], []⟩),
  (3931, ⟨0, 3, [], [(617, 755)]⟩),
  (1204507, ⟨0, 1, [], [(1097, 112)]⟩),
  (5076443, ⟨0, 4, [(2, ⟨[], 25770278608693, 1381⟩)], [(223, 2237)]⟩),
  (26383494491, ⟨0, 3, [], [(28057, 2657)]⟩),
  (11016462577051, ⟨0, 4, [], [(149, 4210)]⟩)]

private def bucket28 : List (ℕ × Row) := []

private def bucket29 : List (ℕ × Row) := [(29, ⟨28850, 2, [], []⟩),
  (157, ⟨715, 20, [(4, ⟨[1793161], 1, 0⟩), (6, ⟨[1205476469], 1, 0⟩), (10, ⟨[], 9157387208097346279007, 2261⟩), (12, ⟨[], 17363110560953191417787977, 2599⟩), (16, ⟨[], 137141688616858069571325203831551601, 3618⟩), (18, ⟨[], 3380405482716934556863594949243915413207, 4070⟩)], []⟩),
  (349, ⟨1, 9, [(4, ⟨[510031], 1, 0⟩), (6, ⟨[1812169199976451], 1, 0⟩)], []⟩),
  (541, ⟨0, 6, [], []⟩),
  (733, ⟨0, 4, [], []⟩),
  (797, ⟨1, 4, [(2, ⟨[4051], 1, 0⟩)], []⟩),
  (1117, ⟨0, 3, [], []⟩),
  (1181, ⟨0, 3, [(2, ⟨[1395943], 1, 0⟩)], []⟩),
  (1373, ⟨0, 2, [], []⟩),
  (1693, ⟨0, 4, [], [(1259, 832)]⟩),
  (1949, ⟨0, 2, [], []⟩),
  (2141, ⟨0, 2, [], []⟩),
  (2269, ⟨0, 2, [], []⟩),
  (11933, ⟨0, 4, [(2, ⟨[], 142408423, 839⟩)], [(83, 1386)]⟩),
  (30941, ⟨1, 10, [(2, ⟨[14083, 433], 1, 0⟩), (8, ⟨[14083], 1, 0⟩)], [(13, 4500)]⟩),
  (233437, ⟨1, 9, [(4, ⟨[4113721], 3421080901991, 1290⟩)], [(367, 4805)]⟩),
  (11078936989, ⟨0, 5, [(4, ⟨[], 1840702974385933760521482297331511, 3425⟩)], [(991, 5061)]⟩),
  (24903325661, ⟨0, 1, [], [(397, 991)]⟩),
  (96427561501, ⟨0, 1, [], [(557, 326)]⟩),
  (251059142817757, ⟨0, 2, [], [(251, 2693)]⟩),
  (29785404613009501, ⟨0, 2, [], [(89, 2152)]⟩),
  (109912203092239643840221, ⟨0, 2, [], [(19, 2507)]⟩)]

private def bucket30 : List (ℕ × Row) := []

private def bucket31 : List (ℕ × Row) := [(31, ⟨20590, 42, [(6, ⟨[917087137], 1, 0⟩), (12, ⟨[7908811], 102912841123, 1134⟩), (16, ⟨[751670559138758105956097], 1, 0⟩), (18, ⟨[571], 88770666332610762169, 2054⟩), (22, ⟨[], 667110388134976008804624141476513, 3380⟩), (28, ⟨[], 157239352376340524231485994405813969, 3624⟩), (30, ⟨[], 568972471024107865287021434301977158534824481, 4608⟩), (36, ⟨[], 803277538685749780369220805955965254302726549607, 4933⟩), (40, ⟨[], 5618625683912324853701642103898398248745324816485601140827, 5947⟩)], []⟩),
  (223, ⟨1, 15, [(4, ⟨[30431], 1, 0⟩), (6, ⟨[5076443], 1, 0⟩), (12, ⟨[], 192301713437249830660141039, 2706⟩)], []⟩),
  (479, ⟨0, 7, [(2, ⟨[5347], 1, 0⟩), (4, ⟨[52753304641], 1, 0⟩), (6, ⟨[], 814027235869, 1226⟩)], []⟩),
  (607, ⟨0, 5, [(4, ⟨[2229158741], 1, 0⟩)], []⟩),
  (863, ⟨0, 4, [], []⟩),
  (991, ⟨2, 25, [(6, ⟨[11078936989], 85581973, 816⟩), (12, ⟨[76245442970561142995885817173227], 1, 0⟩), (16, ⟨[], 447252277644063885250270822477529928428173, 4289⟩), (18, ⟨[], 4453801665849590448512230498737182143291673202554399, 5318⟩), (22, ⟨[], 4463475802162202365730165345008683689093228430965524623320729, 6245⟩)], [(113, 6950)]⟩),
  (1439, ⟨0, 2, [], []⟩),
  (1567, ⟨0, 2, [], []⟩),
  (1759, ⟨0, 2, [], []⟩),
  (1823, ⟨0, 2, [], []⟩),
  (1951, ⟨0, 2, [], []⟩),
  (2143, ⟨0, 2, [], []⟩),
  (2207, ⟨0, 2, [], []⟩),
  (5023, ⟨0, 2, [], [(953, 239)]⟩),
  (5279, ⟨1, 2, [], [(67, 634)]⟩),
  (30431, ⟨0, 6, [], [(223, 2736)]⟩),
  (264031, ⟨0, 6, [], [(13, 2908)]⟩),
  (598303, ⟨0, 1, [], [(773, 462)]⟩),
  (19481464031, ⟨0, 3, [(2, ⟨[], 29194418523894479461, 2004⟩)], [(727, 2283)]⟩),
  (21570026591, ⟨0, 2, [], [(3019, 1875)]⟩),
  (13625956967612438879, ⟨0, 1, [], [(241, 923)]⟩),
  (434995922491317607327, ⟨0, 1, [], [(465900166691, 738)]⟩)]

private def bucket32 : List (ℕ × Row) := []

private def bucket33 : List (ℕ × Row) := [(97, ⟨1574, 34, [(4, ⟨[262321], 1, 0⟩), (6, ⟨[20241187, 967], 1, 0⟩), (10, ⟨[837197335075000483], 1, 0⟩), (12, ⟨[8224356155341457], 1, 0⟩), (16, ⟨[62065212901958868055012327674641], 1, 0⟩), (18, ⟨[], 27246376531261652103280501613899, 3237⟩), (22, ⟨[], 1099969889942338651814361473424613507172281, 4329⟩), (24, ⟨[262321], 1, 0⟩), (28, ⟨[], 43063473855579661053230277441618438645892773629932925021, 5729⟩), (30, ⟨[], 405184225507149030849843680448187889219205107084038891522687, 6138⟩)], []⟩),
  (353, ⟨1, 9, [(2, ⟨[6577], 1, 0⟩), (4, ⟨[4201], 3706621, 676⟩), (6, ⟨[1940350890330343], 1, 0⟩), (8, ⟨[6577], 1, 0⟩)], []⟩),
  (673, ⟨1, 8, [(4, ⟨[421], 192811, 544⟩)], [(1601, 1058)]⟩),
  (929, ⟨0, 3, [(2, ⟨[5503], 1, 0⟩)], []⟩),
  (1249, ⟨0, 3, [], []⟩),
  (1697, ⟨0, 2, [], []⟩),
  (1889, ⟨0, 2, [], []⟩),
  (2017, ⟨0, 11, [(4, ⟨[617341], 1, 0⟩)], [(79, 3425)]⟩),
  (2081, ⟨0, 2, [], []⟩),
  (2273, ⟨0, 2, [], []⟩),
  (8161, ⟨0, 6, [], [(83, 2366)]⟩),
  (13537, ⟨0, 4, [], [(419, 1428)]⟩),
  (30241, ⟨0, 5, [], [(10303, 1924)]⟩),
  (384481, ⟨0, 4, [], [(17293, 2349)]⟩),
  (1806113, ⟨1, 3, [(2, ⟨[171686630257], 1, 0⟩)], [(11, 1838)]⟩),
  (2961121, ⟨0, 3, [], [(317, 1562)]⟩),
  (39449441, ⟨1, 5, [(2, ⟨[6163], 140521, 530⟩)], [(79, 3845)]⟩),
  (917087137, ⟨0, 6, [(4, ⟨[], 707363113097541065394066657400343621, 3691⟩)], [(31, 5707)]⟩),
  (3276517921, ⟨0, 4, [], [(239, 3791)]⟩),
  (15991874273, ⟨0, 5, [(4, ⟨[], 1072179827487467434499215621360083081001, 4019⟩)], [(83, 5260)]⟩),
  (9468940004449, ⟨0, 2, [], [(13, 2110)]⟩),
  (23971944503021153, ⟨0, 2, [], [(109, 2951)]⟩),
  (50544702849929377, ⟨0, 2, [], [(11, 2878)]⟩),
  (298001434996696772340986314384801, ⟨0, 1, [], [(107, 1427)]⟩)]

private def bucket34 : List (ℕ × Row) := []

private def bucket35 : List (ℕ × Row) := [(163, ⟨1, 22, [(4, ⟨[1301, 1601], 1, 0⟩), (6, ⟨[18871143464293], 1, 0⟩), (12, ⟨[], 353935270032444417543418921, 2734⟩), (16, ⟨[], 1045385229073696091726753742628399, 3400⟩), (18, ⟨[], 6638186796150908519200060724906649994573, 4100⟩)], []⟩),
  (227, ⟨1, 15, [(2, ⟨[709], 1, 0⟩), (4, ⟨[2666986681], 1, 0⟩), (6, ⟨[947963087], 1, 0⟩), (8, ⟨[709], 1, 0⟩), (10, ⟨[], 61879224489115597301, 2038⟩), (12, ⟨[], 63305062436853931201, 2039⟩), (14, ⟨[709], 1, 0⟩)], []⟩),
  (419, ⟨1, 8, [(2, ⟨[13537], 1, 0⟩), (4, ⟨[996625831], 1, 0⟩), (6, ⟨[], 713406215047, 1220⟩)], []⟩),
  (547, ⟨0, 6, [(4, ⟨[431, 208097431], 1, 0⟩)], []⟩),
  (739, ⟨0, 4, [], []⟩),
  (1123, ⟨0, 3, [], []⟩),
  (1187, ⟨0, 3, [], []⟩),
  (1571, ⟨0, 2, [], []⟩),
  (1699, ⟨0, 7, [(4, ⟨[], 18486413651, 1057⟩), (6, ⟨[], 1624699112891177, 1566⟩)], [(1301, 1596)]⟩),
  (2083, ⟨0, 5, [(4, ⟨[28070044711], 1, 0⟩)], [(449, 1289)]⟩),
  (2531, ⟨0, 5, [], [(107, 1170)]⟩),
  (5347, ⟨0, 4, [], [(479, 1167)]⟩),
  (15971, ⟨0, 7, [(6, ⟨[], 16596627690138319525731877, 2597⟩)], [(443, 3047)]⟩),
  (20241187, ⟨0, 6, [(4, ⟨[], 1120844070837654791899961, 2476⟩)], [(97, 4234)]⟩),
  (86123299, ⟨0, 5, [(4, ⟨[], 6572117093695413164596120931, 2864⟩)], [(11411291417, 3905)]⟩),
  (52379047267, ⟨0, 3, [], [(61, 3346)]⟩),
  (465900166691, ⟨1, 3, [(2, ⟨[434995922491317607327], 1, 0⟩)], [(179, 3219)]⟩),
  (555085255645420259, ⟨0, 3, [], [(113, 5204)]⟩),
  (837197335075000483, ⟨0, 3, [], [(97, 4927)]⟩),
  (25061845458479893445539, ⟨0, 2, [], [(131, 3023)]⟩)]

private def bucket36 : List (ℕ × Row) := []

private def bucket37 : List (ℕ × Row) := [(37, ⟨17489, 32, [(4, ⟨[4271], 1, 0⟩), (6, ⟨[37140797], 1, 0⟩), (10, ⟨[1855860368209, 2663], 1, 0⟩), (12, ⟨[6765811783780036261], 1, 0⟩), (16, ⟨[613], 20685514809952653407837, 2298⟩), (18, ⟨[], 17359221971967836881896586927, 2908⟩), (22, ⟨[], 692212272557557726349195515994581, 3381⟩), (24, ⟨[4271], 1, 0⟩), (28, ⟨[], 358254435586854489522308696526647569025677, 4279⟩), (30, ⟨[], 114274925100188084504357461091980461625103372467, 4846⟩)], []⟩),
  (101, ⟨3102, 25, [(2, ⟨[10303], 1, 0⟩), (6, ⟨[15100497917], 1, 0⟩), (8, ⟨[10303], 1, 0⟩), (12, ⟨[2891083442729], 60919, 492⟩), (16, ⟨[], 495524866683236613273561451103, 3057⟩), (18, ⟨[], 170902383709652215219813338051451, 3319⟩), (20, ⟨[10303], 1, 0⟩), (22, ⟨[], 2674814932656234398364682705905741356866709, 4369⟩)], []⟩),
  (229, ⟨1, 17, [(4, ⟨[251101831], 1, 0⟩), (6, ⟨[215227848907], 1, 0⟩), (10, ⟨[398341412240537151131351], 1, 0⟩), (12, ⟨[], 20889421999306008742479178021, 2916⟩), (16, ⟨[], 606897874772911305624676553055473, 3375⟩)], [(53, 515)]⟩),
  (293, ⟨1, 11, [(2, ⟨[86143], 1, 0⟩), (4, ⟨[17911], 412891, 578⟩), (6, ⟨[6718489], 2197609, 653⟩), (8, ⟨[86143], 1, 0⟩), (10, ⟨[210988204328838971959], 1, 0⟩)], []⟩),
  (421, ⟨0, 10, [], [(673, 547)]⟩),
  (613, ⟨1, 6, [(4, ⟨[], 53551, 486⟩)], [(37, 315)]⟩),
  (677, ⟨0, 5, [(2, ⟨[459007], 1, 0⟩), (4, ⟨[], 193811, 544⟩)], []⟩),
  (997, ⟨0, 7, [(4, ⟨[], 461955121, 892⟩), (6, ⟨[], 983120539989861547, 1852⟩)], [(1301, 1333)]⟩),
  (1061, ⟨0, 3, [], []⟩),
  (1381, ⟨0, 3, [], [(13, 164)]⟩),
  (1637, ⟨0, 2, [], []⟩),
  (2213, ⟨0, 2, [], []⟩),
  (8933, ⟨1, 4, [(2, ⟨[], 2574433, 660⟩)], [(137, 1407)]⟩),
  (19301, ⟨0, 9, [(6, ⟨[1782803049176515245950183], 1, 0⟩)], [(167, 3676)]⟩),
  (88741, ⟨0, 10, [(6, ⟨[], 1054799251997337798765935269, 2782⟩)], [(17, 4794)]⟩),
  (77053541, ⟨0, 1, [], [(577, 267)]⟩),
  (351837221, ⟨0, 2, [], [(709, 1810)]⟩),
  (1445413861, ⟨0, 5, [], [(1723, 4128)]⟩),
  (3158528101, ⟨0, 4, [], [(11, 3321)]⟩),
  (11488911589, ⟨0, 2, [], [(233, 2064)]⟩),
  (12936304421, ⟨0, 2, [], [(337, 1395)]⟩),
  (18871143464293, ⟨0, 3, [], [(163, 3703)]⟩),
  (6115909044841454629, ⟨0, 2, [], [(11, 2657)]⟩),
  (6765811783780036261, ⟨0, 2, [], [(37, 3280)]⟩)]

private def bucket38 : List (ℕ × Row) := []

private def bucket39 : List (ℕ × Row) := [(103, ⟨1495, 31, [(4, ⟨[10332211], 1, 0⟩), (6, ⟨[585604027], 1, 0⟩), (10, ⟨[24837228904511], 1, 0⟩), (12, ⟨[313], 4599804903375193615897, 2230⟩), (16, ⟨[], 9531993265696373376448650946993, 3190⟩), (18, ⟨[], 1719123581448138027562643544243028633, 3731⟩), (22, ⟨[], 382096079363662483730835826588152283, 3664⟩), (24, ⟨[10332211], 1, 0⟩), (28, ⟨[], 1493658648664006489393998788649990081056477, 4343⟩), (30, ⟨[], 2451059162083676616472308112358774921203735525684331027359273, 6218⟩)], []⟩),
  (167, ⟨1, 22, [(2, ⟨[28057], 1, 0⟩), (4, ⟨[19301, 571], 1, 0⟩), (6, ⟨[31130721917], 1, 0⟩), (8, ⟨[28057], 1, 0⟩), (12, ⟨[], 473375783427855652553947921, 2747⟩), (14, ⟨[28057], 1, 0⟩), (16, ⟨[], 67575223230561311592283823, 2659⟩), (18, ⟨[], 10268449314768133715916636356439123166297, 4120⟩), (20, ⟨[28057], 1, 0⟩)], []⟩),
  (359, ⟨1, 9, [(4, ⟨[16656709681], 1, 0⟩), (6, ⟨[1303], 1, 0⟩)], []⟩),
  (487, ⟨1, 6, [(4, ⟨[2573621], 1, 0⟩)], []⟩),
  (743, ⟨0, 4, [(2, ⟨[552793], 1, 0⟩)], []⟩),
  (1063, ⟨0, 5, [(4, ⟨[], 989955251, 926⟩)], [(719, 549)]⟩),
  (1319, ⟨0, 2, [], []⟩),
  (1447, ⟨0, 2, [], []⟩),
  (1511, ⟨0, 2, [], []⟩),
  (1831, ⟨0, 2, [], []⟩),
  (2087, ⟨0, 2, [], []⟩),
  (2663, ⟨1, 4, [(2, ⟨[], 7094233, 705⟩)], [(37, 1122)]⟩),
  (2791, ⟨0, 3, [], [(5581, 672)]⟩),
  (5479, ⟨0, 4, [], [(79, 1065)]⟩),
  (126631, ⟨0, 2, [], [(389, 1038)]⟩),
  (1395943, ⟨0, 1, [], [(1181, 51)]⟩),
  (996625831, ⟨0, 1, [], [(419, 871)]⟩),
  (28070044711, ⟨0, 1, [], [(2083, 277)]⟩),
  (1940350890330343, ⟨0, 1, [], [(353, 732)]⟩),
  (1782803049176515245950183, ⟨0, 1, [], [(19301, 986)]⟩),
  (362759437743508955104646759, ⟨0, 1, [], [(61, 1448)]⟩)]

private def bucket40 : List (ℕ × Row) := []

private def bucket41 : List (ℕ × Row) := [(41, ⟨15156, 32, [(2, ⟨[1723], 1, 0⟩), (6, ⟨[113229229], 1, 0⟩), (8, ⟨[1723], 1, 0⟩), (12, ⟨[17615988547], 110969, 519⟩), (16, ⟨[], 65353006687519380705093457, 2658⟩), (18, ⟨[], 8759939737000245511941799, 2568⟩), (20, ⟨[1723], 1, 0⟩), (22, ⟨[], 310433594228487172056958000515803743, 3654⟩), (26, ⟨[1723], 1, 0⟩), (28, ⟨[], 71613420061852753096102806653829320929859, 4207⟩), (30, ⟨[], 6645547020165572320541862496329566324277124747, 4718⟩)], []⟩),
  (233, ⟨1, 15, [(4, ⟨[95483851], 1, 0⟩), (6, ⟨[11488911589], 1, 0⟩), (12, ⟨[], 8906195099362022915492443, 2569⟩)], []⟩),
  (617, ⟨1, 5, [(2, ⟨[3931], 1, 0⟩), (4, ⟨[145159381141], 1, 0⟩)], []⟩),
  (809, ⟨0, 4, [], []⟩),
  (937, ⟨0, 3, [], []⟩),
  (1129, ⟨0, 3, [], []⟩),
  (1193, ⟨0, 3, [(2, ⟨[1424443], 1, 0⟩)], []⟩),
  (1321, ⟨0, 2, [], []⟩),
  (2089, ⟨0, 2, [], []⟩),
  (2153, ⟨0, 2, [], []⟩),
  (2281, ⟨0, 2, [], []⟩),
  (2857, ⟨1, 8, [(4, ⟨[], 66648901959701, 1423⟩)], [(139, 2602)]⟩),
  (4201, ⟨0, 3, [], [(353, 598)]⟩),
  (3500201, ⟨1, 10, [(2, ⟨[28411], 238639, 553⟩), (6, ⟨[], 1838899655129319885229541111772954904207, 4043⟩), (8, ⟨[28411], 1, 0⟩)], [(43, 6598)]⟩),
  (87683177, ⟨0, 3, [(2, ⟨[], 309804289, 874⟩)], [(139, 2031)]⟩),
  (201261481, ⟨0, 5, [], [(691, 3622)]⟩),
  (534027881, ⟨0, 1, [], [(653, 77)]⟩),
  (2891083442729, ⟨0, 2, [], [(101, 2118)]⟩),
  (73467869634582697, ⟨0, 1, [], [(647, 1604)]⟩)]

private def bucket42 : List (ℕ × Row) := []

private def bucket43 : List (ℕ × Row) := [(43, ⟨12262, 42, [(4, ⟨[3500201], 1, 0⟩), (10, ⟨[3664405207], 6038099, 698⟩), (12, ⟨[40911050578149780601], 1, 0⟩), (16, ⟨[647], 216177342546567307679383, 2403⟩), (18, ⟨[46399], 2137444528747943, 1578⟩), (22, ⟨[], 884148445987561332939645066201750893, 3701⟩), (24, ⟨[3500201], 1, 0⟩), (28, ⟨[], 1017855896372638698662525606765955653113, 4017⟩), (30, ⟨[], 1461890523671284075011765886003354761707899297, 4651⟩), (36, ⟨[], 65325623877055709952347792740871875927457800749857638861801, 6056⟩), (40, ⟨[], 17799897046027093188873562299377182616774420711039614696609883, 6307⟩)], []⟩),
  (107, ⟨2925, 23, [(4, ⟨[627091], 1, 0⟩), (6, ⟨[1214826131], 1, 0⟩), (10, ⟨[2531], 1170978015274541, 1551⟩), (12, ⟨[], 17354493736051281660371, 2290⟩), (16, ⟨[298001434996696772340986314384801], 1, 0⟩), (18, ⟨[], 1458367844971174212254357, 2488⟩), (22, ⟨[], 447219798394099649308051042990396148865680557, 4598⟩)], []⟩),
  (491, ⟨1, 6, [(2, ⟨[6529], 1, 0⟩)], []⟩),
  (619, ⟨0, 5, [(4, ⟨[], 212561, 548⟩)], []⟩),
  (683, ⟨0, 5, [(4, ⟨[], 189340631, 852⟩)], []⟩),
  (811, ⟨0, 4, [], []⟩),
  (1259, ⟨1, 5, [(2, ⟨[1693], 1, 0⟩), (4, ⟨[], 64012601, 803⟩)], [(113, 831)]⟩),
  (1451, ⟨0, 2, [], []⟩),
  (1579, ⟨0, 2, [], []⟩),
  (2027, ⟨0, 2, [], []⟩),
  (95531, ⟨0, 8, [(6, ⟨[], 1805462172200657056568965897, 2806⟩)], [(173, 3866)]⟩),
  (579883, ⟨0, 4, [], [(761, 2302)]⟩),
  (93853931, ⟨1, 5, [(2, ⟨[628561], 1, 0⟩)], [(179, 3698)]⟩),
  (202607147, ⟨0, 3, [(2, ⟨[], 41049656218086757, 1710⟩)], [(17, 2091)]⟩),
  (13739597803, ⟨0, 1, [], [(317, 1030)]⟩),
  (4242586390571, ⟨0, 2, [], [(61, 1619)]⟩),
  (32528030679467, ⟨0, 3, [(2, ⟨[], 1058072779884378909726083557, 2782⟩)], [(313, 2883)]⟩),
  (61852291453291, ⟨0, 1, [], [(5107, 732)]⟩),
  (607127818287731321660577427051, ⟨0, 1, [], [(61, 1068)]⟩),
  (76245442970561142995885817173227, ⟨0, 2, [], [(991, 3967)]⟩)]

private def bucket44 : List (ℕ × Row) := []

private def bucket45 : List (ℕ × Row) := [(109, ⟨2543, 24, [(4, ⟨[24061], 1, 0⟩), (6, ⟨[53306107], 1, 0⟩), (10, ⟨[23971944503021153], 1, 0⟩), (12, ⟨[], 2838707974206810175409941, 2518⟩), (16, ⟨[400706797255068758036954693985521], 1, 0⟩), (18, ⟨[], 2664128404134007786366568953129253, 3442⟩), (22, ⟨[], 17292468164115937822775139251397028589, 3834⟩)], []⟩),
  (173, ⟨0, 21, [(2, ⟨[30103], 1, 0⟩), (4, ⟨[95531], 1, 0⟩), (6, ⟨[8576317], 3144079, 669⟩), (8, ⟨[30103], 1, 0⟩), (12, ⟨[], 4604380875173944579871833, 2539⟩), (14, ⟨[30103], 1, 0⟩), (16, ⟨[], 576601210794774030777521445754267, 3373⟩), (18, ⟨[], 12135078677104344006949726606153368979, 3818⟩), (20, ⟨[30103], 1, 0⟩)], []⟩),
  (557, ⟨0, 6, [(4, ⟨[96427561501], 1, 0⟩)], []⟩),
  (877, ⟨0, 4, [], []⟩),
  (941, ⟨1, 3, [(2, ⟨[1093], 1, 0⟩)], []⟩),
  (1069, ⟨0, 3, [], []⟩),
  (1453, ⟨0, 2, [], []⟩),
  (1709, ⟨0, 2, [], []⟩),
  (1901, ⟨0, 2, [], []⟩),
  (2029, ⟨0, 2, [], []⟩),
  (2221, ⟨0, 2, [], []⟩),
  (2861, ⟨1, 4, [(2, ⟨[], 430957, 580⟩)], [(149, 1025)]⟩),
  (4013, ⟨0, 6, [(4, ⟨[23582627392631], 1, 0⟩)], [(53, 2076)]⟩),
  (19501, ⟨0, 3, [], [(503, 1079)]⟩),
  (60589, ⟨0, 1, [], [(887, 311)]⟩),
  (3409261, ⟨0, 1, [], [(467, 646)]⟩),
  (56277101, ⟨0, 1, [], [(593, 223)]⟩),
  (113229229, ⟨0, 6, [(4, ⟨[], 14943128090790341631100983283831, 3210⟩)], [(41, 4336)]⟩),
  (217869037, ⟨0, 3, [], [(443, 2258)]⟩),
  (5908670381, ⟨0, 3, [(2, ⟨[], 456651611803531, 1509⟩)], [(277, 2367)]⟩),
  (19408913261, ⟨0, 2, [], [(373, 1137)]⟩),
  (5695679040941, ⟨0, 2, [], [(30103, 2465)]⟩),
  (126867415853933, ⟨0, 4, [(2, ⟨[], 98744424573342927503113021, 2676⟩)], [(67, 5189)]⟩),
  (751410597400064602523400427092397, ⟨0, 2, [], [(67, 4659)]⟩)]

private def bucket46 : List (ℕ × Row) := []

private def bucket47 : List (ℕ × Row) := [(47, ⟨17516, 2, [], []⟩),
  (239, ⟨0, 19, [(2, ⟨[3019], 1, 0⟩), (4, ⟨[3276517921], 1, 0⟩), (8, ⟨[3019], 1, 0⟩), (12, ⟨[], 1505656684590852648797983, 2489⟩), (14, ⟨[3019], 1, 0⟩), (16, ⟨[], 6694812798227075092224509037320167793, 3792⟩), (18, ⟨[], 6501044831407988857830255072253010176567441, 4408⟩)], [(367, 1318)]⟩),
  (367, ⟨2, 36, [(4, ⟨[5885051, 281], 1, 0⟩), (6, ⟨[233437, 92882357], 1, 0⟩), (10, ⟨[1783], 24928392738061853664119, 2306⟩), (12, ⟨[112954068984392784784168156157], 1, 0⟩), (16, ⟨[239], 454406051013462760838522105594576896399, 3980⟩), (18, ⟨[], 14627635688583596304904549227422284256181294097, 4754⟩), (22, ⟨[], 265361792655217113569180781344050306870668083763495831857, 5810⟩), (24, ⟨[5885051], 1, 0⟩), (28, ⟨[], 131492134527525779887434804052965417280162531909825653333340702499851, 7014⟩), (30, ⟨[], 127863386520469286050296750921165585890430098572539918150756136031275240019, 7631⟩), (34, ⟨[5885051], 1, 0⟩)], [(83, 7394)]⟩),
  (431, ⟨2, 8, [(6, ⟨[], 238267, 553⟩)], [(547, 304)]⟩),
  (751, ⟨0, 5, [], [(569, 290)]⟩),
  (1327, ⟨0, 2, [], []⟩),
  (1583, ⟨0, 2, [], []⟩),
  (2287, ⟨0, 2, [], []⟩),
  (4271, ⟨1, 13, [(2, ⟨[331, 277], 1, 0⟩), (8, ⟨[331], 1, 0⟩), (12, ⟨[], 36851617394195859751942847381549575627157473, 4486⟩)], [(37, 4614)]⟩),
  (9391, ⟨0, 1, [], [(983, 210)]⟩),
  (11503, ⟨0, 3, [], [(467, 1214)]⟩),
  (398137391, ⟨0, 3, [(2, ⟨[], 601479790507, 1213⟩)], [(257, 2215)]⟩),
  (3703062191, ⟨0, 1, [], [(449, 725)]⟩),
  (153436090543, ⟨0, 3, [], [(73, 3492)]⟩),
  (1890149702927663, ⟨0, 4, [], [(67, 6212)]⟩)]

private def bucket48 : List (ℕ × Row) := []

private def bucket49 : List (ℕ × Row) := [(113, ⟨1, 34, [(2, ⟨[991], 1, 0⟩), (4, ⟨[59581, 251], 1, 0⟩), (8, ⟨[991], 1, 0⟩), (10, ⟨[555085255645420259], 1, 0⟩), (12, ⟨[68147], 802198966531, 1225⟩), (14, ⟨[991], 1, 0⟩), (16, ⟨[1259], 566356365970842946503877118579, 3063⟩), (18, ⟨[], 9104841786285852222140180721263281123, 3806⟩), (22, ⟨[], 1484520425576434196455942238665054573307722183, 4651⟩), (24, ⟨[59581], 1, 0⟩), (26, ⟨[991], 1, 0⟩), (28, ⟨[], 3090699901812715724400209560241181333420642869189106280381, 5920⟩), (30, ⟨[], 126897578926837836285743652330288245808515076516642116058473, 6086⟩), (32, ⟨[991], 1, 0⟩)], []⟩),
  (241, ⟨1, 14, [(6, ⟨[3117376319], 63113, 494⟩), (10, ⟨[13625956967612438879], 1, 0⟩), (12, ⟨[], 1698257678577380445298567, 2495⟩)], []⟩),
  (433, ⟨1, 9, [(4, ⟨[1811, 1768661], 1, 0⟩), (6, ⟨[1706822489], 1, 0⟩)], [(30941, 456)]⟩),
  (881, ⟨0, 4, [(2, ⟨[40897], 1, 0⟩)], []⟩),
  (1009, ⟨0, 3, [], []⟩),
  (1201, ⟨0, 3, [], []⟩),
  (1777, ⟨0, 2, [], []⟩),
  (2161, ⟨0, 4, [], [(593, 813)]⟩),
  (6449, ⟨0, 3, [], [(139, 1010)]⟩),
  (6577, ⟨0, 5, [(4, ⟨[], 2491939348331, 1276⟩)], [(353, 1816)]⟩),
  (33457, ⟨0, 3, [], [(659, 1217)]⟩),
  (262321, ⟨1, 11, [(1, ⟨[4231], 1, 0⟩), (6, ⟨[197], 85888626950341377279671, 2361⟩)], [(97, 6194)]⟩),
  (830833, ⟨1, 8, [(4, ⟨[], 1397336797170807890641, 2177⟩), (6, ⟨[], 328914448003502041859441764822572343, 3657⟩)], [(911, 4694)]⟩),
  (1749233, ⟨0, 3, [(2, ⟨[], 44225329, 787⟩)], [(17, 1470)]⟩),
  (52274161, ⟨0, 1, [], [(463, 663)]⟩),
  (4802611441, ⟨0, 3, [], [(263, 2137)]⟩),
  (16656709681, ⟨0, 2, [], [(359, 1232)]⟩),
  (171686630257, ⟨0, 1, [], [(1806113, 508)]⟩),
  (141451988078598368963321713, ⟨0, 2, [], [(151, 4517)]⟩),
  (400706797255068758036954693985521, ⟨0, 1, [], [(109, 1652)]⟩),
  (59416196556663663338167408436938801, ⟨0, 1, [], [(149, 1900)]⟩)]

private def bucket50 : List (ℕ × Row) := []

private def bucket51 : List (ℕ × Row) := [(179, ⟨0, 20, [(4, ⟨[93853931], 1, 0⟩), (6, ⟨[465900166691], 1, 0⟩), (12, ⟨[], 13773436437177678648842599, 2588⟩), (16, ⟨[], 8614271778343053099690062630693, 3185⟩), (18, ⟨[], 35792133474583554973841412894654212574781, 4176⟩)], []⟩),
  (307, ⟨2, 30, [(4, ⟨[1051, 1621], 1, 0⟩), (6, ⟨[1274564409623, 659], 1, 0⟩), (12, ⟨[20390887542170848365521], 1, 0⟩), (16, ⟨[], 22053675034602274485575902995876173, 3536⟩), (18, ⟨[], 588718532815098710796479125910413985451482557, 4610⟩), (22, ⟨[], 401683120750449779428732040086705725978475048199503, 5211⟩), (24, ⟨[1051], 1, 0⟩), (28, ⟨[], 318481001075928189178959788385338895105158645269506784673126940083, 6745⟩)], [(17, 5056)]⟩),
  (499, ⟨0, 6, [(4, ⟨[55918991], 1, 0⟩)], []⟩),
  (563, ⟨0, 6, [(2, ⟨[10243], 1, 0⟩), (4, ⟨[100648118041], 1, 0⟩)], []⟩),
  (691, ⟨1, 20, [(6, ⟨[201261481], 88523, 509⟩), (10, ⟨[], 24854751785966517721989384461, 2924⟩), (12, ⟨[], 11867671737515078848413213281823433, 3508⟩), (16, ⟨[], 6107647843075281563923824418421953565086099, 4406⟩), (18, ⟨[], 1291914609293426832775792841959712034923417907022909, 5263⟩)], [(89, 1092), (149, 3647)]⟩),
  (883, ⟨0, 8, [(4, ⟨[], 55327652971, 1106⟩)], [(199, 1417)]⟩),
  (947, ⟨0, 3, [], []⟩),
  (1459, ⟨0, 2, [], []⟩),
  (1523, ⟨0, 2, [], []⟩),
  (1907, ⟨0, 2, [], []⟩),
  (2099, ⟨0, 2, [], []⟩),
  (5107, ⟨0, 6, [(4, ⟨[61852291453291], 1, 0⟩)], [(311, 2146)]⟩),
  (68147, ⟨0, 7, [(4, ⟨[], 21567178880816699161, 1990⟩), (6, ⟨[], 2329262144889538138096347679, 2818⟩)], [(113, 3542)]⟩),
  (319411, ⟨0, 8, [], [(137, 4458)]⟩),
  (5229043, ⟨0, 6, [(4, ⟨[], 4951217315114730776265551, 2543⟩)], [(13, 4263)]⟩),
  (10332211, ⟨0, 8, [], [(103, 5758)]⟩),
  (160174771, ⟨0, 2, [], [(257, 1209)]⟩),
  (1220002291, ⟨0, 2, [], [(1274564409623, 1866)]⟩),
  (15954977651, ⟨0, 3, [], [(647, 2202)]⟩),
  (9619414659135667, ⟨0, 1, [], [(461, 106)]⟩),
  (30223862073379814571187, ⟨0, 2, [], [(5581, 3795)]⟩)]

private def bucket52 : List (ℕ × Row) := []

private def bucket53 : List (ℕ × Row) := [(53, ⟨9062, 37, [(4, ⟨[5581], 1, 0⟩), (6, ⟨[778986167], 1, 0⟩), (10, ⟨[178250690949465223], 1, 0⟩), (12, ⟨[11681692691969], 3297113, 671⟩), (16, ⟨[4013], 121936356626073149, 1759⟩), (18, ⟨[229], 48462152114082501880441639027, 2954⟩), (22, ⟨[], 370555349068349587926562507, 2736⟩), (24, ⟨[5581], 1, 0⟩), (28, ⟨[], 557561594627818128454615555736113703293876861, 4607⟩), (30, ⟨[], 5451909197716512648567801549394409749475252856973123, 5327⟩), (34, ⟨[5581], 1, 0⟩), (36, ⟨[], 120838084300705448509353018182383428941167922570541284445173581, 6393⟩)], []⟩),
  (181, ⟨0, 24, [(6, ⟨[4338835663], 1, 0⟩), (10, ⟨[52198426022458982993], 1, 0⟩), (12, ⟨[], 1243222805588133145313080453, 2790⟩), (16, ⟨[], 1334330052880007782765169510725896497, 3720⟩), (18, ⟨[], 43713986862401934971169718340891095138399, 4185⟩), (22, ⟨[], 101773284709396412846629241478530447963663365783, 4840⟩)], [(59, 1066)]⟩),
  (373, ⟨1, 9, [(4, ⟨[19408913261], 1, 0⟩), (6, ⟨[93115265278967], 1, 0⟩)], []⟩),
  (757, ⟨1, 6, [(4, ⟨[], 62081, 493⟩)], [(59, 619)]⟩),
  (821, ⟨0, 4, [], []⟩),
  (1013, ⟨0, 3, [(2, ⟨[14071], 1, 0⟩)], []⟩),
  (1973, ⟨0, 2, [], []⟩),
  (2293, ⟨0, 2, [], []⟩),
  (15797, ⟨1, 4, [(2, ⟨[], 249561007, 864⟩)], [(11, 1705)]⟩),
  (2573621, ⟨0, 1, [], [(487, 565)]⟩),
  (92882357, ⟨0, 4, [(2, ⟨[], 663625564212139, 1526⟩)], [(367, 3220)]⟩),
  (133338869, ⟨0, 3, [(2, ⟨[], 17779254119538031, 1673⟩)], [(19, 2378)]⟩),
  (192750517, ⟨0, 2, [], [(263, 1622)]⟩),
  (1205476469, ⟨0, 4, [(2, ⟨[], 1453173518518184431, 1870⟩)], [(157, 3195)]⟩),
  (2919196853, ⟨0, 4, [(2, ⟨[], 8521710269484300463, 1949⟩)], [(17, 3199)]⟩),
  (41284013010997, ⟨0, 3, [], [(571, 3741)]⟩)]

private def bucket54 : List (ℕ × Row) := []

private def bucket55 : List (ℕ × Row) := [(311, ⟨1, 11, [(2, ⟨[5107], 1, 0⟩), (6, ⟨[232096537], 1, 0⟩), (8, ⟨[5107], 1, 0⟩)], []⟩),
  (439, ⟨0, 8, [(4, ⟨[37226181521], 1, 0⟩), (6, ⟨[], 910093483307, 1231⟩)], [(1049, 150)]⟩),
  (503, ⟨1, 6, [(2, ⟨[19501], 1, 0⟩), (4, ⟨[64141071121], 1, 0⟩)], []⟩),
  (631, ⟨0, 10, [], [(269, 742), (587, 828)]⟩),
  (823, ⟨0, 4, [], []⟩),
  (887, ⟨0, 3, [(2, ⟨[60589], 1, 0⟩)], []⟩),
  (1399, ⟨0, 2, [], []⟩),
  (1783, ⟨1, 15, [(4, ⟨[4849081], 67271, 497⟩), (6, ⟨[32147832919817717593], 1, 0⟩), (12, ⟨[], 871340454160141838358855861097139, 3392⟩)], [(367, 4629)]⟩),
  (1847, ⟨0, 2, [], []⟩),
  (2039, ⟨0, 2, [], []⟩),
  (2551, ⟨0, 8, [(6, ⟨[], 35930878162439009, 1704⟩)], [(3019, 2482)]⟩),
  (14071, ⟨0, 1, [], [(1013, 182)]⟩),
  (17911, ⟨0, 3, [], [(293, 1214)]⟩),
  (778986167, ⟨1, 6, [(2, ⟨[606819449156338057], 1, 0⟩), (4, ⟨[], 33475440309245235533746923537320531, 3555⟩)], [(53, 5669)]⟩),
  (23582627392631, ⟨0, 1, [], [(4013, 751)]⟩),
  (93115265278967, ⟨0, 1, [], [(373, 591)]⟩),
  (27935336611728311, ⟨0, 2, [], [(45319, 2024)]⟩),
  (210988204328838971959, ⟨0, 1, [], [(293, 219)]⟩),
  (32142180034067960734115528951, ⟨0, 1, [], [(709, 1311)]⟩)]

private def bucket56 : List (ℕ × Row) := []

private def bucket57 : List (ℕ × Row) := [(313, ⟨1, 17, [(4, ⟨[875335231], 1, 0⟩), (6, ⟨[32528030679467], 1, 0⟩), (10, ⟨[], 45496715226775242238997, 2333⟩), (12, ⟨[], 68230482393564369051965163217, 2969⟩), (16, ⟨[], 8513323650861412285292940499857514436561, 4111⟩)], [(103, 1815)]⟩),
  (569, ⟨1, 5, [(4, ⟨[751], 1, 0⟩)], []⟩),
  (761, ⟨1, 10, [(2, ⟨[579883], 1, 0⟩), (6, ⟨[], 28059705349957, 1384⟩), (8, ⟨[579883], 1, 0⟩)], [(67, 1822)]⟩),
  (953, ⟨1, 3, [(2, ⟨[5023], 1, 0⟩)], []⟩),
  (1657, ⟨0, 2, [], []⟩),
  (1721, ⟨0, 2, [], []⟩),
  (1913, ⟨0, 2, [], []⟩),
  (2297, ⟨0, 2, [], []⟩),
  (5113, ⟨1, 12, [(4, ⟨[13080080081], 1, 0⟩), (6, ⟨[10768274427527], 14686393, 738⟩), (10, ⟨[], 3016442826067111579027810742400547, 3447⟩)], [(71, 4256)]⟩),
  (5881, ⟨0, 3, [], [(1214826131, 880)]⟩),
  (70841, ⟨1, 6, [(2, ⟨[128341], 39103, 472⟩)], [(19, 2674)]⟩),
  (704761, ⟨0, 1, [], [(839, 369)]⟩),
  (2180921, ⟨0, 2, [], [(331, 868)]⟩),
  (4113721, ⟨0, 2, [], [(233437, 1235)]⟩),
  (4849081, ⟨0, 5, [], [(1783, 3215)]⟩),
  (2666986681, ⟨0, 3, [], [(227, 2667)]⟩),
  (15595887414521, ⟨0, 1, [], [(1987, 144)]⟩),
  (40911050578149780601, ⟨0, 3, [], [(43, 5209)]⟩)]

private def bucket58 : List (ℕ × Row) := []

private def bucket59 : List (ℕ × Row) := [(59, ⟨12387, 10, [(2, ⟨[3541], 1, 0⟩), (4, ⟨[181], 1, 0⟩), (6, ⟨[757, 4691], 1, 0⟩), (8, ⟨[3541], 1, 0⟩)], []⟩),
  (251, ⟨1, 17, [(2, ⟨[1471], 1, 0⟩), (6, ⟨[251059142817757], 1, 0⟩), (8, ⟨[1471], 1, 0⟩), (10, ⟨[], 996485371546731729076261, 2471⟩), (12, ⟨[62779574892815645663533519513], 1, 0⟩), (16, ⟨[], 249180043038801367302733789834105034017, 3954⟩)], [(113, 906)]⟩),
  (379, ⟨1, 9, [(4, ⟨[45869891], 1, 0⟩)], []⟩),
  (443, ⟨1, 17, [(4, ⟨[15971], 219721, 550⟩), (6, ⟨[217869037], 34770289, 776⟩), (12, ⟨[], 4404360096179607343163757878077, 3155⟩), (16, ⟨[], 50656081042653485336569077077586023, 3573⟩)], [(67, 2844)]⟩),
  (571, ⟨1, 19, [(6, ⟨[41284013010997], 1, 0⟩), (10, ⟨[], 8808628862455349608700119, 2568⟩), (12, ⟨[], 3309226438105732213448334229, 2833⟩), (16, ⟨[], 127920157219911700633452265518208659917429537, 4542⟩), (18, ⟨[], 4803318666375357685849523217991738994372756383, 4704⟩)], [(31, 1751), (167, 369), (461, 1238), (2393, 684)]⟩),
  (827, ⟨1, 4, [(2, ⟨[684757], 1, 0⟩)], []⟩),
  (1019, ⟨0, 3, [], []⟩),
  (1531, ⟨0, 2, [], []⟩),
  (1723, ⟨1, 16, [(4, ⟨[1445413861], 1, 0⟩), (10, ⟨[], 1767667399325495343379133, 2496⟩), (12, ⟨[], 55226652022619479793648525108175427, 3577⟩)], [(41, 5022)]⟩),
  (1787, ⟨0, 2, [], []⟩),
  (1979, ⟨0, 2, [], []⟩),
  (28411, ⟨0, 10, [(6, ⟨[], 18135787117613230353787073, 2601⟩)], [(3500201, 4653)]⟩),
  (1424443, ⟨0, 1, [], [(1193, 43)]⟩),
  (5885051, ⟨1, 12, [(6, ⟨[], 1703364002236503286219207021380083513, 3731⟩)], [(367, 8049)]⟩),
  (53306107, ⟨0, 5, [(4, ⟨[], 8074355653340698936673238920201, 3182⟩)], [(109, 3818)]⟩),
  (585604027, ⟨0, 6, [(4, ⟨[], 44869290061550428223518235328061, 3259⟩)], [(103, 5330)]⟩),
  (7960598843, ⟨1, 6, [(2, ⟨[63371133947133537493], 1, 0⟩), (4, ⟨[], 3159638565885970470399839957774658431, 3758⟩)], [(151, 5786)]⟩),
  (2141993519227, ⟨0, 4, [], [(17, 4009)]⟩)]

private def bucket60 : List (ℕ × Row) := []

private def bucket61 : List (ℕ × Row) := [(61, ⟨9253, 24, [(6, ⟨[52379047267], 1, 0⟩), (10, ⟨[4242586390571, 859], 1, 0⟩), (12, ⟨[], 2698588123869212594293, 2206⟩), (16, ⟨[362759437743508955104646759], 1, 0⟩), (18, ⟨[607127818287731321660577427051], 1, 0⟩), (22, ⟨[], 40957844886377442763169709027626155549, 3873⟩)], []⟩),
  (317, ⟨1, 10, [(4, ⟨[2961121], 1, 0⟩), (6, ⟨[13739597803], 1, 0⟩)], []⟩),
  (509, ⟨1, 6, [(2, ⟨[6037], 1, 0⟩), (4, ⟨[6114099671], 1, 0⟩)], []⟩),
  (701, ⟨1, 18, [(2, ⟨[492103], 1, 0⟩), (8, ⟨[492103], 1, 0⟩), (10, ⟨[], 322411222976532914376077399, 2729⟩), (12, ⟨[], 14100554566988321308501374085194613, 3516⟩), (16, ⟨[], 24853508084130541684710794031038488142140841, 4468⟩)], [(19, 1464), (89, 2718)]⟩),
  (829, ⟨0, 4, [], [(11, 151)]⟩),
  (1021, ⟨0, 3, [], []⟩),
  (1213, ⟨0, 3, [], []⟩),
  (1277, ⟨0, 2, [], []⟩),
  (1597, ⟨0, 2, [], []⟩),
  (1789, ⟨0, 2, [], []⟩),
  (2237, ⟨0, 2, [], []⟩),
  (24061, ⟨0, 10, [(6, ⟨[], 1750240756974145601201, 2187⟩)], [(109, 4251)]⟩),
  (59581, ⟨0, 12, [(6, ⟨[], 395890950235806084732638099, 2739⟩), (10, ⟨[], 1420020660872365743337308830210159373429280763, 4649⟩)], [(113, 5608)]⟩),
  (617341, ⟨0, 4, [], [(2017, 2432)]⟩),
  (8576317, ⟨0, 4, [], [(173, 2721)]⟩),
  (37140797, ⟨1, 6, [(2, ⟨[1609, 51157], 1, 0⟩), (4, ⟨[], 1902851459131659791479107331261, 3118⟩)], [(37, 4281)]⟩),
  (4097920381, ⟨0, 3, [], [(1087, 2201)]⟩),
  (15100497917, ⟨0, 4, [(2, ⟨[228025037356421836807], 1, 0⟩)], [(101, 3889)]⟩),
  (31130721917, ⟨0, 4, [(2, ⟨[], 1990436931425263, 1575⟩)], [(167, 3573)]⟩),
  (112954068984392784784168156157, ⟨0, 3, [], [(367, 6390)]⟩)]

private def bucket62 : List (ℕ × Row) := []

private def bucket63 : List (ℕ × Row) := [(127, ⟨1286, 24, [(4, ⟨[262209281], 1, 0⟩), (12, ⟨[], 17745074512381246528093441, 2600⟩), (16, ⟨[], 4616286038541669433183364625464321, 3466⟩), (18, ⟨[], 74456077515638586287814488044114033537, 3900⟩), (22, ⟨[], 19369349555573971915591022666834837417546889857, 4766⟩)], []⟩),
  (191, ⟨1, 18, [(6, ⟨[10627], 183569, 542⟩), (10, ⟨[], 64955127378814706256961, 2349⟩), (12, ⟨[], 1347929376588283529, 1866⟩), (16, ⟨[], 3153651086937051299292748168322873857, 3758⟩)], []⟩),
  (383, ⟨1, 8, [(2, ⟨[147073], 1, 0⟩), (4, ⟨[257351], 1, 0⟩), (6, ⟨[24918639887359], 1, 0⟩)], []⟩),
  (1087, ⟨0, 11, [(4, ⟨[4097920381], 1, 0⟩), (6, ⟨[1651113709150307137], 1, 0⟩)], [(257, 2727)]⟩),
  (1151, ⟨1, 3, [(2, ⟨[3673], 1, 0⟩)], []⟩),
  (1279, ⟨0, 2, [], []⟩),
  (1471, ⟨0, 13, [(10, ⟨[], 4532707776990342372167053, 2539⟩), (12, ⟨[], 102718202448455962998021356542005747073, 3914⟩)], [(251, 3713)]⟩),
  (1663, ⟨0, 2, [], []⟩),
  (2111, ⟨0, 2, [], []⟩),
  (2239, ⟨0, 2, [], []⟩),
  (5503, ⟨0, 2, [], [(929, 264)]⟩),
  (10303, ⟨2, 12, [(4, ⟨[30241], 372649725281, 1191⟩), (6, ⟨[], 9419343444813078071359, 2262⟩), (10, ⟨[], 13479666657447977494975605754806702753473, 4132⟩)], [(101, 4742)]⟩),
  (46399, ⟨0, 6, [(4, ⟨[], 4634937078179747201, 1922⟩)], [(43, 2589)]⟩),
  (86143, ⟨0, 5, [(4, ⟨[], 117916834261, 1140⟩)], [(293, 2317)]⟩),
  (103231, ⟨0, 5, [], [(709, 2578)]⟩),
  (459007, ⟨0, 2, [], [(677, 627)]⟩),
  (5064511, ⟨0, 5, [], [(283, 2918)]⟩),
  (46753151, ⟨0, 2, [], [(347, 1318)]⟩),
  (875335231, ⟨0, 4, [], [(313, 3413)]⟩),
  (3117376319, ⟨0, 2, [], [(241, 1442)]⟩),
  (502628805631, ⟨0, 3, [], [(89, 3395)]⟩),
  (24837228904511, ⟨0, 4, [], [(103, 4474)]⟩),
  (24918639887359, ⟨0, 1, [], [(383, 525)]⟩)]

def table : Table := #[bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9, bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19, bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29, bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39, bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49, bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59, bucket60, bucket61, bucket62, bucket63]

def support : ℕ := fromLimbs [77629546279357224409803072363802995448510280782645519861127694274609523608875, 68468653512474284812772824452967928203306658232071261840888642482612204369366, 49792353670930095029583965679069831069911026720000722582056730572897455663419, 91453004718546480166182897022254881056359619735702947549250033339617553455949, 47101599561509736633139571826436276447781500832464812665437380492463993264302, 50470809548341372162350247434762045588880160591155787910368727663994978862068, 102046710886067698156465242227896592308690029977275906543994775596500682743750, 40649276877666551075344303617840581563584487537116782962748829766203866014572, 94959718247871055533868696373344206066200091724520525874421813590943069140011, 16423994891180195108128597054374707832667061215845788578612419878874127112048, 67829878878690223499220503065266612716063655192204686953748435292962866529427, 34085599413033997445206398075192624651082069463623149167646522093874063651255, 80176841885345710168982200686955382858138720950148352623910400375587661912811, 68211007326638625168283399641033445356254385154133041482619016402860708575999, 20873182697966889685017643638825417499931478509031051777175695198857069352124, 114800873571337187893100413144698149130392730979146023586664317412546902941177, 20236582827898967458012077605207125885109519147282815576445021947004659204084, 81388417401719599337209531349453971071900231100304045482592115311101544239391, 38961972277335438114202072765650521034586089636640330374921409701672774840509, 65919256962815212825597583952587737161015214538858450347787005700651989158747, 96677151684783382719651237178437865574902884686352340768392928281340931872672, 88370957570078092603584855690360982362481314523005160030937369074738965312763, 35985271740086064763961375022944759965615283399627643963502786463386949797412, 80984224205007832700231880194934547687276213785025874642348777738388716139580, 98285253004102274351316638953437541924397181185871126723436584256457863839110, 21107452888477404207544411503736837936132426138240930371533961990295906007090, 48677241172124271382312617905474357585782930192893946441082435099609653910116, 55295010373639824385074636559424971817550836631246499123784728773521079859392, 57622353501855939905179631316775024024847588770549276848048124655167757553071, 85543310921855333331432121181180937073397308340646937777985017512764514066108, 49455798235192466082355518344613633658554127511387088001787786060838062855196, 59109785484150860829851978126734385091889255372596777926044443193702020221275, 59401997794163311373798074517698853926192984186589436030548803222591434389048, 18258469475833812858692522663724017488125531114722172479194434072932628835992, 101273847998012685262555761954291231032798315768127824649983583383162550991780, 38170518152069446827648322735939136214891770826671721303890032821304258933466, 38041835633592115872963183704240337267865395839405313356060788319310245132093, 13879687592430478370900595350661489706000561889073601957672860405991541830650, 81552113051093851138944654814744814386184310945919770941404532349132906857460, 48466520613214071037325137673466273975624449079615051783512447277281491197653, 9409444138978488411993077890394790276878877788019856588622210738742529413067, 90398425093051135153205442637773299749330981712864440322636660881655486060398, 44578315673683684929409107916894239337844375812198741300292921799401671631763, 25408233902924417304612116833271394953526502937977549535545772182031795013229, 29746901881742492057745724003636267934534385308922434954737460200309713707862, 8155332143682256279372612777050813860518078294670859285703021449497184449838, 37783605501177750711687173854368913676415625183534415921010640226254663167593, 7055710602038747382936836857673759966893482025646922796573747697403626843910, 47884339595490489507273333192541827483704941058073377787941219940519585464914, 61329693246118306129689443575397332072332725820035116892987083763309121706606, 75077349868039095784683124462055093880992625562795736906758212551704054170951, 42370405438076418588646539150954752086814682498504224006388268892468501279566, 82122652891702213878779493071831281823107320470602032040813311349596117262098, 95693851039705497154397864724076888981847573631745713055056781061037161057926, 6629920365168904658309407942985006359738445930223341045184817755083835882090, 26296720618150253216010274263080713832531031785989259252249541111333636516415, 68327129217688360074145805844290147798506228015272595676406919214205241634454, 82238268528163178333478510068052280728199969938029968336240463025585712875380, 92709839870154720205622224553544781596958722032025279703016688452002367204256, 37634520090642778582228192071816950680750435645827664869992289841454383506941, 21668047335453124526150332097892914043620350947283906897937299121262849668970, 10466520080031201511647150822101469819803356956119888843306341734064913613131, 86064140388454115685502706510038234667965500087016261843680098321970724482640, 90468281313482966087921628977145420708577423514348466768329774209493559488682, 36573502300484274507027442083117182155325368196333700993243230195231863005852, 33811605581163450913310978868075422880844729744778157382547551704059940721643, 36134624492316773887943265711180863715485336050767652395702222338282138708681, 52994014210140119371615649360502895576507169778792077086611823978160152330633, 6176657830973286537021756050676025159203526160780336915484249828600054096135, 81602462163572429125500370092625635389450697278183517899587987912008077722062, 24910814397778745154664823365041337214464438463675902089909713293347823274776, 63561659833952532659640228942633104375912388704884764265696080637889298584698, 39345217499829239613709209829638370975207471350578406819842288059786021858989, 105573947539768882099036838978550567525842079816902407436110043990510022623494, 86884514488982471725715619615905172317224205214118435190742745102292035555355, 64366362681558492474110657243011579523120931872168008733271926233723960875880, 55362680828911408239674194245447338298405722517441921669988416030789101907457, 34936961929646706278178015048393281154709914850886964514956324622280111322442, 92550347528592033509093785726339876462930096063823149923075897802828909785287, 83902413273904720334864447066996972275783014584416890397838593123647156669260, 88814287203836122445027038485004306550274974952079281989274228183726407273548, 67316739690564105342255647434990781004248222909298997473331077647288495227873, 107904315805842413899924161436906320820663998913574977510756485823587420539555, 97761331517709461485452796434252264714829514374580693232083860834561075049153, 17650004745999613929465905141246643886398546647349643616946772231581001176694, 46529310999710386923567600964943043758845632732035548950382444064545038884982, 69901050784779891560323791909647804639744165692092424102412799245710712801945, 88931385087161571345757291277549500841132128333887198122934106582035806190350, 10355206676619368793508160244747213238120188271158796408032074332392385087721, 59979998725431795978633221409069265278635881475372661121103672243630973157202, 51979164455857011592363165652357513050427202352915835726739697215933086212694, 105152095445580100387676538709276545495999055677555845632774954377693610587667, 72774360571513025208573547650845392519860873177524332979807150841314178439285, 12975477965465078337803633507887586893796570836415416630906339751889590680639, 56058883982434368583685058523714267105427560426774414665126956841282114917338, 71664010793697422233031702730020135468070653064151647432411757856681984523157, 67907705531286092137441448115202416411955139923249475546410476461676462603060, 58855153182035811076745307627409974091173660818110796670525214992866611442960, 109555807085629385956481545231235596816163836052513607652385870216858275657198, 90143729722991759944145919320499430571606706757403909279704786635926157298298, 59870292114693014347183444596867030749626149804459854127603696609832472172653, 105193912557104893645443527780293673561732668199181239905347728228506686482737, 7640942632535183139046122118570767831039179226422194313536395334438140753234, 90227885661685762708453616543796812803133144698585068404289961605212628585797, 9346369643569571156767530621486583642830981825850409516420630782950791533654, 82194219070486816223064310534038188747484391811433541167495845671020376804808, 96972582620836398699328486942760874474604859478198296949684731175277776009808, 95618221027366763507166004636304241922577595091965118883580778779931848668850, 106797906490497450099369819310037674705314520992657608180000199748836223014911, 93152007446446352239919887718927519229004593628575422263857777356228946319322, 36313212717469024038410553380723642490028867769211389882129878946725500015952, 24620952878399321898437951216028064765167691313443925832749017578310021951922, 88994766750053068595491783971491815348559866277546466907719264939767234755940, 28363714612388163772305146752363823068187423290386982933745119211765374506241, 47767057645499669650158911221084331038269276715345835024858475244451355259457, 14073514796394879859785617405488154605251685983868371257088333997117646069792, 26470341965624833900948147282076071116897309293530034138019105893767372712218, 6721797734490172437419405541311475041300346952197859094948607237518441320940, 110077247199363533267355739795709047117294209653338808219617645437179353883216, 21934346370426423723047667896235269169867559059770823290796372518130288832243, 68325557981118189996896127724068957198735627148373785502665608897328373612641, 100809923232390930467834259542023382436616528072445033279543424827788053963392, 43566329075961796077282012764273742823855984398798371968712755320835665306515, 52140331636137726312371676384340843470096062837856410686173164285014583615877, 78677347222344599116594760353224118657606824479438104332407438936189909319119, 80570612455445314783131590087737655669671050337183420481128210807038856479134, 48448545267710245705021461535751792148055104756619571855586629252824351499939, 2067540196287349529169042192534870746374743937794973798579194579806974621361, 89512830952356581074772395715608685051042036572208273815556284348510681813384, 93564711398761311888855254753099153978628174439243199333960309476959085881558, 90461579525581791711979544676732816404743878594340401263136421336477067920297, 41206893234401108449479596325276148591923351534846473069155266250741263286078, 37430987568718051948586167865238534314554650172708561285147780019142339688250, 52780384654330036792432620136735239250935207518722170762017903425858476096546, 45883613508879103617494024343594786170231804605681641321641804620072157511134, 82832441471724575861190355944501512076454950407457461930394531478891650927, 56793000530957462614729807984210150995576832915609762441790680047146896322438, 56573528558075985024169527772390024351247585265213850384159715500165981887697, 82137179490005479080345889995416284416277769887226720328700104614792850823450, 115625257707877836161125886574874536428054450757467224806027936888766782707586, 69805529152193068488759008525000504537375824552007300556914599091649295062855, 2708399980912915191681709632867141127331709467437033267634020811843342]

private def inverse : ℕ := fromLimbs [47579993094063718805617535456277271935813183445432321293314030592403430900406, 38832194080556201486811714404975831744279242365097867535639268310944775559869, 21166843552855908924932488983731125114767435115125627347225916833393247391512, 38549773318493060407030386472314306403158082327007452544686899906273576489028, 57302076632552227178788299639159735717633753746867029058886179223096451737131, 70427386163628790805660146607247086535372544699800321815072932013925703683767, 67630303236336606422010911610871764894479610331133581704526472327231433780051, 102644507106874776975548883330437300218291607800440569609940203892346256634221, 20231752434882362233696360734958593536545972666278829068297146217484979044045, 115020873359027618272332216373598431273809802744903310839841821258507206086119, 106135594470791660107452128818069066596906300185019710986079383748788931373374, 30421591918890608275331502974950962302620184260059663698679451856764750372587, 32444575095513557357678908587430659470223002158665996623094851509887866726341, 36480013574813116571487052342582861693717393395465038209306939266596153755503, 13600166531730692916916572769120090915708447190172384725148320077563740599381, 85553000721589829520787110761166827268666251440198632242908144003768320348561, 48975274433268063785985240908234690325424755439084538343496096283348116002321, 68361862818850944529976467392627671081484985831665177166114095762500219885281, 53166987692361554706253376811619343104758841860906874991383448791619390991678, 22846791198988747389458254343087092042480734724379259535393991312141872094963, 38933049902755044325310427225922688851055234420183418244658343004358920310245, 57762545151729185737869333814225111771827369785942688124861041085186835037454, 111251798248910683554519443531075290795947918173738623331837938198648883644370, 45813600843092060554664994988681424049937484144201743605505648021609820121394, 66688216240316498248731774116075054429176648937899017377575893808918910801772, 51410985310035451655668084235620669591662132983830529797778280293253034820452, 17020972987432229571089991797408374294763845341172435850011708390998340759520, 91050344669609322232287610181622675071253508777857089037862333534461319975584, 46643164040301338160476721877814226325035968930248560834803613778624320880711, 36483532858722309900066392840107627062728216119036341899436111152692657132024, 47332342053608141668934180625320905662076295855398702974908644140938257530422, 64172976166125287772887368299154672108553674694853778204746748212294359266522, 92223528445787948658690322575818429319210168748324687152527010982258415338356, 40441573193517533142855246215074969266588051730727431806538016061873751206490, 66617436402987743944810660735144883544627822298160992827943956031122928863240, 21052481204748231163731612253845658421800395750693451370106443759575185281431, 95523724125613792529991812882468433074309725152052775333573435536757302672949, 12796765864720149115143697856455518178993124143166522094233931887389008911059, 62091631639425418008672726955622661594377691732056843792560590251284179407809, 65414766319374218849403464676810575484066100785546638523544697851062038261179, 8287007536377279403236967665097423082207110607468596603224505914835188204900, 62128964851983618889336274948123908593953494376413366253336759111573171568174, 84351362673208889309157566531771768273031416538717460510138746461764590012752, 34022028975742703859004502398200246097657493399429892086779494615853688353847, 11056605224568282565643721571754927474566487012218064455737480161313085493047, 63122826298687160505909480959074781137656177661322577634770230106439447264741, 49982197489593261292142017182373998090180019557232076256974883431604604299537, 104579101320548774623521625297594158652658857703360488489840538018352547557845, 25955637128808338232279121395457273868377765809676691962257509751424388307312, 84499121785800383970798953645594530642719131909614556343606825064197303739202, 108869012354283796492629657338197097228157381709574405991148217707990005048424, 99042166838898300192397944512521673626129259546483825052855460902794419412941, 90359246941538301156361354389280691338994480052406541356109872512441472983197, 104549307347699295291968025749479410801895416452052030358306823314873891401732, 76236921590448116023340553726555274395003041459900054025934136722288208550175, 72318705379297213628413035800527386952871337619350590039849903822319672306589, 39069223248671679171753634666016739156337475973477972522602167306597733777682, 109265816089426063902075896009247271106979750541871324337487433415453509224352, 81475157246704414926755328902053200334150948078774717460746992994753024421146, 103085051988243253741132227496958718818224595175908572572756532276737462187633, 67973305999833739424344549707471278365786192765839186444431938736886929557397, 23499133168692721643151952937319254739140128408575662608262003374199819631831, 38593531884588861526135886026929026588548238983714714007222003152094317265147, 59011585908521990334943229003889184161592398951710180157908847865069264614944, 18536448984056121757658003716809925731372320627803593221318473618373590943453, 58579322254624972705356240291298310758100717099767118125271272913232355140254, 59755398284212085956527374638655662101839227172980648965889442073847350518688, 105564865753804832336189275902442551277533769356360978398018432534171340334047, 33646260205415732864141249957880079047525950409340637756259961016619257610539, 41314633466076137528339382295061811535708437104375303261026486345045685180624, 38374063418252223740538588043727956061409336523585475899740124491748090151032, 60446961984325320716028191821960253543272980869939171823949842732240586305620, 50764123263895413712046644209931808385259133199867643577274705648125996684718, 42930604036716006152398104523817679050694853946345676221595461828294165863600, 95489914867809462019032686913819498909125336153201531517386221058589636828960, 61784870498758323872463923236379021775268617038816887060994727027543624646619, 45674259412992176663982887574959178735855174516243865246884513739233667287717, 13807189754136964115382426842923884637892379626607918857453419837830093215120, 86540368568202971612562367938866188938772375692544558732751118430374677153696, 94294806577536097246453881702773395234926311805296803013106942884424879849918, 67344512296644196061890129668838600193924869032082471375780966739573551725872, 59679881667341404051184962917830971123094930056109959451108051986315238470650, 52869282473795882527585523529209041488356884645570995943219410575432149937051, 108648176084217347111871909657556039509251340208374822167466530193698085125055, 8286848290650809212458222412654553333589630487177961802862591036848465617259, 94888590581840755337530444047053787826096746667898261517439283986230595879549, 66871514341686669473937544773770343452907961144888768345631225671423068397928, 102368375792899390718123065302572149885923662565842497831497595353707555338303, 66531230320927502674390925874592807537132457594908370643365483803014378255852, 91225227708201618426205642219069028334022884599758437252669129170412149039588, 78007415657356180815209338022768253931961602937983431095063545414923055887170, 88683408758680868309472266605035376288798967954847272466956417404374203126457, 31665372445141947762230818060075538510879438155234079524291987831016276275924, 103742608162468441122209927721219146287481841351496254479767359252600640546379, 27336832799900066230337952780252827847399312201148608790735786633829113842582, 13986662089417586808440422829062442616074155612038048623888086067312505448331, 69908586452133587066422294321650266574934679899609966263320830134597344095487, 42264331705238041931483135392485267562960972555385971756358787589423181849232, 13397004144698131843968842122985623401649881592784972681877192275154257969470, 96850525789094194043433766104074960221043065495236239994738949748942486633502, 30338333068418688379182123937448745052007302337401808982026512884857716527162, 7594966643391689027820856362692567267857330033791343177464657393846713753357, 28023736347848383217802626533984818026149730129902180854273627447338738933649, 101618834771841473373256949390021979764301316085620498513219044050704949599595, 14678197364671353644431070134585053870949518530674775595370619994548541087082, 33825718853213603652894865064737391993774411705439789294077134527836466991837, 38986386793925180088772726316814448817664579416580191840273171337558445211116, 89325444688992992413647839909275028820813139053944495688880926197823390362473, 7631183735964521351386668075802854536271967159356516201204578205074064177628, 58372980770595286690985456730717544643952269145809907634116781641576653096876, 14333998717993505210643703018708170755628472015636143825400072530758276574922, 43985734604359671060938502288035668245635238660223440618171712915344279523718, 23631099815189082083756938027110613407578667378255737144422003843159560439527, 516016775068360235472589257887828504133563108315899979765238868574538511149, 77220034659037437429573319950614730196001468728799704727345827965983586646296, 1221240833772608406217079358760498130223234667370687360605069706078345915164, 67684916550302067592878111942219178884278679027941092717158189689483396831178, 88059170105981502926731633549956398624909960411097881522720753910166610186259, 16658016044845837745682896110080050309518023367841092112044791386884032432954, 2895399854725209987390190069479837697268177183741659103765349193417732828680, 66751984139244595091824407760964878926338812529558628245384429320621064655999, 20084551743255466936086254583447971875329252677424586801239628801456148377548, 56059099662987688455839953517242777664979296762201392817278814792315892009189, 35106148306381062758267622988273748297101910578295027665230027608236421058860, 110099188834319814763314856385964670882293227328292023416486365438681105052237, 79059071934557239769006429796364576254981547046171687049396879004411272910484, 108987729463033574949196312023253830669665961480681546841490922784295847378782, 2737646412196859656615922184886736222524301426643765321619940179873183291131, 28926392213460839134138681474805707765229144034296475653728549362636217587725, 76394874362982260790838886668212408082638179659446033817782705871043523680000, 40840960303036455703173753355464446094253976676752685994486404036117855766824, 59762147891569484216471416049959881487450122918635950515005369759606699902776, 19046092742006695693451248539564381320009219609030068270021981121850856979576, 62200415097265511926669430415085360292743432432939102567404843948644394135385, 79897026305785915351278247242406952315803939580556670420169533367744735463457, 60065843291660577814978845978572055875928276666931411689154818636632210726170, 658629365956365891207531584299102727788392411329572447062784966191703132044, 18357726592728016511822194291410368972189535686677155600011130703775474507952, 97080387419712169998912377393458832152611729605957072176907981922691696317390, 67048640370780605831295646537605281397008329166350218304559772268443205634910, 112958147910154541807943486288233393281604683154799345039526303543584525027726, 2241800496526446425776421386689264274798491786135024807373170990378454]

lemma coprime : support.Coprime (excluded table 28115) := by
  apply ResidualSupport.coprime_of_inverse (u := inverse)
  decide +kernel

lemma coverage : (List.range 2333).all (smallOK table 2415) = true := by decide +kernel

private def validPage (bs : List (ℕ × Row)) := bs.all (fun x => rowOK table known 2415 18000 5115 support x.1)
private theorem checkedPage0 : validPage bucket0 = true := by decide +kernel
private theorem checkedPage1 : validPage bucket1 = true := by decide +kernel
private theorem checkedPage2 : validPage bucket2 = true := by decide +kernel
private theorem checkedPage3 : validPage bucket3 = true := by decide +kernel
private theorem checkedPage4 : validPage bucket4 = true := by decide +kernel
private theorem checkedPage5 : validPage bucket5 = true := by decide +kernel
private theorem checkedPage6 : validPage bucket6 = true := by decide +kernel
private theorem checkedPage7 : validPage bucket7 = true := by decide +kernel
private theorem checkedPage8 : validPage bucket8 = true := by decide +kernel
private theorem checkedPage9 : validPage bucket9 = true := by decide +kernel
private theorem checkedPage10 : validPage bucket10 = true := by decide +kernel
private theorem checkedPage11 : validPage bucket11 = true := by decide +kernel
private theorem checkedPage12 : validPage bucket12 = true := by decide +kernel
private theorem checkedPage13 : validPage bucket13 = true := by decide +kernel
private theorem checkedPage14 : validPage bucket14 = true := by decide +kernel
private theorem checkedPage15 : validPage bucket15 = true := by decide +kernel
private theorem checkedPage16 : validPage bucket16 = true := by decide +kernel
private theorem checkedPage17 : validPage bucket17 = true := by decide +kernel
private theorem checkedPage18 : validPage bucket18 = true := by decide +kernel
private theorem checkedPage19 : validPage bucket19 = true := by decide +kernel
private theorem checkedPage20 : validPage bucket20 = true := by decide +kernel
private theorem checkedPage21 : validPage bucket21 = true := by decide +kernel
private theorem checkedPage22 : validPage bucket22 = true := by decide +kernel
private theorem checkedPage23 : validPage bucket23 = true := by decide +kernel
private theorem checkedPage24 : validPage bucket24 = true := by decide +kernel
private theorem checkedPage25 : validPage bucket25 = true := by decide +kernel
private theorem checkedPage26 : validPage bucket26 = true := by decide +kernel
private theorem checkedPage27 : validPage bucket27 = true := by decide +kernel
private theorem checkedPage28 : validPage bucket28 = true := by decide +kernel
private theorem checkedPage29 : validPage bucket29 = true := by decide +kernel
private theorem checkedPage30 : validPage bucket30 = true := by decide +kernel
private theorem checkedPage31 : validPage bucket31 = true := by decide +kernel
private theorem checkedPage32 : validPage bucket32 = true := by decide +kernel
private theorem checkedPage33 : validPage bucket33 = true := by decide +kernel
private theorem checkedPage34 : validPage bucket34 = true := by decide +kernel
private theorem checkedPage35 : validPage bucket35 = true := by decide +kernel
private theorem checkedPage36 : validPage bucket36 = true := by decide +kernel
private theorem checkedPage37 : validPage bucket37 = true := by decide +kernel
private theorem checkedPage38 : validPage bucket38 = true := by decide +kernel
private theorem checkedPage39 : validPage bucket39 = true := by decide +kernel
private theorem checkedPage40 : validPage bucket40 = true := by decide +kernel
private theorem checkedPage41 : validPage bucket41 = true := by decide +kernel
private theorem checkedPage42 : validPage bucket42 = true := by decide +kernel
private theorem checkedPage43 : validPage bucket43 = true := by decide +kernel
private theorem checkedPage44 : validPage bucket44 = true := by decide +kernel
private theorem checkedPage45 : validPage bucket45 = true := by decide +kernel
private theorem checkedPage46 : validPage bucket46 = true := by decide +kernel
private theorem checkedPage47 : validPage bucket47 = true := by decide +kernel
private theorem checkedPage48 : validPage bucket48 = true := by decide +kernel
private theorem checkedPage49 : validPage bucket49 = true := by decide +kernel
private theorem checkedPage50 : validPage bucket50 = true := by decide +kernel
private theorem checkedPage51 : validPage bucket51 = true := by decide +kernel
private theorem checkedPage52 : validPage bucket52 = true := by decide +kernel
private theorem checkedPage53 : validPage bucket53 = true := by decide +kernel
private theorem checkedPage54 : validPage bucket54 = true := by decide +kernel
private theorem checkedPage55 : validPage bucket55 = true := by decide +kernel
private theorem checkedPage56 : validPage bucket56 = true := by decide +kernel
private theorem checkedPage57 : validPage bucket57 = true := by decide +kernel
private theorem checkedPage58 : validPage bucket58 = true := by decide +kernel
private theorem checkedPage59 : validPage bucket59 = true := by decide +kernel
private theorem checkedPage60 : validPage bucket60 = true := by decide +kernel
private theorem checkedPage61 : validPage bucket61 = true := by decide +kernel
private theorem checkedPage62 : validPage bucket62 = true := by decide +kernel
private theorem checkedPage63 : validPage bucket63 = true := by decide +kernel

private theorem checkedPages : [bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9, bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19, bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29, bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39, bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49, bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59, bucket60, bucket61, bucket62, bucket63].all validPage = true := by
  simp only [List.all_cons, List.all_nil, checkedPage0, checkedPage1, checkedPage2, checkedPage3, checkedPage4, checkedPage5, checkedPage6, checkedPage7, checkedPage8, checkedPage9, checkedPage10, checkedPage11, checkedPage12, checkedPage13, checkedPage14, checkedPage15, checkedPage16, checkedPage17, checkedPage18, checkedPage19, checkedPage20, checkedPage21, checkedPage22, checkedPage23, checkedPage24, checkedPage25, checkedPage26, checkedPage27, checkedPage28, checkedPage29, checkedPage30, checkedPage31, checkedPage32, checkedPage33, checkedPage34, checkedPage35, checkedPage36, checkedPage37, checkedPage38, checkedPage39, checkedPage40, checkedPage41, checkedPage42, checkedPage43, checkedPage44, checkedPage45, checkedPage46, checkedPage47, checkedPage48, checkedPage49, checkedPage50, checkedPage51, checkedPage52, checkedPage53, checkedPage54, checkedPage55, checkedPage56, checkedPage57, checkedPage58, checkedPage59, checkedPage60, checkedPage61, checkedPage62, checkedPage63, Bool.true_and]

lemma checked_rows : (keys table).all (rowOK table known 2415 18000 5115 support) = true :=
  ResidualBound.all_keys (t := table) checkedPages

lemma budget : ((keys table).map (weight table)).sum = 410870 := by decide +kernel

theorem divisor {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500) : ¬n.Coprime 2415 :=
  certify (by decide : Nat.Coprime 2 2415) coverage checked_rows coprime (by decide) (large_tail (by decide) (by decide +kernel)) (by decide +kernel) budget (by decide +kernel) ho hn hs

end Cover2415

end OddPerfectCertificates

namespace OddPerfectForcedPrimes

lemma forced {n F q : ℕ} (hq : Nat.Prime q) (hn : n.Coprime F)
    (cover : ¬ n.Coprime (F*q)) : q ∣ n := by
  by_contra h
  exact cover (hn.mul_right (hq.coprime_iff_not_dvd.mpr h).symm)

lemma valuation_lower {n F p t : ℕ} (hn : n.Perfect) (hp : p.Prime) (hd : p ∣ n)
    (hc : n.Coprime F) (htwo : Nat.Coprime 2 F)
    (excluded : (List.range t).all (fun e => decide (e = 0 ∨
      ¬ (∑ j ∈ Finset.range (e+1), p^j).Coprime F)) = true) : p^t ∣ n := by
  apply (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr
  by_contra! h
  have bad := of_decide_eq_true (List.all_eq_true.mp excluded _ (List.mem_range.mpr h))
  have pos := hp.factorization_pos_of_dvd hn.2.ne' hd
  have hs : sigma 1 n = 2*n := by
    rw [sigma_one_apply, (perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn]
  have good := (htwo.mul_left hc).coprime_dvd_left (hs ▸ ResidualBound.factor_divisor_sum hn.2.ne' hp)
  rw [sigma_one_apply_prime_pow hp] at good
  exact (bad.resolve_left pos.ne') good

theorem forced_prime_powers {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : 11^6 * 13^4 * 17^2 * 19^4 * 23^4 ∣ n := by
  have h11 : 11 ∣ n := forced (F := 105) (by decide) hc (OddPerfectCertificates.Cover1155.divisor ho hn hs)
  have v11 : 11^6 ∣ n := valuation_lower hn (by decide) h11 hc (by decide) (by decide)
  have h13 : 13 ∣ n := forced (F := 105) (by decide) hc (OddPerfectCertificates.Cover1365.divisor ho hn hs)
  have v13 : 13^4 ∣ n := valuation_lower hn (by decide) h13 hc (by decide) (by decide)
  have h17 : 17 ∣ n := forced (F := 105) (by decide) hc (OddPerfectCertificates.Cover1785.divisor ho hn hs)
  have v17 : 17^2 ∣ n := valuation_lower hn (by decide) h17 hc (by decide) (by decide)
  have h19 : 19 ∣ n := forced (F := 105) (by decide) hc (OddPerfectCertificates.Cover1995.divisor ho hn hs)
  have v19 : 19^4 ∣ n := valuation_lower hn (by decide) h19 hc (by decide) (by decide)
  have h23 : 23 ∣ n := forced (F := 105) (by decide) hc (OddPerfectCertificates.Cover2415.divisor ho hn hs)
  have v23 : 23^4 ∣ n := valuation_lower hn (by decide) h23 hc (by decide) (by decide)
  have product13 := (by decide : Nat.Coprime (11^6) (13^4)).mul_dvd_of_dvd_of_dvd v11 v13
  have product17 := (by decide : Nat.Coprime (11^6 * 13^4) (17^2)).mul_dvd_of_dvd_of_dvd product13 v17
  have product19 := (by decide : Nat.Coprime (11^6 * 13^4 * 17^2) (19^4)).mul_dvd_of_dvd_of_dvd product17 v19
  have product23 := (by decide : Nat.Coprime (11^6 * 13^4 * 17^2 * 19^4) (23^4)).mul_dvd_of_dvd_of_dvd product19 v23
  exact product23

end OddPerfectForcedPrimes

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1.H3 :=
  fun _ => OddPerfectForcedPrimes.forced_prime_powers
