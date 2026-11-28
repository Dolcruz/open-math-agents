import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! An integer abundancy estimate and divisor-sum propagation exclude exponent
cases for five forced prime divisors. In each two-prime step, the geometric
sum at the first prime forces the second. The coprime contributions of the
two distinct divisor sums are accounted for in a single product. -/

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
    (c gain extra : ℕ → ℕ)
    (h : ∀ p ∈ n.primeFactors, c p ∣ sigma 1 (p^n.factorization p) ∧
      (c p).Coprime E ∧ 2^(gain p) ≤ (c p)^31)
    (he : ∀ p ∈ n.primeFactors, extra p = 1 ∨ (c p = 1 ∧ extra p ∣ sigma 1 (p^n.factorization p) ∧ (extra p).Coprime E)) :
    2^(∑ p ∈ n.primeFactors, gain p) * (∏ p ∈ n.primeFactors, extra p)^31 ≤ (∏ p ∈ n.primeFactors, outside n E p)^31 := by
  have hd := residual_divides hn htwo hs (fun p => c p * extra p) (by
    intro p hp
    rcases he p hp with hx | ⟨hc,hd,hcop⟩
    · simpa only [hx,mul_one] using And.intro (h p hp).1 (h p hp).2.1
    · simpa only [hc,one_mul] using And.intro hd hcop)
  have hpos : 0 < ∏ p ∈ n.primeFactors, outside n E p := by
    apply Finset.prod_pos
    intro p hp
    have hpp := (Nat.prime_of_mem_primeFactors hp).pos
    unfold outside
    split_ifs <;> positivity
  have base : 2^(∑ p ∈ n.primeFactors, gain p) ≤ (∏ p ∈ n.primeFactors, c p)^31 := by
    calc
      _ = ∏ p ∈ n.primeFactors, 2^(gain p) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ p ∈ n.primeFactors, (c p)^31 := Finset.prod_le_prod' (fun p hp => (h p hp).2.2)
      _ = (∏ p ∈ n.primeFactors, c p)^31 := Finset.prod_pow _ _ _
  calc
    _ ≤ (∏ p ∈ n.primeFactors, c p)^31 * (∏ p ∈ n.primeFactors, extra p)^31 :=
      Nat.mul_le_mul_right _ base
    _ = (∏ p ∈ n.primeFactors, c p * extra p)^31 := by rw [Finset.prod_mul_distrib, mul_pow]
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

theorem combine {n E k mult : ℕ} (hn : n ≠ 0) (w charge refund gain part : ℕ → ℕ)
    (balanced : ∑ p ∈ n.primeFactors, charge p ≤ ∑ p ∈ n.primeFactors, refund p)
    (paid : 2^(∑ p ∈ n.primeFactors, gain p) * mult ≤ (∏ p ∈ n.primeFactors, outside n E p)^31)
    (localBound : ∀ p ∈ n.primeFactors,
      (2^(refund p)*(outside n E p)^31)*p^(32*k) ≤
        (2^(w p+charge p+gain p)*(part p)^32)*(p-1)^(32*k)) :
    mult * (sigma 1 n)^(32*k) ≤ 2^(∑ p ∈ n.primeFactors, w p)*(∏ p ∈ n.primeFactors, part p)^32*n^(32*k) := by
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
    _ = (2^(∑ p ∈ n.primeFactors, charge p) * (2^(∑ p ∈ n.primeFactors, gain p) * mult)) *
        (sigma 1 n)^(32*k) := by dsimp [scale]; ac_rfl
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
        (p^min (n.factorization p) (row t p).threshold)^32 * (p-1)^(32*k) ∧
      valid (selected (row t p) (n.factorization p)) (sigma 1 (p^n.factorization p)) E := by
  by_cases hkey : p ∈ keys t
  · have hr := List.all_eq_true.mp rows p hkey
    simp only [rowOK, Bool.and_eq_true] at hr
    by_cases hth : (row t p).threshold ≤ n.factorization p
    · rw [Nat.min_eq_right hth]
      exact ⟨upgrade hp (fits_sound hp hr.1) (by omega) le_rfl, by
        simpa only [selected, if_neg (not_lt.mpr hth)] using valid_trivial _ _⟩
    rw [Nat.min_eq_left (Nat.le_of_lt (not_le.mp hth))]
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
      rw [show min (n.factorization p) (row t p).threshold = 1 by
        rw [missing hkey]; exact Nat.min_eq_right he]
      exact upgrade hp hlow (by omega) le_rfl
    · have ht' : ¬ n.factorization p < 1 := by omega
      simpa [missing hkey, selected, emptyRow, ht'] using valid_trivial (sigma 1 (p^n.factorization p)) E

def retained (t : Table) (E n p : ℕ) :=
  if p ∣ E then min (n.factorization p) (row t p).threshold else n.factorization p

def core (t : Table) (E n : ℕ) := ∏ p ∈ n.primeFactors, p^retained t E n p

lemma core_le {t : Table} {E n : ℕ} (hn : n ≠ 0) : core t E n ≤ n := by
  unfold core
  refine le_trans ?_ (Nat.prod_factorization_pow_eq_self hn).le
  exact Finset.prod_le_prod' fun p hp => Nat.pow_le_pow_right
    (Nat.prime_of_mem_primeFactors hp).pos (by unfold retained; split <;> simp)

theorem core_energy {t : Table} {known : ℕ → Bool} {F k A T W B E C n : ℕ}
    (primes : ∀ q, known q = true → Nat.Prime q) (hodd : Nat.Coprime 2 F)
    (hT : 2 ≤ T) (htail : T^k ≤ T*(T-1)^k)
    (cover : (List.range T).all (smallOK t F) = true)
    (rows : (keys t).all (rowOK t known F k A C) = true) (hC : C.Coprime E)
    (hB : 2 ≤ B) (bigTail : B^(32*k) ≤ B^2*(B-1)^(32*k)) (specialTail : B ≤ 2^A)
    (smallDiv : ∀ p, 0 < p → p ≤ B → p ∣ E) (keyDiv : ∀ p ∈ keys t, p ∣ E)
    (budget : ((keys t).map (weight t)).sum = W)
    (ho : Odd n) (hn : n.Perfect) (hc : n.Coprime F) (extra : ℕ → ℕ)
    (allow : ∀ p ∈ n.primeFactors, extra p = 1 ∨ ((selected (row t p) (n.factorization p)).part = 1 ∧
      extra p ∣ sigma 1 (p^n.factorization p) ∧ (extra p).Coprime E)) :
    (∏ p ∈ n.primeFactors, extra p)^31 * 2^(32*k) ≤ 2^(W+A) * (core t E n)^32 := by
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
    (fun p => (data p).part) (fun p => (data p).gain) extra (fun p hm => (hcomp p hm).2) allow
  have hall := OddPerfectResidual.combine (E := E) (k := k) hn0
    (fun p => weight t p + bonus p) (PrimeFlow.charge n.primeFactors (incoming t))
    (refund t) (fun p => (data p).gain) (fun p => p^retained t E n p) (PrimeFlow.balanced _ _) paid (by
      intro p hm
      by_cases hd : p ∣ E
      · simpa only [retained, OddPerfectResidual.outside, if_pos hd, one_pow, mul_one] using
          (hcomp p hm).1
      · have hp := Nat.prime_of_mem_primeFactors hm
        have hkey : p ∉ keys t := fun h => hd (keyDiv p h)
        have hz : refund t p = 0 := by simp [refund, incoming, missing hkey, emptyRow]
        have hlarge : B ≤ p := by
          by_contra! h
          exact hd (smallDiv p hp.pos h.le)
        simp only [retained, OddPerfectResidual.outside, if_neg hd, hz, pow_zero, one_mul]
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
  rw [← Nat.mul_assoc] at hall
  have hle := Nat.le_of_mul_le_mul_right hall (pow_pos hn.2 _)
  exact hle.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hweights))


def strip (E : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, s => if s.Coprime E then s else strip E f (s / s.gcd E)

lemma strip_spec (E f s : ℕ) : strip E f s ∣ s ∧ (strip E f s).Coprime E := by
  induction f generalizing s with
  | zero => simp [strip]
  | succ f ih =>
    simp only [strip]
    split_ifs with h
    · exact ⟨dvd_refl _, h⟩
    · obtain ⟨hd,hc⟩ := ih (s / s.gcd E)
      exact ⟨hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left s E)), hc⟩

def geomFast (p e : ℕ) := (npowBinRec (e+1) p - 1) / (p-1)

lemma geomFast_eq {p : ℕ} (hp : p.Prime) (e : ℕ) : geomFast p e = sigma 1 (p^e) := by
  rw [geomFast, binpow, sigma_one_apply_prime_pow hp, ← geom_sum_mul_of_one_le hp.one_le]
  exact Nat.mul_div_cancel _ (by have := hp.two_le; omega)

def extraFactor (E p t e : ℕ) :=
  if e < t then 1 else strip E (e+1) (geomFast p e)

lemma extra_spec {E p t e : ℕ} (hp : p.Prime) :
    extraFactor E p t e ∣ sigma 1 (p^e) ∧ (extraFactor E p t e).Coprime E := by
  unfold extraFactor
  split_ifs
  · simp
  · rw [← geomFast_eq hp]
    exact strip_spec ..

lemma split_component {t : Table} {E n p : ℕ} (hn : n ≠ 0) (hm : p ∈ n.primeFactors)
    (hd : p ∣ E) : core t E n * p^(n.factorization p - (row t p).threshold) ≤ n := by
  let loss (q : ℕ) := q^(n.factorization q - retained t E n q)
  have eq : core t E n * (∏ q ∈ n.primeFactors, loss q) = n := by
    unfold core
    rw [← Finset.prod_mul_distrib]
    refine Eq.trans ?_ (Nat.prod_factorization_pow_eq_self hn)
    apply Finset.prod_congr rfl
    intro q _
    change q^retained t E n q * q^(n.factorization q - retained t E n q) = q^n.factorization q
    rw [←pow_add, Nat.add_sub_of_le]
    unfold retained
    split <;> simp
  have pos : 0 < ∏ q ∈ n.primeFactors, loss q := Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
  have h := Nat.le_of_dvd pos (Finset.dvd_prod_of_mem loss hm)
  have he : loss p = p^(n.factorization p - (row t p).threshold) := by
    simp only [loss,retained,if_pos hd]
    congr 1
    omega
  rw [he] at h
  exact (Nat.mul_le_mul_left _ h).trans_eq eq

def grant (E p t e q : ℕ) : ℕ := if p = q then extraFactor E p t e else 1

lemma grant_ok {t : Table} {E n p : ℕ} (hp : p.Prime) (q : ℕ) (_ : q ∈ n.primeFactors) :
    grant E p (row t p).threshold (n.factorization p) q = 1 ∨
    ((selected (row t q) (n.factorization q)).part = 1 ∧
      grant E p (row t p).threshold (n.factorization p) q ∣ sigma 1 (q^n.factorization q) ∧
      (grant E p (row t p).threshold (n.factorization p) q).Coprime E) := by
  by_cases he : p=q
  · subst q
    simp only [grant,if_true]
    by_cases h : n.factorization p < (row t p).threshold
    · exact Or.inl (by simp [extraFactor,h])
    · exact Or.inr ⟨by simp [selected,h,trivialCase], extra_spec hp⟩
  · exact Or.inl (by simp [grant,he])

def allowance : ℕ := npowBinRec 48000 10 / npowBinRec 131696 2

lemma cancel_energy {r c x n h d b : ℕ} (hd : 0 < d) (hb : 0 < b)
    (paid : c^31*h ≤ b*x^32) (split : x*r ≤ n) (eq : h = d*b) :
    r^32*c^31 ≤ n^32/d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  apply Nat.le_of_mul_le_mul_right (c := b) _ hb
  calc
    _ = (c^31 * h) * r^32 := by rw [eq]; ac_rfl
    _ ≤ (b*x^32)*r^32 := Nat.mul_le_mul_right _ paid
    _ = (x*r)^32*b := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left split 32)

lemma valuation_cost {t : Table} {E n p : ℕ} (hn : n ≠ 0) (hm : p ∈ n.primeFactors)
    (hd : p ∣ E) (hs : n ≤ 10^1500)
    (paid : (∏ q ∈ n.primeFactors, grant E p (row t p).threshold (n.factorization p) q)^31 *
      2^(32*15000) ≤ 2^(343684+4620)*(core t E n)^32) :
    let e := n.factorization p
    let v := (row t p).threshold
    (p^(e-v))^32 * (extraFactor E p v e)^31 ≤ allowance := by
  dsimp only
  let r := p^(n.factorization p - (row t p).threshold)
  let c := extraFactor E p (row t p).threshold (n.factorization p)
  have hx : (∏ q ∈ n.primeFactors, grant E p (row t p).threshold (n.factorization p) q) = c := by
    simp [grant,hm,c]
  rw [hx] at paid
  have split : core t E n * r ≤ n := split_component hn hm hd
  have h2 : (2:ℕ)^(32*15000) = 2^131696 * 2^(343684+4620) := by rw [←pow_add]
  have hal : allowance = ((10:ℕ)^1500)^32 / 2^131696 := by
    unfold allowance
    rw [binpow, binpow, ← pow_mul]
  rw [hal]
  change r^32*c^31 ≤ ((10:ℕ)^1500)^32 / 2^131696
  apply cancel_energy (x := core t E n) (h := (2:ℕ)^(32*15000)) (b := (2:ℕ)^(343684+4620))
  · exact pow_pos (by decide : 0 < 2) _
  · exact pow_pos (by decide : 0 < 2) _
  · exact paid
  · exact split.trans hs
  · exact h2

def excludedExponent (E p v e : ℕ) : Bool :=
  let s := geomFast p e
  if ¬ s.Coprime 105 ∨ 4 ∣ s then true else
    decide (allowance < (npowBinRec (e-v) p)^32 * (extraFactor E p v e)^31)

lemma exponent_upper {E n p v top bound : ℕ} (hn : n.Perfect) (ho : Odd n) (hc : n.Coprime 105)
    (hp : p.Prime)
    (cost : (p^(n.factorization p-v))^32 * (extraFactor E p v (n.factorization p))^31 ≤ allowance)
    (rough : allowance < (npowBinRec (top+1-v) p)^32)
    (check : (List.range (top-bound)).all (fun i => excludedExponent E p v (bound+1+i)) = true) :
    n.factorization p ≤ bound := by
  let e := n.factorization p
  have positive : 0 < extraFactor E p v e :=
    Nat.pos_of_dvd_of_pos (extra_spec hp).1 (by
      rw [sigma_one_apply_prime_pow hp]
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ e), by simp⟩)
  have upper : e ≤ top := by
    by_contra! large
    rw [binpow] at rough
    have h := Nat.pow_le_pow_right hp.pos (Nat.sub_le_sub_right large v)
    exact (not_lt_of_ge cost) (rough.trans_le ((Nat.pow_le_pow_left h 32).trans
      (Nat.le_mul_of_pos_right _ (pow_pos positive _))))
  by_contra! high
  have hi : e - (bound+1) < top-bound := by dsimp [e] at *; omega
  have test := List.all_eq_true.mp check _ (List.mem_range.mpr hi)
  have eq : bound+1+(e-(bound+1))=e := by dsimp [e] at *; omega
  rw [eq] at test
  have hs : sigma 1 n = 2*n := by
    rw [sigma_one_apply, (perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn]
  have hd : geomFast p e ∣ 2*n := hs ▸ (geomFast_eq hp e ▸ factor_divisor_sum hn.2.ne' hp)
  have hcop := ((by decide : Nat.Coprime 2 105).mul_left hc).coprime_dvd_left hd
  have h4 : ¬4 ∣ geomFast p e := by
    intro h
    have := h.trans hd
    obtain ⟨a,ha⟩ := ho
    omega
  simp only [excludedExponent, not_or_intro (not_not.mpr hcop) h4, if_false, decide_eq_true_eq, binpow] at test
  exact (not_lt_of_ge cost) test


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
  ⟨4289, 3, [2, 2, 2, 2, 2, 2, 67]⟩,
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
  ⟨11721217, 11, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13, 587]⟩,
  ⟨16599041, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 1621]⟩,
  ⟨25148801, 7, [2, 2, 2, 2, 2, 2, 2, 5, 5, 29, 271]⟩,
  ⟨49103233, 5, [2, 2, 2, 2, 2, 2, 2, 3, 127873]⟩,
  ⟨128674369, 7, [2, 2, 2, 2, 2, 2, 3, 3, 127, 1759]⟩,
  ⟨262209281, 3, [2, 2, 2, 2, 2, 2, 2, 2, 5, 127, 1613]⟩,
  ⟨341086337, 3, [2, 2, 2, 2, 2, 2, 2, 241, 11057]⟩,
  ⟨16912503169, 17, [2, 2, 2, 2, 2, 2, 2, 3, 11, 811, 4937]⟩,
  ⟨52753304641, 19, [2, 2, 2, 2, 2, 2, 3, 5, 89, 479, 1289]⟩,
  ⟨96029818817, 3, [2, 2, 2, 2, 2, 2, 1873, 801103]⟩,
  ⟨148309437889, 11, [2, 2, 2, 2, 2, 2, 3, 3, 3, 85827221]⟩,
  ⟨197766983233, 10, [2, 2, 2, 2, 2, 2, 3, 3, 7, 13, 3773027]⟩,
  ⟨880374069121, 11, [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 23, 31, 37, 191]⟩,
  ⟨4296301150081, 7, [2, 2, 2, 2, 2, 2, 2, 3, 5, 29, 31, 113, 22027]⟩,
  ⟨7102702701313, 5, [2, 2, 2, 2, 2, 2, 2, 2, 3, 8423, 1097983]⟩,
  ⟨11681692691969, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 1755062003]⟩,
  ⟨24674378796673, 5, [2, 2, 2, 2, 2, 2, 2, 3, 11, 41, 977, 145829]⟩,
  ⟨142307322503233, 5, [2, 2, 2, 2, 2, 2, 3, 353, 43133, 48679]⟩,
  ⟨1132454163544897, 5, [2, 2, 2, 2, 2, 2, 3, 109, 373, 4549, 31891]⟩,
  ⟨1651113709150307137, 5, [2, 2, 2, 2, 2, 2, 3, 7, 17, 73, 103, 157, 199, 283, 1087]⟩,
  ⟨381890583129299203178561, 3, [2, 2, 2, 2, 2, 2, 5, 11, 58193, 39626941, 47047331]⟩,
  ⟨751670559138758105956097, 3, [2, 2, 2, 2, 2, 2, 2, 2, 13, 17, 31, 37, 409, 1129, 25085030513]⟩,
  ⟨19369349555573971915591022666834837417546889857, 3, [2, 2, 2, 2, 2, 2, 2, 23, 127, 20681, 383791, 136447203773, 47834644354838156839]⟩]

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
  ⟨17539, 3, [2, 3, 37, 79]⟩,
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
  ⟨3195331, 2, [2, 3, 5, 43, 2477]⟩,
  ⟨3482179, 7, [2, 3, 7, 17, 4877]⟩,
  ⟨5874179, 2, [2, 61, 89, 541]⟩,
  ⟨21472771, 13, [2, 3, 5, 11, 31, 2099]⟩,
  ⟨45869891, 2, [2, 5, 11, 11, 167, 227]⟩,
  ⟨58735811, 6, [2, 5, 7, 7, 119869]⟩,
  ⟨74127491, 6, [2, 5, 1409, 5261]⟩,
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
  ⟨62808687065057200355608963, 2, [2, 3, 13, 13, 29, 9283, 230088764338664069]⟩,
  ⟨5451909197716512648567801549394409749475252856973123, 2, [2, 3, 3, 3, 3, 7, 11, 31, 53, 131, 409, 919, 2011, 3851, 5581, 5791, 353351281, 61085389725361]⟩]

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
  ⟨26437, 5, [2, 2, 3, 2203]⟩,
  ⟨60293, 2, [2, 2, 15073]⟩,
  ⟨70853, 2, [2, 2, 17713]⟩,
  ⟨117701, 2, [2, 2, 5, 5, 11, 107]⟩,
  ⟨148933, 6, [2, 2, 3, 3, 3, 7, 197]⟩,
  ⟨1198661, 2, [2, 2, 5, 73, 821]⟩,
  ⟨1353733, 5, [2, 2, 3, 97, 1163]⟩,
  ⟨1809349, 2, [2, 2, 3, 150779]⟩,
  ⟨2479237, 2, [2, 2, 3, 206603]⟩,
  ⟨3852677, 3, [2, 2, 17, 53, 1069]⟩,
  ⟨5535749, 2, [2, 2, 1383937]⟩,
  ⟨43435141, 2, [2, 2, 3, 5, 7, 19, 5443]⟩,
  ⟨65946053, 2, [2, 2, 31, 531823]⟩,
  ⟨89913157, 6, [2, 2, 3, 149, 50287]⟩,
  ⟨196412933, 2, [2, 2, 49103233]⟩,
  ⟨203773061, 10, [2, 2, 5, 37, 509, 541]⟩,
  ⟨363858181, 6, [2, 2, 3, 5, 7, 866329]⟩,
  ⟨1394714501, 2, [2, 2, 5, 5, 5, 97, 149, 193]⟩,
  ⟨2913546949, 10, [2, 2, 3, 13, 18676583]⟩,
  ⟨606251881349, 2, [2, 2, 181, 17539, 47743]⟩,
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
  ⟨17351, 11, [2, 5, 5, 347]⟩,
  ⟨20359, 11, [2, 3, 3, 3, 13, 29]⟩,
  ⟨24967, 3, [2, 3, 3, 19, 73]⟩,
  ⟨27847, 6, [2, 3, 3, 7, 13, 17]⟩,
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
  ⟨228025037356421836807, 5, [2, 3, 3, 11, 6317, 12073, 15100497917]⟩,
  ⟨1484520425576434196455942238665054573307722183, 5, [2, 3, 19, 23, 113, 617, 555085255645420259, 14629523839100351479]⟩]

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
  ⟨2633, 3, [2, 2, 2, 7, 47]⟩,
  ⟨2953, 13, [2, 2, 2, 3, 3, 41]⟩,
  ⟨4937, 3, [2, 2, 2, 617]⟩,
  ⟨5449, 7, [2, 2, 2, 3, 227]⟩,
  ⟨5897, 3, [2, 2, 2, 11, 67]⟩,
  ⟨14281, 19, [2, 2, 2, 3, 5, 7, 17]⟩,
  ⟨20233, 5, [2, 2, 2, 3, 3, 281]⟩,
  ⟨20681, 3, [2, 2, 2, 5, 11, 47]⟩,
  ⟨23753, 3, [2, 2, 2, 2969]⟩,
  ⟨35401, 13, [2, 2, 2, 3, 5, 5, 59]⟩,
  ⟨44041, 11, [2, 2, 2, 3, 5, 367]⟩,
  ⟨54601, 22, [2, 2, 2, 3, 5, 5, 7, 13]⟩,
  ⟨63113, 3, [2, 2, 2, 7, 7, 7, 23]⟩,
  ⟨92041, 7, [2, 2, 2, 3, 5, 13, 59]⟩,
  ⟨161033, 3, [2, 2, 2, 20129]⟩,
  ⟨200201, 3, [2, 2, 2, 5, 5, 7, 11, 13]⟩,
  ⟨219721, 7, [2, 2, 2, 3, 5, 1831]⟩,
  ⟨379721, 3, [2, 2, 2, 5, 11, 863]⟩,
  ⟨775241, 6, [2, 2, 2, 5, 19381]⟩,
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
  ⟨493880259161822173380849353, 3, [2, 2, 2, 103, 107, 7607, 84241453, 8741207159]⟩,
  ⟨551384202790942883219906855223948809, 3, [2, 2, 2, 19, 137, 141707, 186852477394649549344832681]⟩]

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
  ⟨2251, 7, [2, 3, 3, 5, 5, 5]⟩,
  ⟨2699, 2, [2, 19, 71]⟩,
  ⟨3019, 2, [2, 3, 503]⟩,
  ⟨3083, 2, [2, 23, 67]⟩,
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
  ⟨141707, 2, [2, 70853]⟩,
  ⟨145931, 2, [2, 5, 14593]⟩,
  ⟨166027, 2, [2, 3, 7, 59, 67]⟩,
  ⟨183307, 2, [2, 3, 137, 223]⟩,
  ⟨206603, 2, [2, 11, 9391]⟩,
  ⟨467531, 6, [2, 5, 7, 6679]⟩,
  ⟨735307, 5, [2, 3, 11, 13, 857]⟩,
  ⟨1081291, 2, [2, 3, 5, 7, 19, 271]⟩,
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
  ⟨829281685451, 2, [2, 5, 5, 16585633709]⟩,
  ⟨1590233913227, 2, [2, 7, 113588136659]⟩,
  ⟨7232471568779, 2, [2, 3616235784389]⟩,
  ⟨99995282631947, 2, [2, 13, 17, 4639, 48767767]⟩,
  ⟨22495782660037003, 2, [2, 3, 3, 3, 37, 67, 2267, 74127491]⟩]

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
  ⟨5261, 2, [2, 2, 5, 263]⟩,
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
  ⟨4532707776990342372167053, 2, [2, 2, 3, 3, 3, 7, 11, 545058655241743911997]⟩,
  ⟨394757917639567844284135955341, 6, [2, 2, 3, 3, 3, 3, 3, 5, 17, 97, 17471, 396947, 7102702701313]⟩]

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
  ⟨801103, 3, [2, 3, 31, 59, 73]⟩,
  ⟨864079, 3, [2, 3, 144013]⟩,
  ⟨3144079, 12, [2, 3, 3, 7, 24953]⟩,
  ⟨12496591, 15, [2, 3, 3, 5, 23, 6037]⟩,
  ⟨14751887, 5, [2, 17, 137, 3167]⟩,
  ⟨55918991, 7, [2, 5, 5591899]⟩,
  ⟨947963087, 5, [2, 7, 19, 83, 42937]⟩,
  ⟨4338835663, 7, [2, 3, 7, 107, 263, 3671]⟩,
  ⟨56422630543, 3, [2, 3, 10883, 864079]⟩,
  ⟨164604945679, 3, [2, 3, 67, 151, 1193, 2273]⟩,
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
  ⟨1297, 10, [2, 2, 2, 2, 3, 3, 3, 3]⟩,
  ⟨1553, 3, [2, 2, 2, 2, 97]⟩,
  ⟨1873, 10, [2, 2, 2, 2, 3, 3, 13]⟩,
  ⟨2129, 3, [2, 2, 2, 2, 7, 19]⟩,
  ⟨2833, 5, [2, 2, 2, 2, 3, 59]⟩,
  ⟨2897, 3, [2, 2, 2, 2, 181]⟩,
  ⟨4177, 5, [2, 2, 2, 2, 3, 3, 29]⟩,
  ⟨5393, 3, [2, 2, 2, 2, 337]⟩,
  ⟨15761, 3, [2, 2, 2, 2, 5, 197]⟩,
  ⟨30097, 10, [2, 2, 2, 2, 3, 3, 11, 19]⟩,
  ⟨50513, 3, [2, 2, 2, 2, 7, 11, 41]⟩,
  ⟨58193, 3, [2, 2, 2, 2, 3637]⟩,
  ⟨123601, 17, [2, 2, 2, 2, 3, 5, 5, 103]⟩,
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
  ⟨5383867720657, 10, [2, 2, 2, 2, 3, 112163910847]⟩,
  ⟨7506586171153, 5, [2, 2, 2, 2, 3, 3, 52129070633]⟩,
  ⟨11674274614609, 7, [2, 2, 2, 2, 3, 19, 509, 25148801]⟩,
  ⟨8224356155341457, 3, [2, 2, 2, 2, 13, 5874179, 6731183]⟩,
  ⟨52198426022458982993, 3, [2, 2, 2, 2, 11, 17, 232189, 75137056459]⟩,
  ⟨846041103974872866961, 7, [2, 2, 2, 2, 3, 3, 5, 29, 37, 244841, 4472754901]⟩,
  ⟨20390887542170848365521, 31, [2, 2, 2, 2, 5, 11, 13, 199, 8956885626634417]⟩,
  ⟨4671311934866238733620817, 5, [2, 2, 2, 2, 3, 3, 23, 79, 3603619, 4954303199543]⟩,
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
  ⟨7699, 3, [2, 3, 1283]⟩,
  ⟨20051, 2, [2, 5, 5, 401]⟩,
  ⟨28499, 2, [2, 14249]⟩,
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
  ⟨396947, 2, [2, 11, 18043]⟩,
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
  ⟨128213, 2, [2, 2, 7, 19, 241]⟩,
  ⟨128341, 2, [2, 2, 3, 3, 5, 23, 31]⟩,
  ⟨211093, 14, [2, 2, 3, 7, 7, 359]⟩,
  ⟨684757, 5, [2, 2, 3, 3, 23, 827]⟩,
  ⟨1571029, 2, [2, 2, 3, 89, 1471]⟩,
  ⟨1768661, 2, [2, 2, 5, 191, 463]⟩,
  ⟨2460181, 2, [2, 2, 3, 5, 131, 313]⟩,
  ⟨7613141, 3, [2, 2, 5, 380657]⟩,
  ⟨9170197, 5, [2, 2, 3, 7, 109169]⟩,
  ⟨11229013, 2, [2, 2, 3, 3, 379, 823]⟩,
  ⟨11552213, 2, [2, 2, 7, 31, 13309]⟩,
  ⟨28792661, 2, [2, 2, 5, 13, 37, 41, 73]⟩,
  ⟨85581973, 5, [2, 2, 3, 3, 7, 479, 709]⟩,
  ⟨85827221, 2, [2, 2, 5, 17, 17, 31, 479]⟩,
  ⟨604842197, 2, [2, 2, 7, 131, 269, 613]⟩,
  ⟨2229158741, 3, [2, 2, 5, 111457937]⟩,
  ⟨4472754901, 2, [2, 2, 3, 5, 5, 373, 39971]⟩,
  ⟨43713558101, 2, [2, 2, 5, 5, 229, 457, 4177]⟩,
  ⟨145159381141, 2, [2, 2, 3, 5, 103, 617, 38069]⟩,
  ⟨169861439317, 2, [2, 2, 3, 991, 14283673]⟩,
  ⟨1208179545301, 2, [2, 2, 3, 3, 5, 5, 7, 13, 14751887]⟩,
  ⟨704888374953941, 2, [2, 2, 5, 47, 251, 563, 5306527]⟩,
  ⟨12756856829257621, 6, [2, 2, 3, 3, 5, 37, 827, 2316135391]⟩,
  ⟨3124914562747294549, 2, [2, 2, 3, 7, 11, 1171579, 2886653113]⟩,
  ⟨63371133947133537493, 5, [2, 2, 3, 11, 60307567, 7960598843]⟩,
  ⟨30674838646241970503072021, 2, [2, 2, 5, 17, 743, 3343, 111869, 324689634013]⟩,
  ⟨2674814932656234398364682705905741356866709, 2, [2, 2, 23, 107, 13879, 19577803186121350246383262634439583]⟩]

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
  ⟨4759, 3, [2, 3, 13, 61]⟩,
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
  ⟨587863, 10, [2, 3, 3, 11, 2969]⟩,
  ⟨935063, 5, [2, 467531]⟩,
  ⟨1423319, 14, [2, 13, 13, 4211]⟩,
  ⟨2922391, 17, [2, 3, 3, 5, 19, 1709]⟩,
  ⟨3365591, 23, [2, 5, 23, 14633]⟩,
  ⟨6153559, 22, [2, 3, 17, 23, 43, 61]⟩,
  ⟨11510231, 13, [2, 5, 379, 3037]⟩,
  ⟨14922967, 3, [2, 3, 31, 80231]⟩,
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
  ⟨8859813646194068340402291825431, 11, [2, 5, 17, 1699, 30674838646241970503072021]⟩,
  ⟨101773284709396412846629241478530447963663365783, 5, [2, 3, 23, 347, 5383867720657, 394757917639567844284135955341]⟩]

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
  ⟨2521, 17, [2, 2, 2, 3, 3, 5, 7]⟩,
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
  ⟨212057, 3, [2, 2, 2, 13, 2039]⟩,
  ⟨236377, 10, [2, 2, 2, 3, 3, 7, 7, 67]⟩,
  ⟨402137, 5, [2, 2, 2, 7, 43, 167]⟩,
  ⟨476249, 3, [2, 2, 2, 59, 1009]⟩,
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
  ⟨5964534318233, 3, [2, 2, 2, 7, 7, 17, 43, 79, 173, 1523]⟩,
  ⟨32147832919817717593, 22, [2, 2, 2, 3, 7, 7, 61, 223, 829, 1063, 1279, 1783]⟩,
  ⟨571124447842652766617, 3, [2, 2, 2, 7613141, 9377280150247]⟩,
  ⟨1809873235795386729241, 23, [2, 2, 2, 3, 3, 5, 7, 13, 59, 163, 1741, 3541, 931837]⟩,
  ⟨62779574892815645663533519513, 5, [2, 2, 2, 3, 3, 3, 7, 13, 17, 17, 37, 43, 109, 251, 1471, 1609, 9601, 11173]⟩,
  ⟨2096940470909067558575566985954393, 5, [2, 2, 2, 7, 673, 282666675661, 196837753163384369]⟩,
  ⟨1719123581448138027562643544243028633, 5, [2, 2, 2, 3, 3, 7, 13, 19, 79, 103, 127, 3571, 14437, 25147, 217081, 47482849]⟩]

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
  ⟨2267, 2, [2, 11, 103]⟩,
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
  ⟨80347, 2, [2, 3, 7, 1913]⟩,
  ⟨94427, 2, [2, 31, 1523]⟩,
  ⟨112859, 2, [2, 73, 773]⟩,
  ⟨148123, 2, [2, 3, 3, 3, 13, 211]⟩,
  ⟨319387, 2, [2, 3, 53231]⟩,
  ⟨412891, 3, [2, 3, 5, 13763]⟩,
  ⟨441499, 2, [2, 3, 73583]⟩,
  ⟨657947, 2, [2, 61, 5393]⟩,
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
  ⟨576601210794774030777521445754267, 2, [2, 3, 17, 1318861, 1438537, 1655981, 1799285027599]⟩,
  ⟨35717776412461579780294661897628959210459, 2, [2, 23, 61, 485334761, 26227406644768617057947074463]⟩]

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
  ⟨1801117, 2, [2, 2, 3, 3, 3, 3, 3, 17, 109]⟩,
  ⟨2197469, 2, [2, 2, 7, 13, 6037]⟩,
  ⟨11078936989, 2, [2, 2, 3, 7, 131892107]⟩,
  ⟨24903325661, 2, [2, 2, 5, 199, 397, 15761]⟩,
  ⟨96427561501, 2, [2, 2, 3, 3, 5, 5, 5, 17, 31, 73, 557]⟩,
  ⟨324689634013, 2, [2, 2, 3, 17, 18787, 84719]⟩,
  ⟨814027235869, 6, [2, 2, 3, 3, 3, 7, 7, 11, 23, 607993]⟩,
  ⟨50368674550301, 10, [2, 2, 5, 5, 7039, 71556577]⟩,
  ⟨251059142817757, 14, [2, 2, 3, 3, 3, 7, 13, 43, 251, 1471, 1609]⟩,
  ⟨29785404613009501, 19, [2, 2, 3, 3, 5, 5, 5, 7, 7, 13, 6379, 1628917]⟩,
  ⟨109912203092239643840221, 10, [2, 2, 3, 3, 5, 7, 7, 7, 19, 127, 199, 523, 29989, 236377]⟩,
  ⟨811141785630879065603160541, 17, [2, 2, 3, 5, 36541, 889453, 5336717, 77941349]⟩,
  ⟨40957844886377442763169709027626155549, 2, [2, 2, 3, 3, 23, 29, 3559, 829281685451, 577934605760319281]⟩,
  ⟨21169179259842295601898786882680246643293, 2, [2, 2, 23, 341086337, 164604945679, 4098349488691663087]⟩]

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
  ⟨5791, 6, [2, 3, 5, 193]⟩,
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
  ⟨2709023, 5, [2, 101, 13411]⟩,
  ⟨2993311, 15, [2, 3, 3, 5, 79, 421]⟩,
  ⟨5306527, 5, [2, 3, 3, 3, 98269]⟩,
  ⟨8576671, 3, [2, 3, 5, 17, 67, 251]⟩,
  ⟨8990239, 3, [2, 3, 151, 9923]⟩,
  ⟨43580447, 7, [2, 7, 13, 23, 29, 359]⟩,
  ⟨44236319, 7, [2, 7, 7, 31, 14561]⟩,
  ⟨2316135391, 3, [2, 3, 5, 77204513]⟩,
  ⟨19481464031, 7, [2, 5, 7, 6287, 44267]⟩,
  ⟨21570026591, 7, [2, 5, 7, 401, 768437]⟩,
  ⟨13625956967612438879, 17, [2, 11, 13, 94951, 319387, 1571029]⟩,
  ⟨434995922491317607327, 5, [2, 3, 977, 3011, 14947, 37379, 44111]⟩,
  ⟨26227406644768617057947074463, 5, [2, 79, 257, 6271, 1515109, 4555429, 14922967]⟩,
  ⟨19577803186121350246383262634439583, 3, [2, 3, 53, 28499, 96029818817, 22495782660037003]⟩,
  ⟨43713986862401934971169718340891095138399, 7, [2, 3, 3, 7, 13, 19, 31, 37, 79, 139, 181, 1051, 24967, 61291, 12687679, 30194029]⟩]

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
  ⟨3041, 3, [2, 2, 2, 2, 2, 5, 19]⟩,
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
  ⟨22817, 3, [2, 2, 2, 2, 2, 23, 31]⟩,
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
  ⟨47482849, 11, [2, 2, 2, 2, 2, 3, 3, 3, 3, 7, 2617]⟩,
  ⟨71556577, 17, [2, 2, 2, 2, 2, 3, 7, 13, 8191]⟩,
  ⟨77204513, 3, [2, 2, 2, 2, 2, 7, 11, 31333]⟩,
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
  ⟨8170509011431363408568150369, 6, [2, 2, 2, 2, 2, 13, 31, 4759, 126323, 11721217, 89913157]⟩,
  ⟨298001434996696772340986314384801, 11, [2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 17, 107, 229, 3137, 4201, 15601, 161093043169]⟩,
  ⟨568972471024107865287021434301977158534824481, 26, [2, 2, 2, 2, 2, 3, 5, 7, 7, 11, 19, 31, 41, 331, 2521, 17351, 21821, 327412201, 880374069121]⟩]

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
  ⟨13411, 2, [2, 3, 3, 5, 149]⟩,
  ⟨14947, 2, [2, 3, 47, 53]⟩,
  ⟨15971, 2, [2, 5, 1597]⟩,
  ⟨18787, 2, [2, 3, 31, 101]⟩,
  ⟨32099, 2, [2, 11, 1459]⟩,
  ⟨39971, 2, [2, 5, 7, 571]⟩,
  ⟨42019, 2, [2, 3, 47, 149]⟩,
  ⟨101027, 2, [2, 50513]⟩,
  ⟨171043, 2, [2, 3, 29, 983]⟩,
  ⟨196771, 2, [2, 3, 5, 7, 937]⟩,
  ⟨246947, 2, [2, 7, 31, 569]⟩,
  ⟨1084451, 2, [2, 5, 5, 23, 23, 41]⟩,
  ⟨1275683, 2, [2, 637841]⟩,
  ⟨2513123, 2, [2, 661, 1901]⟩,
  ⟨3603619, 2, [2, 3, 3, 200201]⟩,
  ⟨3773027, 2, [2, 1886513]⟩,
  ⟨6855971, 2, [2, 5, 11, 62327]⟩,
  ⟨20241187, 2, [2, 3, 7, 17, 28349]⟩,
  ⟨21302947, 23, [2, 3, 3, 3, 7, 7, 83, 97]⟩,
  ⟨47047331, 2, [2, 5, 11, 17, 139, 181]⟩,
  ⟨47691619, 3, [2, 3, 13, 137, 4463]⟩,
  ⟨86123299, 2, [2, 3, 109, 131687]⟩,
  ⟨326876707, 3, [2, 3, 3, 13, 1396909]⟩,
  ⟨5089956643, 7, [2, 3, 3, 157, 1801117]⟩,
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
  ⟨1061, 2, [2, 2, 5, 53]⟩,
  ⟨1381, 2, [2, 2, 3, 5, 23]⟩,
  ⟨8933, 2, [2, 2, 7, 11, 29]⟩,
  ⟨11173, 5, [2, 2, 3, 7, 7, 19]⟩,
  ⟨11813, 2, [2, 2, 2953]⟩,
  ⟨13093, 6, [2, 2, 3, 1091]⟩,
  ⟨14437, 5, [2, 2, 3, 3, 401]⟩,
  ⟨19301, 2, [2, 2, 5, 5, 193]⟩,
  ⟨29989, 2, [2, 2, 3, 3, 7, 7, 17]⟩,
  ⟨31333, 5, [2, 2, 3, 7, 373]⟩,
  ⟨88741, 2, [2, 2, 3, 3, 5, 17, 29]⟩,
  ⟨145829, 2, [2, 2, 36457]⟩,
  ⟨189733, 2, [2, 2, 3, 97, 163]⟩,
  ⟨1515109, 2, [2, 2, 3, 7, 17, 1061]⟩,
  ⟨1664101, 11, [2, 2, 3, 3, 5, 5, 43, 43]⟩,
  ⟨2426789, 2, [2, 2, 7, 13, 59, 113]⟩,
  ⟨4555429, 2, [2, 2, 3, 41, 47, 197]⟩,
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
  ⟨2664128404134007786366568953129253, 2, [2, 2, 19, 113, 4349, 19319, 516349, 7150653381392141]⟩,
  ⟨243270318891483838103593381595151809701, 6, [2, 2, 3, 5, 5, 7, 7, 7, 11, 19, 31, 61, 127, 151, 211, 271, 911, 2251, 1081291, 2460181]⟩]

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
  ⟨3559, 3, [2, 3, 593]⟩,
  ⟨4967, 5, [2, 13, 191]⟩,
  ⟨5351, 11, [2, 5, 5, 107]⟩,
  ⟨5479, 3, [2, 3, 11, 83]⟩,
  ⟨6823, 3, [2, 3, 3, 379]⟩,
  ⟨8423, 5, [2, 4211]⟩,
  ⟨9319, 3, [2, 3, 1553]⟩,
  ⟨9511, 3, [2, 3, 5, 317]⟩,
  ⟨12583, 5, [2, 3, 3, 3, 233]⟩,
  ⟨20903, 5, [2, 7, 1493]⟩,
  ⟨26407, 5, [2, 3, 3, 3, 3, 163]⟩,
  ⟨47527, 3, [2, 3, 89, 89]⟩,
  ⟨48679, 3, [2, 3, 7, 19, 61]⟩,
  ⟨80231, 7, [2, 5, 71, 113]⟩,
  ⟨93607, 3, [2, 3, 15601]⟩,
  ⟨94951, 6, [2, 3, 3, 5, 5, 211]⟩,
  ⟨126311, 23, [2, 5, 17, 743]⟩,
  ⟨126631, 6, [2, 3, 3, 3, 5, 7, 67]⟩,
  ⟨131687, 5, [2, 65843]⟩,
  ⟨148199, 7, [2, 74099]⟩,
  ⟨391399, 6, [2, 3, 7, 9319]⟩,
  ⟨574183, 3, [2, 3, 3, 3, 7, 7, 7, 31]⟩,
  ⟨1395943, 3, [2, 3, 197, 1181]⟩,
  ⟨18676583, 5, [2, 19, 491489]⟩,
  ⟨996625831, 12, [2, 3, 5, 139, 199, 1201]⟩,
  ⟨1168715047, 3, [2, 3, 409, 476249]⟩,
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
  ⟨4969, 11, [2, 2, 2, 3, 3, 3, 23]⟩,
  ⟨6121, 7, [2, 2, 2, 3, 3, 5, 17]⟩,
  ⟨9833, 3, [2, 2, 2, 1229]⟩,
  ⟨12073, 7, [2, 2, 2, 3, 503]⟩,
  ⟨14249, 3, [2, 2, 2, 13, 137]⟩,
  ⟨14633, 3, [2, 2, 2, 31, 59]⟩,
  ⟨15401, 6, [2, 2, 2, 5, 5, 7, 11]⟩,
  ⟨19433, 3, [2, 2, 2, 7, 347]⟩,
  ⟨21929, 3, [2, 2, 2, 2741]⟩,
  ⟨36457, 5, [2, 2, 2, 3, 7, 7, 31]⟩,
  ⟨140521, 7, [2, 2, 2, 3, 5, 1171]⟩,
  ⟨151273, 5, [2, 2, 2, 3, 3, 11, 191]⟩,
  ⟨156841, 14, [2, 2, 2, 3, 5, 1307]⟩,
  ⟨244841, 3, [2, 2, 2, 5, 6121]⟩,
  ⟨301993, 5, [2, 2, 2, 3, 12583]⟩,
  ⟨527081, 3, [2, 2, 2, 5, 13177]⟩,
  ⟨1472297, 3, [2, 2, 2, 7, 61, 431]⟩,
  ⟨1821481, 11, [2, 2, 2, 3, 5, 43, 353]⟩,
  ⟨2197609, 13, [2, 2, 2, 3, 7, 103, 127]⟩,
  ⟨3500201, 3, [2, 2, 2, 5, 5, 11, 37, 43]⟩,
  ⟨9589289, 3, [2, 2, 2, 1198661]⟩,
  ⟨44285993, 3, [2, 2, 2, 5535749]⟩,
  ⟨87683177, 3, [2, 2, 2, 7, 19, 23, 3583]⟩,
  ⟨89589673, 5, [2, 2, 2, 3, 3, 3, 414767]⟩,
  ⟨136191721, 17, [2, 2, 2, 3, 5, 7, 73, 2221]⟩,
  ⟨201261481, 13, [2, 2, 2, 3, 5, 7, 239597]⟩,
  ⟨327412201, 11, [2, 2, 2, 3, 5, 5, 191, 2857]⟩,
  ⟨485334761, 3, [2, 2, 2, 5, 31, 391399]⟩,
  ⟨534027881, 3, [2, 2, 2, 5, 59, 226283]⟩,
  ⟨52129070633, 3, [2, 2, 2, 107, 7741, 7867]⟩,
  ⟨2891083442729, 3, [2, 2, 2, 13, 37, 251, 2993311]⟩,
  ⟨73467869634582697, 10, [2, 2, 2, 3, 3, 3, 3, 3, 7, 13, 211, 647, 1531, 1987]⟩,
  ⟨621268557778677032233, 5, [2, 2, 2, 3, 53, 148199, 1809349, 1821481]⟩,
  ⟨186852477394649549344832681, 6, [2, 2, 2, 5, 4671311934866238733620817]⟩]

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
  ⟨663625564212139, 2, [2, 3, 11, 79, 216509, 587863]⟩,
  ⟨579189657172292026411, 3, [2, 3, 5, 11, 23, 1553, 13367, 55219, 66571]⟩,
  ⟨303309617049998388989376043, 3, [2, 3, 7, 29, 1747, 142543030393176192727]⟩,
  ⟨607127818287731321660577427051, 3, [2, 3, 5, 5, 11, 19, 151273, 128020985937141860471]⟩,
  ⟨76245442970561142995885817173227, 2, [2, 3, 13, 23, 74415037, 571124447842652766617]⟩,
  ⟨291173513911804236660449587340421782827, 2, [2, 3, 3, 3, 7, 19, 23, 37, 73, 137, 433, 6211, 27847, 12496591, 5089956643]⟩]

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
  ⟨2477, 2, [2, 2, 619]⟩,
  ⟨2861, 2, [2, 2, 5, 11, 13]⟩,
  ⟨4013, 2, [2, 2, 17, 59]⟩,
  ⟨5101, 6, [2, 2, 3, 5, 5, 17]⟩,
  ⟨6317, 2, [2, 2, 1579]⟩,
  ⟨7789, 2, [2, 2, 3, 11, 59]⟩,
  ⟨16301, 2, [2, 2, 5, 5, 163]⟩,
  ⟨19501, 2, [2, 2, 3, 5, 5, 5, 13]⟩,
  ⟨20333, 3, [2, 2, 13, 17, 23]⟩,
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
  ⟨30194029, 2, [2, 2, 3, 3, 71, 11813]⟩,
  ⟨56277101, 2, [2, 2, 5, 5, 11, 11, 4651]⟩,
  ⟨84241453, 5, [2, 2, 3, 37, 189733]⟩,
  ⟨113229229, 10, [2, 2, 3, 7, 1347967]⟩,
  ⟨217869037, 2, [2, 2, 3, 7, 11, 235789]⟩,
  ⟨2699538733, 2, [2, 2, 3, 3, 3, 11, 17, 349, 383]⟩,
  ⟨3101072813, 2, [2, 2, 9649, 80347]⟩,
  ⟨5908670381, 2, [2, 2, 5, 139, 277, 7673]⟩,
  ⟨16585633709, 2, [2, 2, 7, 592344061]⟩,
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
  ⟨50287, 3, [2, 3, 17, 17, 29]⟩,
  ⟨53231, 23, [2, 5, 5323]⟩,
  ⟨53551, 3, [2, 3, 3, 5, 5, 7, 17]⟩,
  ⟨55663, 3, [2, 3, 9277]⟩,
  ⟨62383, 5, [2, 3, 37, 281]⟩,
  ⟨73583, 5, [2, 36791]⟩,
  ⟨82799, 13, [2, 41399]⟩,
  ⟨84719, 13, [2, 42359]⟩,
  ⟨238639, 3, [2, 3, 31, 1283]⟩,
  ⟨268207, 5, [2, 3, 44701]⟩,
  ⟨383791, 3, [2, 3, 5, 11, 1163]⟩,
  ⟨414767, 5, [2, 11, 17, 1109]⟩,
  ⟨531823, 3, [2, 3, 151, 587]⟩,
  ⟨888623, 5, [2, 7, 63473]⟩,
  ⟨6370543, 3, [2, 3, 3, 3, 117973]⟩,
  ⟨6731183, 5, [2, 3365591]⟩,
  ⟨60307567, 3, [2, 3, 11, 491, 1861]⟩,
  ⟨249561007, 3, [2, 3, 2633, 15797]⟩,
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
  ⟨3693170746409441903, 5, [2, 11, 73, 402137, 5718469541]⟩,
  ⟨4098349488691663087, 5, [2, 3, 7, 657947, 148309437889]⟩]

private def lucasPage48 : List LucasRow := [
  ]

private def lucasPage49 : List LucasRow := [
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨881, 3, [2, 2, 2, 2, 5, 11]⟩,
  ⟨1009, 11, [2, 2, 2, 2, 3, 3, 7]⟩,
  ⟨1201, 11, [2, 2, 2, 2, 3, 5, 5]⟩,
  ⟨1777, 5, [2, 2, 2, 2, 3, 37]⟩,
  ⟨2161, 23, [2, 2, 2, 2, 3, 3, 3, 5]⟩,
  ⟨2801, 3, [2, 2, 2, 2, 5, 5, 7]⟩,
  ⟨3121, 7, [2, 2, 2, 2, 3, 5, 13]⟩,
  ⟨6449, 3, [2, 2, 2, 2, 13, 31]⟩,
  ⟨6577, 5, [2, 2, 2, 2, 3, 137]⟩,
  ⟨9521, 3, [2, 2, 2, 2, 5, 7, 17]⟩,
  ⟨9649, 7, [2, 2, 2, 2, 3, 3, 67]⟩,
  ⟨10289, 3, [2, 2, 2, 2, 643]⟩,
  ⟨11057, 3, [2, 2, 2, 2, 691]⟩,
  ⟨13873, 5, [2, 2, 2, 2, 3, 17, 17]⟩,
  ⟨15601, 23, [2, 2, 2, 2, 3, 5, 5, 13]⟩,
  ⟨17393, 3, [2, 2, 2, 2, 1087]⟩,
  ⟨17713, 7, [2, 2, 2, 2, 3, 3, 3, 41]⟩,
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
  ⟨353351281, 7, [2, 2, 2, 2, 3, 5, 1472297]⟩,
  ⟨461955121, 14, [2, 2, 2, 2, 3, 5, 11, 233, 751]⟩,
  ⟨2662289521, 21, [2, 2, 2, 2, 3, 5, 11, 197, 5119]⟩,
  ⟨4802611441, 29, [2, 2, 2, 2, 3, 5, 11, 263, 6917]⟩,
  ⟨16656709681, 14, [2, 2, 2, 2, 3, 3, 5, 13, 359, 4957]⟩,
  ⟨25085030513, 3, [2, 2, 2, 2, 1229, 1275683]⟩,
  ⟨171686630257, 5, [2, 2, 2, 2, 3, 373, 9589289]⟩,
  ⟨5088070890737, 3, [2, 2, 2, 2, 31, 103, 99594247]⟩,
  ⟨61085389725361, 29, [2, 2, 2, 2, 3, 3, 3, 5, 7, 7, 11, 13, 53, 271, 281]⟩,
  ⟨230512752775793, 3, [2, 2, 2, 2, 31, 106747, 4353691]⟩,
  ⟨8956885626634417, 5, [2, 2, 2, 2, 3, 1949, 206203, 464311]⟩,
  ⟨196837753163384369, 3, [2, 2, 2, 2, 7, 37, 47499457809697]⟩,
  ⟨577934605760319281, 3, [2, 2, 2, 2, 5, 11, 167, 641, 997, 6153559]⟩,
  ⟨1750240756974145601201, 12, [2, 2, 2, 2, 5, 5, 7, 7, 7, 12756856829257621]⟩,
  ⟨141451988078598368963321713, 10, [2, 2, 2, 2, 3, 7, 13, 19, 61, 151, 877, 1093, 22651, 8522341]⟩,
  ⟨400706797255068758036954693985521, 3, [2, 2, 2, 2, 5, 11, 13, 17, 41, 97, 109, 457, 1721441, 6041730265889]⟩,
  ⟨59416196556663663338167408436938801, 7, [2, 2, 2, 2, 3, 5, 5, 17, 149, 653, 7001, 23873, 35201, 5088070890737]⟩,
  ⟨137141688616858069571325203831551601, 3, [2, 2, 2, 2, 5, 5, 17, 29, 79, 113, 157, 1297, 2688377, 142307322503233]⟩,
  ⟨1334330052880007782765169510725896497, 6, [2, 2, 2, 2, 7, 13, 17, 181, 1777, 2801, 4289, 16381, 22817, 123601, 301993]⟩]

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
  ⟨74099, 2, [2, 37049]⟩,
  ⟨102451, 3, [2, 3, 5, 5, 683]⟩,
  ⟨126323, 2, [2, 7, 7, 1289]⟩,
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
  ⟨25312793291251, 3, [2, 3, 5, 5, 5, 5, 15289, 441499]⟩,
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
  ⟨1973, 2, [2, 2, 17, 29]⟩,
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
  ⟨2039, 7, [2, 1019]⟩,
  ⟨2551, 6, [2, 3, 5, 5, 17]⟩,
  ⟨3511, 7, [2, 3, 3, 3, 5, 13]⟩,
  ⟨3767, 5, [2, 7, 269]⟩,
  ⟨6263, 5, [2, 31, 101]⟩,
  ⟨7351, 6, [2, 3, 5, 5, 7, 7]⟩,
  ⟨7607, 5, [2, 3803]⟩,
  ⟨11831, 7, [2, 5, 7, 13, 13]⟩,
  ⟨12791, 7, [2, 5, 1279]⟩,
  ⟨13367, 5, [2, 41, 163]⟩,
  ⟨13879, 6, [2, 3, 3, 3, 257]⟩,
  ⟨14071, 7, [2, 3, 5, 7, 67]⟩,
  ⟨15607, 3, [2, 3, 3, 3, 17, 17]⟩,
  ⟨17911, 3, [2, 3, 3, 5, 199]⟩,
  ⟨19319, 11, [2, 13, 743]⟩,
  ⟨36791, 17, [2, 5, 13, 283]⟩,
  ⟨41399, 7, [2, 7, 2957]⟩,
  ⟨42359, 7, [2, 21179]⟩,
  ⟨60919, 3, [2, 3, 11, 13, 71]⟩,
  ⟨62071, 7, [2, 3, 5, 2069]⟩,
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
  ⟨4954303199543, 5, [2, 775241, 3195331]⟩,
  ⟨23582627392631, 13, [2, 5, 73, 293, 1193, 92419]⟩,
  ⟨93115265278967, 5, [2, 7, 499, 1187, 11229013]⟩,
  ⟨27935336611728311, 17, [2, 5, 19, 71, 16811, 123182329]⟩,
  ⟨14629523839100351479, 6, [2, 3, 3, 11, 6329, 11674274614609]⟩,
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
  ⟨2617, 5, [2, 2, 2, 3, 109]⟩,
  ⟨3833, 3, [2, 2, 2, 479]⟩,
  ⟨5113, 19, [2, 2, 2, 3, 3, 71]⟩,
  ⟨5881, 31, [2, 2, 2, 3, 5, 7, 7]⟩,
  ⟨6329, 3, [2, 2, 2, 7, 113]⟩,
  ⟨7673, 3, [2, 2, 2, 7, 137]⟩,
  ⟨9209, 3, [2, 2, 2, 1151]⟩,
  ⟨11257, 10, [2, 2, 2, 3, 7, 67]⟩,
  ⟨13177, 5, [2, 2, 2, 3, 3, 3, 61]⟩,
  ⟨15289, 11, [2, 2, 2, 3, 7, 7, 13]⟩,
  ⟨17657, 3, [2, 2, 2, 2207]⟩,
  ⟨18041, 3, [2, 2, 2, 5, 11, 41]⟩,
  ⟨21881, 3, [2, 2, 2, 5, 547]⟩,
  ⟨24953, 3, [2, 2, 2, 3119]⟩,
  ⟨37049, 6, [2, 2, 2, 11, 421]⟩,
  ⟨42937, 5, [2, 2, 2, 3, 1789]⟩,
  ⟨70841, 3, [2, 2, 2, 5, 7, 11, 23]⟩,
  ⟨78649, 11, [2, 2, 2, 3, 29, 113]⟩,
  ⟨110969, 6, [2, 2, 2, 11, 13, 97]⟩,
  ⟨217081, 11, [2, 2, 2, 3, 3, 3, 3, 5, 67]⟩,
  ⟨222841, 13, [2, 2, 2, 3, 3, 5, 619]⟩,
  ⟨461561, 3, [2, 2, 2, 5, 11, 1049]⟩,
  ⟨607993, 20, [2, 2, 2, 3, 7, 7, 11, 47]⟩,
  ⟨704761, 19, [2, 2, 2, 3, 5, 7, 839]⟩,
  ⟨2180921, 3, [2, 2, 2, 5, 7, 7789]⟩,
  ⟨2688377, 3, [2, 2, 2, 109, 3083]⟩,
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
  ⟨1019, 2, [2, 509]⟩,
  ⟨1531, 2, [2, 3, 3, 5, 17]⟩,
  ⟨1723, 3, [2, 3, 7, 41]⟩,
  ⟨1787, 2, [2, 19, 47]⟩,
  ⟨3323, 2, [2, 11, 151]⟩,
  ⟨4091, 2, [2, 5, 409]⟩,
  ⟨4603, 2, [2, 3, 13, 59]⟩,
  ⟨7867, 3, [2, 3, 3, 19, 23]⟩,
  ⟨9403, 3, [2, 3, 1567]⟩,
  ⟨18043, 2, [2, 3, 31, 97]⟩,
  ⟨21179, 2, [2, 10589]⟩,
  ⟨22651, 3, [2, 3, 5, 5, 151]⟩,
  ⟨25147, 2, [2, 3, 3, 11, 127]⟩,
  ⟨27259, 2, [2, 3, 7, 11, 59]⟩,
  ⟨28411, 2, [2, 3, 5, 947]⟩,
  ⟨38971, 2, [2, 3, 3, 5, 433]⟩,
  ⟨100411, 2, [2, 3, 5, 3347]⟩,
  ⟨103483, 2, [2, 3, 3, 5749]⟩,
  ⟨106747, 2, [2, 3, 17791]⟩,
  ⟨149627, 2, [2, 79, 947]⟩,
  ⟨150779, 2, [2, 75389]⟩,
  ⟨179899, 2, [2, 3, 29983]⟩,
  ⟨195131, 6, [2, 5, 13, 19, 79]⟩,
  ⟨206203, 3, [2, 3, 34367]⟩,
  ⟨301627, 3, [2, 3, 3, 13, 1289]⟩,
  ⟨347579, 2, [2, 7, 11, 37, 61]⟩,
  ⟨517243, 2, [2, 3, 11, 17, 461]⟩,
  ⟨1171579, 2, [2, 3, 19, 43, 239]⟩,
  ⟨1424443, 3, [2, 3, 199, 1193]⟩,
  ⟨5885051, 2, [2, 5, 5, 117701]⟩,
  ⟨32508283, 2, [2, 3, 5418047]⟩,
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
  ⟨4228269369065659, 3, [2, 3, 3, 3, 3, 3, 7, 13873, 89589673]⟩,
  ⟨361353204962363828785531, 10, [2, 3, 5, 17, 1168715047, 606251881349]⟩]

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
  ⟨16381, 2, [2, 2, 3, 3, 5, 7, 13]⟩,
  ⟨21821, 2, [2, 2, 5, 1091]⟩,
  ⟨23549, 2, [2, 2, 7, 29, 29]⟩,
  ⟨23869, 2, [2, 2, 3, 3, 3, 13, 17]⟩,
  ⟨24061, 10, [2, 2, 3, 5, 401]⟩,
  ⟨28349, 2, [2, 2, 19, 373]⟩,
  ⟨36541, 10, [2, 2, 3, 3, 5, 7, 29]⟩,
  ⟨43133, 2, [2, 2, 41, 263]⟩,
  ⟨47933, 2, [2, 2, 23, 521]⟩,
  ⟨59581, 6, [2, 2, 3, 3, 5, 331]⟩,
  ⟨75389, 2, [2, 2, 47, 401]⟩,
  ⟨111869, 2, [2, 2, 27967]⟩,
  ⟨119869, 2, [2, 2, 3, 7, 1427]⟩,
  ⟨144061, 2, [2, 2, 3, 5, 7, 7, 7, 7]⟩,
  ⟨216509, 2, [2, 2, 113, 479]⟩,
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
  ⟨592344061, 14, [2, 2, 3, 5, 7, 11, 128213]⟩,
  ⟨935668157, 2, [2, 2, 73, 541, 5923]⟩,
  ⟨4097920381, 2, [2, 2, 3, 5, 17, 19, 19, 31, 359]⟩,
  ⟨15100497917, 2, [2, 2, 7, 31, 17396887]⟩,
  ⟨31130721917, 3, [2, 2, 7, 31, 35864887]⟩,
  ⟨39168525373, 11, [2, 2, 3, 23, 141914947]⟩,
  ⟨136447203773, 2, [2, 2, 11, 3101072813]⟩,
  ⟨232611722621, 2, [2, 2, 5, 389, 3767, 7937]⟩,
  ⟨36690070892477, 2, [2, 2, 9172517723119]⟩,
  ⟨9536078993286905341, 2, [2, 2, 3, 5, 401, 491, 20011, 40338889]⟩,
  ⟨545058655241743911997, 2, [2, 2, 3, 3, 7, 13, 166379320891863221]⟩,
  ⟨98744424573342927503113021, 2, [2, 2, 3, 3, 5, 883, 621268557778677032233]⟩,
  ⟨112954068984392784784168156157, 2, [2, 2, 13, 2803, 3571, 182509, 1189053246917359]⟩,
  ⟨4404360096179607343163757878077, 15, [2, 2, 3, 11, 13, 17, 5964534318233, 25312793291251]⟩]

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
  ⟨6271, 11, [2, 3, 5, 11, 19]⟩,
  ⟨7039, 3, [2, 3, 3, 17, 23]⟩,
  ⟨7103, 5, [2, 53, 67]⟩,
  ⟨8191, 17, [2, 3, 3, 5, 7, 13]⟩,
  ⟨10111, 12, [2, 3, 5, 337]⟩,
  ⟨10303, 3, [2, 3, 17, 101]⟩,
  ⟨15359, 11, [2, 7, 1097]⟩,
  ⟨17471, 11, [2, 5, 1747]⟩,
  ⟨17791, 3, [2, 3, 5, 593]⟩,
  ⟨23167, 3, [2, 3, 3, 3, 3, 11, 13]⟩,
  ⟨27967, 3, [2, 3, 59, 79]⟩,
  ⟨34367, 5, [2, 17183]⟩,
  ⟨39103, 5, [2, 3, 7, 7, 7, 19]⟩,
  ⟨46399, 3, [2, 3, 11, 19, 37]⟩,
  ⟨47743, 3, [2, 3, 73, 109]⟩,
  ⟨86143, 3, [2, 3, 7, 7, 293]⟩,
  ⟨103231, 3, [2, 3, 3, 5, 31, 37]⟩,
  ⟨135743, 5, [2, 67, 1013]⟩,
  ⟨320063, 5, [2, 160031]⟩,
  ⟨337279, 3, [2, 3, 67, 839]⟩,
  ⟨459007, 3, [2, 3, 113, 677]⟩,
  ⟨715903, 5, [2, 3, 11, 10847]⟩,
  ⟨1097983, 3, [2, 3, 3, 3, 20333]⟩,
  ⟨1347967, 6, [2, 3, 3, 74887]⟩,
  ⟨2039423, 5, [2, 7, 11, 17, 19, 41]⟩,
  ⟨5064511, 11, [2, 3, 5, 11, 103, 149]⟩,
  ⟨5418047, 5, [2, 2709023]⟩,
  ⟨12687679, 3, [2, 3, 3, 3, 3, 17, 17, 271]⟩,
  ⟨46753151, 7, [2, 5, 5, 935063]⟩,
  ⟨208280959, 3, [2, 3, 29, 1197017]⟩,
  ⟨875335231, 7, [2, 3, 3, 5, 7, 11, 126311]⟩,
  ⟨3117376319, 7, [2, 7, 37, 223, 26987]⟩,
  ⟨112163910847, 3, [2, 3, 13, 23167, 62071]⟩,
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

def tableSupport (t : Table) : ℕ :=
  (t.toList.map (fun page => (page.map (fun entry =>
    (entry.2.cases.map (fun c => c.2.part)).prod)).prod)).prod

def checkInterval (c B a : ℕ) : ℕ → Bool
  | 0 => decide (B < a ∨ a ∣ c)
  | k+1 => checkInterval c B a k && checkInterval c B (a+2^k) k

lemma checkInterval_sound {c B a p : ℕ} (k : ℕ) (test : checkInterval c B a k = true)
    (lo : a ≤ p) (hi : p < a+2^k) (small : p ≤ B) : p ∣ c := by
  induction k generalizing a with
  | zero =>
    have eq : a=p := by rw [pow_zero] at hi; omega
    subst a
    exact (of_decide_eq_true test).resolve_left (Nat.not_lt_of_ge small)
  | succ k ih =>
    simp only [checkInterval,Bool.and_eq_true] at test
    rw [pow_succ] at hi
    by_cases h : p < a+2^k
    · exact ih test.1 lo h
    · exact ih test.2 (by omega) (by omega)

def compact := fromLimbs [25138704853249784301944447107208996916053641387730689553909777325483978899456, 114208390249524857090495385971350337058883444910354917499635369592751695379101, 92624953969236591000443361434098781684827460612063584137906109977095033473143, 95358213612958195321464664811091646949791533007923793699953423292678812047053, 73631596130401670474177664811416707090816285709453172424718432627869220963560, 11360411681228061646575288024937690301997681382832752957619336431550885977965, 80018428214223472044186216253735660145549512377885497379443642816154297792610, 78819895082399061965622531606430059895686985117847665310013207686997890891621, 42280083566684065874431419088640691123612920538017583953994476172433272217902, 104208134364757618073905465142907981562511604721612474276118147639654161557858, 12055216535408728789857978015971793375860039862723942013640153845966533975183, 66204994658948772909584542770801129887750468884677067462229301322077448486369, 93945530153836916070743608271755737403927550456972380084287750036038434320188, 30957252361684730676599658665675832040566080626858743680249976995870635446074, 82911158118322525363012856067534402929848677891313151862943540254926805104427, 18715681411875368823499756778386767730791077916991744296009487656583690952759, 1121103030543830806072037236841867685414784196516229436389521589427184203387, 50778127154416814232763204851642864096048145566381140485972317298151812268135, 76822818665457489883444629687334380977242635365602477815507446615015227249830, 88664532627236413325375780301018190328570495528313016175087371908238555627286, 113952747696509818821933174950355672009215984069646807675703499567174745231934, 35737698230080654462708498377137447482135256976060809561537638344178116026536, 22798740721091402887699194207283876689576887924063793138043225528844451495950, 74776660040939373263059604228911613289078010769264651549715153174283156253450, 100385931630355352970403350971369465861127423685637465742197860722847279800307, 77567748650865154471354514836401695249094794155979542698984347001875010909579, 35340203667982294734608206866167359152546091632464697371225921470113755622084, 63232982648215064120284492533257056966496332871713401172851842788896628078220, 58714804866976062007220502976592904932124322422181893820757135416939349341156, 63298935601160092853913127435946706338587673839895004579985094587379439074329, 25213106695969352808849710012085473157056098945774698720915908853669090709272, 3067502319373726304186693601521886199209013971977480707199890042091412954641, 92481713139369185660981501666963617066926418783950668130358093955813269541158, 7509690250667447919921214208523167725093986523074679945643871449672710589989, 4462878149713046384840440721287222139617542216940328847583224602492723215774, 13107621147104703025416722992262210816622940418084724904837048702081345739378, 102963502637430534645496648884373405654306758634312827986773325444874947951875, 39600398364825989605563663267421346419311508697998396226552445007677683320981, 12380430021924285670927775656784313269116309481375815203456698298843891901181, 35924645320851028424191755691344241933846267278145966165856159082894980399414, 29466529117636919609997082378038682311121726983994395527168354578278779479678, 79209371076420326471900755346021776200838271439339233165602248669191568760770, 84938868284064825546044946303954689955830764315222288509762770380168587746352, 54244089083459101183209740636542542159809475058264058113675646668196357514270, 93490261897058422338549653703274673279811573670400570016322086889875478977033, 17675416267331149917696494276178655635058997971236808620890976589766307199192, 100474338058640140805382367030777586574285076542530227145235235632662519343702, 35413392182146241166535308609671917452929489894619021971279759877760093467680, 107423330670365161271091196623980638274825699858162464041224232022435553107723, 2427974700976101027382054917668162345970448601438823975544374069236123613211, 86859108162142577540904995814606459930730944722614236528860195623056071260476, 94371739089520327473712068898395945660015784731437508796170848062187419837376, 59477378192326213691752060306534092848188812371974868121472001295532100563699, 105781468081870758523887797921038408784165416095635844980438326277474371013688, 90431201679075063551482652118990083821930791806064342088385239976716354800531, 37017770883280505037429724861830745180127013377137061074987320422338918476414, 41328295922870139952732118111445718198157659745837743456782675298265376648190, 101543204504751509070255838353770787485532373762558802590852728571092729085194, 12384747928326007182390391909810475269235981624185031490810711415090078485422, 72072910733851511331083794874889624670045225874389312104384798885160746203411, 35348509248787181681164136869346711805030608484111742773883922848135334923517, 86944600776224938410397376641608720300660457602646243487331776766590414215400, 82244335555472581641802795052265822584131575293861267094698706078366069229337, 90014400924222675978652671404054274652665465425221683399510269027923995503555, 73527158378419350059610453238704205393031984232657274265839926096920968553346, 37999252479605109306172172281065120096225704664623708697563731507028216791539, 111109027454560881459548743103556002890152788843604080884106458865973268475663, 8746493970579859983561988643164624195072326897169753287170867455738762601510, 108105734078593882839500451825780463188334378957398559539479081928759753287852, 62259920260321002704426285536852920281988007069162540247463556407060034780905, 73530227429726641054429461004036824811595051376578329743199156874012513930198, 45413001005620270445339552625349152837149445429408079785403832208408441836756, 114040484352168408368341841543485548966759261692563615618470685453443559004683, 3507185962118177981421449216274526548865709699915473753550920547661784097816, 94513622970780519754733324705791229291058026909107721894644553639717984161190, 33267013798792019618220063696910749051163858296542105150190420524035758856339, 28001048783921988101624255674776819961682598408441242813224162157451609517838, 61778164304684012440677811172173891940605389977125432336886762168093277858906, 70409896590178378248597770942139524240342516102576325585527480970351566328823, 8177750363085991279985518584360127362977597569242202559442850658601299958554, 87754668442497393709580456738377805875936727851846522400174173503028159317912, 66981357528775449674483521764647124496475700281200130963261920181706843536643, 22639296534708607703736442705794088415905465812201333033779179597689207617751, 36127063613121194645148359286222716265806154841357087322512437454151918668947, 74623426285352521706638964817207548266027160114264333516020683801986572385385, 23697174551221463650333955375111736917856172693482031264377749632184872935787, 34865085532442624723045091252895854362477835710033841962337140399066381714286, 66586246901202171148821389955371376648396182872509985437898783893590501496271, 110884559282177136444744756798619972183646517709121729655426597866350457962250, 113547890785039909742767149965023922854711097102691143840873299728000070911153, 115242807692229844265486197585321149754303162659117292075211678435076547457358, 46414096833398183437649305313331187363771418990690909438898092129916256577543, 7200902514443345637382700092556664915836635495928718744887243220917176725120, 59806699094306755512327613492083050287646491940594940716450878564417615361219, 48837808661603606395381867234917535530395923569888733233918126156360897075969, 20847814246205769483384133625149537405432716685205423791486815090255671108740, 81859958925419378136955278394466833624868883403324039229044611291008606407296, 73223125464591117012525736272084296310876900071779992873380364507745064761882, 81311902883436663805527143106326467526789531321390464519286179781960692143579, 103797672477046270517301140062077157539077039386378563821804072630061187990677, 12516365361273959162959056360012606996527330757945032952170587796024701713566, 71339556974455197979774077048100400550325051927430391648968672827584716519669, 38791016739305245017539177173988173880531168677115156906958097316196625077058, 24410305716251297362681148516635220926780708555815599924970324579468356169719, 109511873508514022259637220796171533456805408723254478161801255321514225274664, 74369473329196799528336825320335400783330439960058742307346405984252829000434, 7576635425803990588269736492954872375078232530072594977843189241589876011061, 32576702026696334715598826974927954278692616541593713219940411484793998996697, 6802001192079607784818727422881876509421482600330183446363995921026605481978, 53576589804135964617369500213733639084570816781706507742536932043078664253266, 47978114610847705470471274977060784475991531913625760673558497460622561496104, 98839344757279678907481100953880934691047596489073191771915008630660172294443, 84201006357209509252789054462260537213233084482006591727152042045056901029821, 109041394253120452733364115371552748785909548753337633196271453931462337192188, 24861884123905246532346053391865626808024477730134187461754463623281165321523, 44369726427811319940183146111518029712901250783358571353822752505601349760913, 72518560037377478011889260949637569601111706146533176389508855968180280013484, 76617765423742093873188898420681482778022492131278604675235285275858821434751, 111773661833331435122496317196356111468504218667869227122359265855973334712286, 38297501585539050760903850123209230745985102759994765546279367861783069526844, 15716047801285369875550350353029123736247890466123176853262240832943158571311, 46359314216665378659053531170610497578617102556226662777301005242898915033055, 103922836823547848418936820583137581174074223311538091394583495897693091929692, 35497504742819077084522170776613622911831063422347885074255788887988874735916, 85657035740093063086434994325839294755657637036425705678807596168963606641164, 66431943534966542054350038155039634620038137689609570531656623232144043464427, 78924764323181695117727769591280308749541329283808381310132187456385936607689, 90448077360851647984192990505008685215899351821103301542379159171056388401758, 23959790549369109644749175387194170408456311677786891317928361560883274517307, 20498840481484129445626396022721037009380424433284526930280354819831351179185, 46562106023772694923318768097527637505465738240050033117944704341432493188305, 51803916632477562774356112706179603185508655311401394937417574550019488680780, 111919290879855561237582667198621114775396804743989342794595527642470033338110, 73616068954712983544367813170589604443433593065997352406831827824986226124605, 56262151140481216654157108645]

private theorem checked_compact : checkInterval compact 23815 1 15 = true := by decide +kernel

def excluded (t : Table) := compact * (keys t).prod

lemma small_divides (t : Table) (p : ℕ) (pos : 0 < p) (le : p ≤ 23815) : p ∣ excluded t := by
  apply dvd_mul_of_dvd_left
  apply checkInterval_sound 15 checked_compact pos _ le
  omega

lemma key_divides (t : Table) (p : ℕ) (hp : p ∈ keys t) : p ∣ excluded t :=
  dvd_mul_of_dvd_right (List.dvd_prod hp) _


lemma small_tail {T k : ℕ} (hT : 2 ≤ T)
    (h : RatioBound.upper RatioBound.denominator T (T-1) k.bits ≤ T*RatioBound.denominator) :
    T^k ≤ T*(T-1)^k := by
  simpa only [one_mul] using RatioBound.sound T (T-1) k 1 T
    (by omega) (by simpa only [one_mul] using h)

lemma large_tail {B k : ℕ} (hB : 2 ≤ B)
    (h : RatioBound.upper RatioBound.denominator B (B-1) (32*k).bits ≤ B^2*RatioBound.denominator) :
    B^(32*k) ≤ B^2*(B-1)^(32*k) := by
  simpa only [one_mul] using RatioBound.sound B (B-1) (32*k) 1 (B^2)
    (by omega) (by simpa only [one_mul] using h)

namespace Cover105

private def bucket0 : List (ℕ × Row) := []

private def bucket1 : List (ℕ × Row) := [(193, ⟨0, 15, [(4, ⟨[1394714501], 1, 0⟩), (6, ⟨[1208179545301], 1, 0⟩), (10, ⟨[2662289521], 17569979263, 1055⟩), (12, ⟨[], 20496159531710402967268271, 2606⟩)], []⟩),
  (257, ⟨1, 11, [(2, ⟨[1087], 1, 0⟩), (4, ⟨[398137391], 1, 0⟩), (6, ⟨[160174771], 62273, 493⟩), (8, ⟨[1087], 1, 0⟩), (10, ⟨[54865148032607481054509], 1, 0⟩)], []⟩),
  (449, ⟨1, 6, [(2, ⟨[2083], 1, 0⟩), (4, ⟨[3703062191], 1, 0⟩)], []⟩),
  (577, ⟨1, 5, [(4, ⟨[77053541], 1, 0⟩)], []⟩),
  (641, ⟨0, 4, [], []⟩),
  (769, ⟨0, 3, [], []⟩),
  (1153, ⟨0, 2, [], []⟩),
  (1217, ⟨0, 2, [], []⟩),
  (1409, ⟨0, 2, [], []⟩),
  (1601, ⟨1, 5, [(2, ⟨[673], 1, 0⟩)], [(163, 966)]⟩),
  (6529, ⟨0, 3, [], [(491, 840)]⟩),
  (26881, ⟨0, 11, [(10, ⟨[], 2940326529998008443733812021851055130676633, 4373⟩)], [(67, 5064)]⟩),
  (40897, ⟨0, 1, [], [(881, 160)]⟩),
  (147073, ⟨0, 3, [], [(383, 1261)]⟩),
  (9170881, ⟨0, 6, [], [(139, 4089)]⟩),
  (262209281, ⟨0, 5, [(2, ⟨[1231, 4296301150081], 1, 0⟩)], [(127, 4389)]⟩),
  (16912503169, ⟨0, 2, [], [(89, 1924)]⟩),
  (52753304641, ⟨0, 1, [], [(479, 308)]⟩),
  (4296301150081, ⟨0, 1, [], [(262209281, 247)]⟩),
  (11681692691969, ⟨0, 3, [(2, ⟨[], 3688160652692260097561863, 2529⟩)], [(53, 4111)]⟩),
  (1651113709150307137, ⟨0, 1, [], [(1087, 888)]⟩),
  (751670559138758105956097, ⟨0, 2, [], [(31, 4122)]⟩),
  (19369349555573971915591022666834837417546889857, ⟨0, 1, [], [(127, 364)]⟩)]

private def bucket2 : List (ℕ × Row) := []

private def bucket3 : List (ℕ × Row) := [(67, ⟨2262, 42, [(4, ⟨[26881, 761], 1, 0⟩), (6, ⟨[175897, 522061], 1, 0⟩), (10, ⟨[1890149702927663], 1, 0⟩), (12, ⟨[126867415853933, 5279], 1, 0⟩), (16, ⟨[443], 2443553221327662287419, 2202⟩), (18, ⟨[751410597400064602523400427092397], 1, 0⟩), (22, ⟨[], 15141765868890987213265947337790570432357, 4137⟩), (24, ⟨[26881], 1, 0⟩), (28, ⟨[], 3924640812841436302399150059930336837405909570269, 5004⟩), (30, ⟨[], 9002315813304505767134633721874848374856778467448319, 5350⟩), (34, ⟨[26881], 1, 0⟩), (36, ⟨[], 3732823847382355024030115808110850298765213653965105661908125589, 6546⟩), (40, ⟨[], 11207867168022818033774126922694924341712291668853543121663463714443460401, 7522⟩)], []⟩),
  (131, ⟨1, 26, [(2, ⟨[17293], 1, 0⟩), (6, ⟨[189967, 211093], 1, 0⟩), (8, ⟨[17293], 1, 0⟩), (10, ⟨[1453, 123210869], 1, 0⟩), (12, ⟨[25061845458479893445539], 1, 0⟩), (16, ⟨[], 7579990718342723909594243943849697, 3488⟩), (18, ⟨[], 227811244689105928218120525955174519, 3641⟩), (20, ⟨[17293], 1, 0⟩), (22, ⟨[21169179259842295601898786882680246643293], 1, 0⟩)], [(107, 425)]⟩),
  (643, ⟨0, 4, [], []⟩),
  (1091, ⟨0, 2, [], []⟩),
  (1283, ⟨0, 2, [], []⟩),
  (1667, ⟨0, 2, [], []⟩),
  (1987, ⟨1, 8, [(4, ⟨[], 15595887414521, 1358⟩), (6, ⟨[], 5369774066233711, 1619⟩)], [(647, 2412)]⟩),
  (10243, ⟨0, 2, [], [(563, 646)]⟩),
  (10627, ⟨0, 4, [], [(191, 1638)]⟩),
  (14083, ⟨1, 6, [(4, ⟨[50368674550301], 1, 0⟩)], [(30941, 2536)]⟩),
  (29251, ⟨0, 5, [], [(19, 1922)]⟩),
  (3482179, ⟨0, 1, [], [(2053, 417)]⟩),
  (21472771, ⟨0, 1, [], [(523, 169)]⟩),
  (45869891, ⟨0, 1, [], [(379, 733)]⟩),
  (745603139, ⟨1, 3, [(2, ⟨[17933033601040531], 1, 0⟩)], [(137, 2288)]⟩),
  (17615988547, ⟨0, 3, [], [(41, 2825)]⟩),
  (1812169199976451, ⟨0, 1, [], [(349, 365)]⟩),
  (13627953404099290499, ⟨0, 2, [], [(139, 2722)]⟩),
  (2346320474383711003267, ⟨0, 2, [], [(137, 2802)]⟩),
  (5451909197716512648567801549394409749475252856973123, ⟨0, 1, [], [(53, 1483)]⟩)]

private def bucket4 : List (ℕ × Row) := []

private def bucket5 : List (ℕ × Row) := [(197, ⟨1, 16, [(2, ⟨[2053], 1, 0⟩), (4, ⟨[661, 2311], 1, 0⟩), (8, ⟨[2053], 1, 0⟩), (10, ⟨[17117], 24674378796673, 1379⟩), (12, ⟨[], 3434036198152417405310170981, 2835⟩), (14, ⟨[2053], 1, 0⟩)], [(262321, 379)]⟩),
  (389, ⟨1, 7, [(4, ⟨[126631], 1, 0⟩), (6, ⟨[148933], 1, 0⟩)], []⟩),
  (709, ⟨1, 12, [(4, ⟨[222841], 103231, 516⟩), (6, ⟨[8407757], 351837221, 880⟩), (10, ⟨[32142180034067960734115528951], 1, 0⟩)], [(227, 2556)]⟩),
  (773, ⟨1, 3, [(2, ⟨[598303], 1, 0⟩)], []⟩),
  (1093, ⟨1, 8, [(4, ⟨[], 4189129561, 990⟩)], [(11, 1649)]⟩),
  (1669, ⟨0, 2, [], []⟩),
  (1733, ⟨0, 2, [], []⟩),
  (1861, ⟨0, 2, [], []⟩),
  (2053, ⟨1, 11, [(4, ⟨[2398471], 26371, 455⟩), (6, ⟨[3482179], 741816004973, 1222⟩), (10, ⟨[], 18508517525380638151201411, 2602⟩)], [(197, 3415)]⟩),
  (12421, ⟨0, 2, [], [(28057, 747)]⟩),
  (26437, ⟨0, 2, [], [(10037, 717)]⟩),
  (148933, ⟨0, 1, [], [(389, 131)]⟩),
  (43435141, ⟨0, 2, [], [(269, 1546)]⟩),
  (1394714501, ⟨0, 3, [(2, ⟨[], 243183965582497, 1481⟩)], [(193, 2626)]⟩),
  (15798461357509, ⟨0, 3, [], [(13, 3079)]⟩),
  (120547934639675608922684101, ⟨0, 1, [], [(149, 1891)]⟩)]

private def bucket6 : List (ℕ × Row) := []

private def bucket7 : List (ℕ × Row) := [(71, ⟨5174, 24, [(2, ⟨[5113], 1, 0⟩), (8, ⟨[5113], 1, 0⟩), (10, ⟨[143554218709131407], 1, 0⟩), (12, ⟨[], 16644106779792822721873, 2288⟩), (16, ⟨[], 1769685071205156724258530383, 2805⟩), (18, ⟨[], 2132114804102901616229953146908089, 3432⟩), (22, ⟨[], 24527216503956734742426433686815072137, 3850⟩)], []⟩),
  (199, ⟨1, 15, [(4, ⟨[22199431], 1, 0⟩), (6, ⟨[883, 11552213], 1, 0⟩), (10, ⟨[], 8898687692644312818091, 2260⟩), (12, ⟨[], 3876366244480481751001438801, 2841⟩)], []⟩),
  (263, ⟨1, 11, [(4, ⟨[4802611441], 1, 0⟩), (6, ⟨[192750517], 1, 0⟩), (10, ⟨[3124914562747294549], 1, 0⟩)], []⟩),
  (647, ⟨1, 11, [(2, ⟨[1987, 211], 1, 0⟩), (4, ⟨[15954977651], 1, 0⟩), (6, ⟨[73467869634582697], 1, 0⟩), (8, ⟨[1987], 1, 0⟩), (10, ⟨[], 11762466692611173836837, 2272⟩)], [(43, 2112)]⟩),
  (839, ⟨1, 3, [(2, ⟨[704761], 1, 0⟩)], []⟩),
  (967, ⟨2, 8, [(4, ⟨[], 875296605041, 1229⟩)], [(97, 1783)]⟩),
  (1031, ⟨0, 3, [], []⟩),
  (1223, ⟨0, 2, [], []⟩),
  (1543, ⟨0, 2, [], []⟩),
  (1607, ⟨0, 2, [], []⟩),
  (2311, ⟨0, 3, [], [(197, 753)]⟩),
  (4231, ⟨0, 4, [], [(262321, 1001)]⟩),
  (8647, ⟨0, 1, [], [(17293, 252)]⟩),
  (45319, ⟨0, 9, [(4, ⟨[27935336611728311], 1, 0⟩)], [(11, 3985)]⟩),
  (75527, ⟨1, 7, [(4, ⟨[], 7287319974421, 1324⟩), (6, ⟨[], 8757598277995458431, 1950⟩)], [(83, 3390)]⟩),
  (257351, ⟨0, 2, [], [(383, 712)]⟩),
  (492103, ⟨0, 5, [(4, ⟨[], 58644182018092057118321, 2344⟩)], [(701, 2654)]⟩),
  (2398471, ⟨0, 3, [], [(2053, 1889)]⟩),
  (22199431, ⟨0, 4, [], [(199, 2511)]⟩),
  (251101831, ⟨0, 4, [], [(229, 2755)]⟩),
  (10768274427527, ⟨0, 1, [], [(5113, 1288)]⟩),
  (178250690949465223, ⟨0, 3, [], [(53, 5149)]⟩),
  (228025037356421836807, ⟨0, 1, [], [(15100497917, 1739)]⟩),
  (1484520425576434196455942238665054573307722183, ⟨0, 1, [], [(113, 1354)]⟩)]

private def bucket8 : List (ℕ × Row) := []

private def bucket9 : List (ℕ × Row) := [(73, ⟨4873, 24, [(4, ⟨[28792661], 1, 0⟩), (6, ⟨[153436090543], 1, 0⟩), (10, ⟨[461561], 123518407, 833⟩), (12, ⟨[], 23220132047135956749181, 2303⟩), (16, ⟨[], 4813218291433505544005977993, 2850⟩), (18, ⟨[], 3514000717681733693029076371283563, 3454⟩), (22, ⟨[], 99791439254898834712459730799116101807103, 4222⟩)], []⟩),
  (137, ⟨1, 23, [(4, ⟨[319411], 1, 0⟩), (6, ⟨[745603139, 8933], 1, 0⟩), (10, ⟨[2346320474383711003267], 1, 0⟩), (12, ⟨[], 44038088983707871820318461, 2640⟩), (16, ⟨[8859813646194068340402291825431], 1, 0⟩), (18, ⟨[291173513911804236660449587340421782827], 1, 0⟩), (22, ⟨[], 74274623263518725293909712384249177000468947, 4517⟩)], []⟩),
  (457, ⟨0, 6, [(4, ⟨[43713558101], 1, 0⟩)], []⟩),
  (521, ⟨0, 5, [(2, ⟨[283], 1, 0⟩)], []⟩),
  (1033, ⟨0, 3, [], []⟩),
  (1097, ⟨0, 2, [], []⟩),
  (1289, ⟨1, 8, [(2, ⟨[13093], 1, 0⟩), (4, ⟨[], 67385253581, 1115⟩)], [(23, 403), (79, 1419)]⟩),
  (1481, ⟨0, 2, [], []⟩),
  (1609, ⟨1, 8, [(4, ⟨[], 14870228231, 1047⟩), (6, ⟨[], 17362260351137681071, 1981⟩)], [(37140797, 1980)]⟩),
  (1801, ⟨0, 2, [], []⟩),
  (2633, ⟨0, 4, [(2, ⟨[], 365017, 572⟩)], [(269, 1029)]⟩),
  (14281, ⟨0, 4, [], [(727, 1456)]⟩),
  (44041, ⟨0, 2, [], [(409, 585)]⟩),
  (63113, ⟨0, 1, [], [(241, 382)]⟩),
  (1793161, ⟨0, 6, [], [(157, 3491)]⟩),
  (606819449156338057, ⟨0, 3, [], [(778986167, 3991)]⟩),
  (1050148826719336195721, ⟨0, 1, [], [(173, 1635)]⟩),
  (26552618219228090162977481, ⟨0, 1, [], [(17, 190)]⟩),
  (551384202790942883219906855223948809, ⟨0, 1, [], [(151, 1897)]⟩)]

private def bucket10 : List (ℕ × Row) := []

private def bucket11 : List (ℕ × Row) := [(11, ⟨61353, 42, [(6, ⟨[45319], 1, 0⟩), (10, ⟨[1806113, 15797], 1, 0⟩), (12, ⟨[3158528101, 1093], 1, 0⟩), (16, ⟨[50544702849929377], 1, 0⟩), (18, ⟨[6115909044841454629], 1, 0⟩), (22, ⟨[829], 108013298342006920657, 2063⟩), (28, ⟨[303309617049998388989376043], 1, 0⟩), (30, ⟨[], 19194342495775048050414684129181, 3221⟩), (36, ⟨[], 13123870546568020030583052192426167, 3513⟩), (40, ⟨[], 4872635737914473196096648981471290117, 3778⟩)], []⟩),
  (139, ⟨1, 22, [(4, ⟨[9170881], 1, 0⟩), (6, ⟨[87683177, 2857], 1, 0⟩), (10, ⟨[13627953404099290499], 1, 0⟩), (12, ⟨[6449], 8124954544332435409289, 2256⟩), (16, ⟨[], 19560165178137036206087495923461281, 3531⟩), (18, ⟨[], 901961697868223571689299543525526039, 3702⟩)], []⟩),
  (331, ⟨1, 14, [(6, ⟨[2180921], 604842197, 904⟩), (10, ⟨[703207451121161180833], 1, 0⟩), (12, ⟨[], 32732118109864405795854003701, 2936⟩)], [(4271, 1388)]⟩),
  (523, ⟨1, 5, [(4, ⟨[21472771], 1, 0⟩)], []⟩),
  (587, ⟨1, 5, [(2, ⟨[631], 1, 0⟩), (4, ⟨[], 10811854811, 1033⟩)], []⟩),
  (907, ⟨0, 3, [], []⟩),
  (971, ⟨1, 3, [(2, ⟨[919], 1, 0⟩)], []⟩),
  (1163, ⟨0, 2, [], []⟩),
  (1291, ⟨0, 2, [], []⟩),
  (1483, ⟨0, 2, [], []⟩),
  (1867, ⟨0, 2, [], []⟩),
  (1931, ⟨0, 2, [], []⟩),
  (3019, ⟨1, 11, [(4, ⟨[2551], 855641, 610⟩), (6, ⟨[11257], 947635978222403, 1542⟩), (10, ⟨[], 436224818901985678462684037197, 3052⟩)], [(239, 3716)]⟩),
  (8011, ⟨1, 11, [(6, ⟨[], 709205509254418541, 1838⟩), (10, ⟨[], 1088733366587280456916289190237894007061, 4020⟩)], [(89, 4242)]⟩),
  (13003, ⟨0, 5, [(4, ⟨[], 28589571817846121, 1694⟩)], [(83, 1699)]⟩),
  (735307, ⟨0, 1, [], [(857, 185)]⟩),
  (7908811, ⟨0, 6, [], [(31, 4098)]⟩),
  (95483851, ⟨0, 3, [], [(233, 1972)]⟩),
  (215227848907, ⟨0, 2, [], [(229, 2254)]⟩),
  (99995282631947, ⟨0, 2, [], [(19, 2263)]⟩)]

private def bucket12 : List (ℕ × Row) := []

private def bucket13 : List (ℕ × Row) := [(13, ⟨50457, 42, [(4, ⟨[30941], 1, 0⟩), (6, ⟨[5229043], 1, 0⟩), (10, ⟨[18041], 1, 0⟩), (12, ⟨[264031], 1, 0⟩), (16, ⟨[15798461357509], 1, 0⟩), (18, ⟨[9468940004449], 12865927, 732⟩), (22, ⟨[2519545342349331183143], 1, 0⟩), (24, ⟨[30941], 1, 0⟩), (28, ⟨[1973, 2843, 846041103974872866961], 1, 0⟩), (30, ⟨[8170509011431363408568150369], 1, 0⟩), (34, ⟨[30941], 1, 0⟩), (36, ⟨[], 9250553746651728190158865521747632981, 3806⟩), (40, ⟨[], 391287702091575733090747617444785169589677401, 4592⟩)], []⟩),
  (269, ⟨1, 10, [(2, ⟨[151], 1, 0⟩), (4, ⟨[43435141], 1, 0⟩), (6, ⟨[2633], 1, 0⟩), (8, ⟨[151], 1, 0⟩)], []⟩),
  (397, ⟨1, 7, [(4, ⟨[24903325661], 1, 0⟩), (6, ⟨[], 1065704114609, 1238⟩)], []⟩),
  (461, ⟨1, 6, [(2, ⟨[571], 1, 0⟩)], []⟩),
  (653, ⟨0, 4, [], []⟩),
  (1229, ⟨0, 2, [], []⟩),
  (1549, ⟨0, 2, [], []⟩),
  (1613, ⟨0, 2, [], []⟩),
  (1741, ⟨0, 2, [], []⟩),
  (1933, ⟨0, 2, [], []⟩),
  (5581, ⟨0, 16, [(1, ⟨[2791], 1, 0⟩), (6, ⟨[30223862073379814571187], 1, 0⟩), (10, ⟨[], 29322301079715516700458494403797892911, 3858⟩), (12, ⟨[], 6023215009534896223606007151546520223941, 4096⟩)], [(53, 6248)]⟩),
  (17293, ⟨1, 12, [(1, ⟨[8647], 1, 0⟩), (4, ⟨[384481], 232611722621, 1170⟩), (6, ⟨[], 26745280894946221262915443, 2618⟩), (10, ⟨[], 217438200001868983714525970991485987709613, 4256⟩)], [(131, 5281)]⟩),
  (522061, ⟨0, 5, [], [(67, 2785)]⟩),
  (5336717, ⟨0, 8, [(2, ⟨[70671349069], 1, 0⟩), (4, ⟨[811141785630879065603160541], 1, 0⟩)], [(23, 5211)]⟩),
  (8407757, ⟨0, 2, [], [(709, 836)]⟩),
  (70671349069, ⟨0, 4, [], [(5336717, 3781)]⟩),
  (81042426245204504653, ⟨0, 2, [], [(149, 2353)]⟩)]

private def bucket14 : List (ℕ × Row) := []

private def bucket15 : List (ℕ × Row) := [(79, ⟨4172, 24, [(4, ⟨[39449441], 1, 0⟩), (6, ⟨[2017, 1289, 337], 1, 0⟩), (10, ⟨[1750258119644519], 1, 0⟩), (12, ⟨[], 4603776500495323586917, 2230⟩), (16, ⟨[], 22632301735946234172923888087, 2919⟩), (18, ⟨[], 14548564098806166089741452511749681, 3518⟩), (22, ⟨[], 86739285180191668834361372170565364637, 3906⟩)], []⟩),
  (271, ⟨1, 10, [(6, ⟨[9170197], 43355341, 786⟩)], []⟩),
  (463, ⟨0, 6, [(4, ⟨[52274161], 1, 0⟩)], []⟩),
  (719, ⟨1, 4, [(2, ⟨[1063], 1, 0⟩)], []⟩),
  (911, ⟨0, 17, [(2, ⟨[830833], 1, 0⟩), (8, ⟨[830833], 1, 0⟩), (10, ⟨[], 5882825302415039208094793083, 2859⟩), (12, ⟨[], 506685755999483649233531029001, 3058⟩), (16, ⟨[], 165543788931117927824524680022311579852222257, 4553⟩)], [(19, 4562)]⟩),
  (1039, ⟨0, 3, [], []⟩),
  (1103, ⟨0, 2, [], []⟩),
  (1231, ⟨1, 9, [(6, ⟨[], 1487682491, 944⟩)], [(262209281, 2353)]⟩),
  (1423, ⟨0, 2, [], []⟩),
  (1487, ⟨0, 2, [], []⟩),
  (1871, ⟨0, 2, [], []⟩),
  (189967, ⟨1, 7, [(4, ⟨[], 3151839472091351, 1596⟩)], [(131, 3837)]⟩),
  (510031, ⟨0, 2, [], [(349, 906)]⟩),
  (3144079, ⟨0, 3, [], [(173, 1873)]⟩),
  (55918991, ⟨0, 1, [], [(499, 242)]⟩),
  (947963087, ⟨0, 2, [], [(227, 1555)]⟩),
  (4338835663, ⟨0, 5, [(4, ⟨[], 490687113908765247030042113775491, 3366⟩)], [(181, 4230)]⟩),
  (143554218709131407, ⟨0, 2, [], [(71, 2682)]⟩)]

private def bucket16 : List (ℕ × Row) := []

private def bucket17 : List (ℕ × Row) := [(17, ⟨38916, 24, [(2, ⟨[307], 1, 0⟩), (4, ⟨[88741], 1, 0⟩), (6, ⟨[25646167], 1, 0⟩), (8, ⟨[307], 1, 0⟩), (10, ⟨[2141993519227], 1, 0⟩), (12, ⟨[212057], 2919196853, 974⟩), (14, ⟨[307], 1, 0⟩), (16, ⟨[2699538733], 1749233, 642⟩), (18, ⟨[], 59155963015998281, 1727⟩), (20, ⟨[307], 1, 0⟩), (22, ⟨[26552618219228090162977481], 1, 0⟩)], []⟩),
  (337, ⟨1, 10, [(4, ⟨[12936304421], 1, 0⟩)], [(79, 364)]⟩),
  (401, ⟨0, 7, [(6, ⟨[], 426503616659, 1197⟩)], []⟩),
  (593, ⟨1, 4, [(2, ⟨[2161], 1, 0⟩)], []⟩),
  (977, ⟨0, 3, [], []⟩),
  (1297, ⟨0, 2, [], []⟩),
  (1361, ⟨0, 2, [], []⟩),
  (1489, ⟨0, 2, [], []⟩),
  (1553, ⟨0, 2, [], []⟩),
  (1873, ⟨0, 2, [], []⟩),
  (2129, ⟨1, 5, [(2, ⟨[4534771], 1, 0⟩), (4, ⟨[], 47690229611, 1099⟩)], [(23, 1291)]⟩),
  (292561, ⟨0, 10, [(1, ⟨[7699], 1, 0⟩), (6, ⟨[], 688306226466406670842286517497, 3072⟩)], [(23, 5501)]⟩),
  (628561, ⟨0, 2, [], [(93853931, 1227)]⟩),
  (13080080081, ⟨0, 3, [(2, ⟨[], 21261152595806269, 1681⟩)], [(5113, 2815)]⟩),
  (37226181521, ⟨0, 1, [], [(439, 474)]⟩),
  (64141071121, ⟨0, 1, [], [(503, 229)]⟩),
  (1855860368209, ⟨0, 3, [], [(37, 3119)]⟩),
  (8224356155341457, ⟨0, 3, [(2, ⟨[], 54122137740931733949577, 2341⟩)], [(97, 4504)]⟩),
  (52198426022458982993, ⟨0, 2, [], [(181, 3270)]⟩),
  (846041103974872866961, ⟨0, 1, [], [(13, 139)]⟩),
  (62065212901958868055012327674641, ⟨0, 2, [], [(97, 3660)]⟩)]

private def bucket18 : List (ℕ × Row) := []

private def bucket19 : List (ℕ × Row) := [(19, ⟨32337, 38, [(4, ⟨[911], 1, 0⟩), (6, ⟨[701, 70841], 1, 0⟩), (10, ⟨[104281], 62060021, 802⟩), (12, ⟨[29251, 599], 133338869, 836⟩), (16, ⟨[99995282631947], 3044803, 667⟩), (18, ⟨[109912203092239643840221], 1, 0⟩), (22, ⟨[], 22032686660724825185699, 2300⟩), (24, ⟨[911], 1, 0⟩), (28, ⟨[], 49020077085866095408697255245043, 3263⟩), (30, ⟨[243270318891483838103593381595151809701], 1, 0⟩), (34, ⟨[911], 1, 0⟩), (36, ⟨[], 76811184385240272220435704046396659168661109, 4519⟩)], []⟩),
  (83, ⟨215, 41, [(2, ⟨[367], 1, 0⟩), (4, ⟨[48037081], 1, 0⟩), (6, ⟨[11411291417], 1, 0⟩), (8, ⟨[367], 1, 0⟩), (10, ⟨[75527, 13003], 15991874273, 1050⟩), (12, ⟨[1396513, 1249], 62028878243593, 1420⟩), (14, ⟨[367], 1, 0⟩), (16, ⟨[8161], 1221859590609954454331, 2171⟩), (18, ⟨[6689], 443158482123528695131558369, 2744⟩), (20, ⟨[367], 1, 0⟩), (22, ⟨[35717776412461579780294661897628959210459], 1, 0⟩), (24, ⟨[48037081], 1, 0⟩), (26, ⟨[367], 1, 0⟩), (28, ⟨[], 548846408341430561173644534233476209064433838750797161, 5534⟩), (30, ⟨[], 12157565617569502044775682303326101621366188794708172483, 5672⟩), (32, ⟨[367], 1, 0⟩), (34, ⟨[48037081], 1, 0⟩), (36, ⟨[], 1236162502144816210161001234239461249716989088080888974929169918503321, 7115⟩), (38, ⟨[367], 1, 0⟩), (40, ⟨[], 1430882849632972589946933128193476655027561641357075681403646298923767028361, 7739⟩)], []⟩),
  (211, ⟨1, 15, [(10, ⟨[2069], 1, 0⟩), (12, ⟨[], 59728461534428847978185603, 2654⟩)], [(647, 173)]⟩),
  (467, ⟨1, 6, [(2, ⟨[11503], 1, 0⟩), (4, ⟨[3409261], 1, 0⟩)], []⟩),
  (659, ⟨1, 4, [(2, ⟨[33457], 1, 0⟩)], []⟩),
  (787, ⟨0, 3, [], []⟩),
  (1171, ⟨0, 2, [], []⟩),
  (1427, ⟨0, 2, [], []⟩),
  (1619, ⟨0, 2, [], []⟩),
  (1747, ⟨0, 2, [], []⟩),
  (1811, ⟨0, 2, [], []⟩),
  (2003, ⟨1, 4, [(2, ⟨[], 38971, 472⟩)], [(89, 829)]⟩),
  (4051, ⟨0, 2, [], [(797, 253)]⟩),
  (4691, ⟨1, 2, [], [(59, 633)]⟩),
  (7699, ⟨0, 1, [], [(292561, 303)]⟩),
  (627091, ⟨0, 8, [(6, ⟨[], 2096940470909067558575566985954393, 3431⟩)], [(107, 4441)]⟩),
  (130298323, ⟨0, 3, [], [(277, 2545)]⟩),
  (1214826131, ⟨2, 5, [(2, ⟨[32508283], 27277, 456⟩)], [(107, 4010)]⟩),
  (2157039208787, ⟨0, 2, [], [(283, 1640)]⟩),
  (17933033601040531, ⟨0, 1, [], [(745603139, 401)]⟩)]

private def bucket20 : List (ℕ × Row) := []

private def bucket21 : List (ℕ × Row) := [(149, ⟨1, 21, [(4, ⟨[2861], 1, 0⟩), (6, ⟨[11016462577051], 1, 0⟩), (10, ⟨[81042426245204504653], 1, 0⟩), (12, ⟨[120547934639675608922684101], 1, 0⟩), (16, ⟨[59416196556663663338167408436938801], 1, 0⟩), (18, ⟨[], 642522639919381388100659831811241267, 3687⟩)], []⟩),
  (277, ⟨0, 18, [(4, ⟨[5908670381], 1, 0⟩), (6, ⟨[130298323], 119981, 523⟩), (10, ⟨[], 39837637452925553691341, 2327⟩), (12, ⟨[], 654310030787252914425733357, 2761⟩), (16, ⟨[], 1205721463530359847663075989558851996721, 4024⟩)], [(4271, 2121)]⟩),
  (661, ⟨1, 11, [(6, ⟨[], 66988434315461, 1423⟩), (10, ⟨[], 87505542458134989902803, 2362⟩)], [(197, 2174)]⟩),
  (853, ⟨0, 3, [], []⟩),
  (1109, ⟨0, 2, [], []⟩),
  (1237, ⟨0, 2, [], []⟩),
  (1301, ⟨1, 9, [(2, ⟨[997, 1699], 1, 0⟩), (6, ⟨[], 3891627558182981, 1605⟩), (8, ⟨[997], 1, 0⟩)], [(163, 2355)]⟩),
  (1429, ⟨0, 2, [], []⟩),
  (1493, ⟨0, 2, [], []⟩),
  (1621, ⟨0, 2, [], []⟩),
  (1877, ⟨0, 2, [], []⟩),
  (2069, ⟨0, 4, [], [(211, 992)]⟩),
  (3541, ⟨0, 9, [(6, ⟨[], 1971869752912886480347, 2192⟩)], [(59, 2843)]⟩),
  (6037, ⟨0, 3, [], [(509, 786)]⟩),
  (6101, ⟨0, 9, [(6, ⟨[], 261825000945592576031, 2102⟩)], [(1723, 3141)]⟩),
  (51157, ⟨0, 1, [], [(37140797, 196)]⟩),
  (211093, ⟨0, 1, [], [(131, 544)]⟩),
  (684757, ⟨0, 1, [], [(827, 218)]⟩),
  (1768661, ⟨0, 3, [(2, ⟨[], 13660102627, 1043⟩)], [(433, 1511)]⟩),
  (9170197, ⟨0, 1, [], [(271, 222)]⟩),
  (11552213, ⟨0, 1, [], [(199, 448)]⟩),
  (28792661, ⟨0, 5, [], [(73, 3888)]⟩),
  (85581973, ⟨0, 5, [(4, ⟨[], 4876817432403944598537222406951, 3160⟩)], [(991, 3473)]⟩),
  (43713558101, ⟨0, 1, [], [(457, 386)]⟩),
  (1208179545301, ⟨0, 2, [], [(193, 2140)]⟩),
  (3124914562747294549, ⟨0, 1, [], [(263, 66)]⟩),
  (63371133947133537493, ⟨0, 2, [], [(7960598843, 3589)]⟩),
  (2674814932656234398364682705905741356866709, ⟨0, 1, [], [(101, 494)]⟩)]

private def bucket22 : List (ℕ × Row) := []

private def bucket23 : List (ℕ × Row) := [(23, ⟨24704, 42, [(4, ⟨[292561], 1, 0⟩), (6, ⟨[5336717], 1, 0⟩), (10, ⟨[3937230404603], 1, 0⟩), (12, ⟨[47691619], 480393499, 894⟩), (16, ⟨[62246266355102810647], 1, 0⟩), (18, ⟨[2129], 1593054163875287385497, 2183⟩), (22, ⟨[1289], 1597216194112486480522357, 2492⟩), (24, ⟨[292561], 1, 0⟩), (28, ⟨[], 346361707161442899450733625059757, 3350⟩), (30, ⟨[], 74325910099840061343679988572167405743833, 4208⟩), (34, ⟨[292561], 1, 0⟩), (36, ⟨[], 11002902177363902238826201639790642566112031151441, 5050⟩), (40, ⟨[], 37097146364044479113438109555188592847510324210245947, 5413⟩)], []⟩),
  (151, ⟨2, 32, [(6, ⟨[7960598843, 1499], 1, 0⟩), (10, ⟨[14864609], 18145704541823, 1365⟩), (12, ⟨[141451988078598368963321713], 1, 0⟩), (16, ⟨[], 73538851834886948286116255722820417, 3590⟩), (18, ⟨[551384202790942883219906855223948809, 3041], 1, 0⟩), (22, ⟨[], 159764764739136995908858213297392839887603, 4243⟩), (28, ⟨[], 10333327940128053377465393536117755205850522803739374960650929, 6283⟩), (30, ⟨[], 235610210362859745059588438017020936448597770448061488477801832281, 6732⟩)], [(59, 633), (269, 2063)]⟩),
  (599, ⟨1, 7, [(4, ⟨[], 5278271, 692⟩), (6, ⟨[], 46268622795238201, 1716⟩)], [(19, 716)]⟩),
  (727, ⟨1, 12, [(4, ⟨[14281], 19587401, 750⟩), (6, ⟨[19481464031], 1, 0⟩), (10, ⟨[], 3754474972017656226859415227, 2839⟩)], [(281, 2470)]⟩),
  (919, ⟨0, 3, [], [(971, 78)]⟩),
  (983, ⟨0, 3, [(2, ⟨[9391], 1, 0⟩)], []⟩),
  (1303, ⟨0, 3, [], [(359, 302)]⟩),
  (1367, ⟨0, 2, [], []⟩),
  (1559, ⟨0, 2, [], []⟩),
  (1879, ⟨0, 2, [], []⟩),
  (12503, ⟨1, 4, [(2, ⟨[], 166849, 537⟩)], [(157, 1353)]⟩),
  (30103, ⟨1, 8, [(4, ⟨[5695679040941], 1, 0⟩), (6, ⟨[], 5859618990469251322148359, 2550⟩)], [(173, 3539)]⟩),
  (25646167, ⟨0, 3, [], [(17, 2282)]⟩),
  (127473943, ⟨0, 2, [], [(150332843, 1512)]⟩),
  (3664405207, ⟨0, 5, [(4, ⟨[], 180307572501648190201522541825134219601, 3939⟩)], [(43, 4858)]⟩),
  (6114099671, ⟨0, 1, [], [(509, 211)]⟩),
  (1274564409623, ⟨0, 3, [(2, ⟨[], 405216870610850860417, 2122⟩)], [(307, 3479)]⟩),
  (62246266355102810647, ⟨0, 2, [], [(23, 3764)]⟩),
  (26550464126812634441687, ⟨0, 1, [], [(239, 1694)]⟩),
  (398341412240537151131351, ⟨0, 1, [], [(229, 1250)]⟩),
  (8859813646194068340402291825431, ⟨0, 1, [], [(137, 1439)]⟩),
  (101773284709396412846629241478530447963663365783, ⟨0, 1, [], [(181, 390)]⟩)]

private def bucket24 : List (ℕ × Row) := []

private def bucket25 : List (ℕ × Row) := [(89, ⟨3170, 23, [(2, ⟨[8011], 1, 0⟩), (4, ⟨[691], 1, 0⟩), (6, ⟨[502628805631], 1, 0⟩), (8, ⟨[8011], 1, 0⟩), (10, ⟨[16912503169], 2530067, 659⟩), (12, ⟨[29785404613009501, 2003], 1, 0⟩), (14, ⟨[8011], 1, 0⟩), (16, ⟨[], 38319879329876787695150038009, 2943⟩), (18, ⟨[], 124144491546329200451312931487339291, 3613⟩), (20, ⟨[8011], 1, 0⟩), (22, ⟨[], 165725608668558497022416696038194260540513, 4244⟩)], []⟩),
  (281, ⟨1, 12, [(2, ⟨[727], 1, 0⟩), (8, ⟨[727], 1, 0⟩), (10, ⟨[], 3080431016586387089431411, 2521⟩)], [(367, 522)]⟩),
  (409, ⟨0, 7, [(4, ⟨[44041], 1, 0⟩), (6, ⟨[], 48063373, 791⟩)], []⟩),
  (601, ⟨0, 4, [], []⟩),
  (857, ⟨0, 3, [(2, ⟨[735307], 1, 0⟩)], []⟩),
  (1049, ⟨1, 3, [(2, ⟨[439], 1, 0⟩)], []⟩),
  (1433, ⟨0, 2, [], []⟩),
  (1753, ⟨0, 2, [], []⟩),
  (2393, ⟨1, 2, [], [(48037081, 429)]⟩),
  (2521, ⟨0, 3, [], [(757, 655)]⟩),
  (28057, ⟨1, 8, [(4, ⟨[12421], 26383494491, 1073⟩)], [(167, 3687)]⟩),
  (104281, ⟨0, 6, [], [(19, 2944)]⟩),
  (175897, ⟨1, 8, [(4, ⟨[], 15693014057476936601, 1976⟩)], [(67, 4203)]⟩),
  (212057, ⟨0, 1, [], [(17, 523)]⟩),
  (552793, ⟨0, 1, [], [(743, 322)]⟩),
  (48037081, ⟨0, 10, [(1, ⟨[10037, 2393], 1, 0⟩)], [(83, 7364)]⟩),
  (232096537, ⟨0, 1, [], [(311, 640)]⟩),
  (11411291417, ⟨0, 7, [(2, ⟨[156841], 86123299, 817⟩), (4, ⟨[], 37597818199417207659191916514063308391, 3869⟩)], [(83, 6956)]⟩),
  (100648118041, ⟨0, 1, [], [(563, 62)]⟩),
  (32147832919817717593, ⟨0, 2, [], [(1783, 2944)]⟩),
  (1809873235795386729241, ⟨0, 1, [], [(59, 960)]⟩),
  (1719123581448138027562643544243028633, ⟨0, 1, [], [(103, 2762)]⟩)]

private def bucket26 : List (ℕ × Row) := []

private def bucket27 : List (ℕ × Row) := [(283, ⟨1, 13, [(4, ⟨[5064511], 1, 0⟩), (6, ⟨[2157039208787], 1, 0⟩), (10, ⟨[], 554545101166212048751, 2136⟩), (12, ⟨[], 3352335392751068514353589079, 2834⟩)], [(521, 753)]⟩),
  (347, ⟨1, 8, [(4, ⟨[46753151], 1, 0⟩), (6, ⟨[], 1750774549374397, 1569⟩)], []⟩),
  (859, ⟨0, 3, [], []⟩),
  (1051, ⟨0, 15, [(10, ⟨[], 71566988252913260012085248707, 2971⟩), (12, ⟨[], 7714415213973352899431949839243, 3180⟩)], [(307, 4007)]⟩),
  (1307, ⟨0, 2, [], []⟩),
  (1499, ⟨0, 2, [], [(151, 213)]⟩),
  (1627, ⟨0, 2, [], []⟩),
  (2843, ⟨1, 2, [], [(13, 491)]⟩),
  (3931, ⟨0, 6, [], [(617, 1743)]⟩),
  (412891, ⟨0, 3, [], [(293, 1319)]⟩),
  (5076443, ⟨0, 1, [], [(223, 667)]⟩),
  (11016462577051, ⟨0, 3, [], [(149, 3277)]⟩),
  (35717776412461579780294661897628959210459, ⟨0, 1, [], [(83, 3692)]⟩)]

private def bucket28 : List (ℕ × Row) := []

private def bucket29 : List (ℕ × Row) := [(29, ⟨23990, 2, [], []⟩),
  (157, ⟨1, 19, [(4, ⟨[1793161], 1, 0⟩), (6, ⟨[1205476469, 12503], 1, 0⟩), (10, ⟨[], 9157387208097346279007, 2261⟩), (12, ⟨[], 17363110560953191417787977, 2599⟩), (16, ⟨[137141688616858069571325203831551601], 1, 0⟩), (18, ⟨[], 3380405482716934556863594949243915413207, 4070⟩)], []⟩),
  (349, ⟨1, 8, [(4, ⟨[510031], 1, 0⟩), (6, ⟨[1812169199976451], 1, 0⟩)], []⟩),
  (541, ⟨0, 5, [], []⟩),
  (733, ⟨0, 4, [], []⟩),
  (797, ⟨0, 3, [(2, ⟨[4051], 1, 0⟩)], []⟩),
  (1117, ⟨0, 2, [], []⟩),
  (1181, ⟨0, 2, [], []⟩),
  (1373, ⟨0, 2, [], []⟩),
  (1693, ⟨0, 2, [], []⟩),
  (1949, ⟨0, 2, [], []⟩),
  (17117, ⟨0, 1, [], [(197, 85)]⟩),
  (30941, ⟨1, 10, [(2, ⟨[14083, 433], 1, 0⟩), (8, ⟨[14083], 1, 0⟩)], [(13, 4500)]⟩),
  (233437, ⟨2, 8, [(4, ⟨[], 14073372349219318511, 1971⟩)], [(367, 4252)]⟩),
  (24903325661, ⟨0, 1, [], [(397, 641)]⟩),
  (96427561501, ⟨0, 1, [], [(557, 77)]⟩),
  (50368674550301, ⟨0, 1, [], [(14083, 821)]⟩),
  (251059142817757, ⟨0, 1, [], [(251, 1401)]⟩),
  (29785404613009501, ⟨0, 1, [], [(89, 1341)]⟩),
  (109912203092239643840221, ⟨0, 2, [], [(19, 2659)]⟩),
  (811141785630879065603160541, ⟨0, 1, [], [(5336717, 2351)]⟩),
  (40957844886377442763169709027626155549, ⟨0, 1, [], [(61, 309)]⟩),
  (21169179259842295601898786882680246643293, ⟨0, 1, [], [(131, 780)]⟩)]

private def bucket30 : List (ℕ × Row) := []

private def bucket31 : List (ℕ × Row) := [(31, ⟨16049, 42, [(6, ⟨[917087137], 1, 0⟩), (10, ⟨[150332843, 617], 1, 0⟩), (12, ⟨[7908811], 102912841123, 1134⟩), (16, ⟨[751670559138758105956097], 1, 0⟩), (18, ⟨[571], 88770666332610762169, 2054⟩), (22, ⟨[], 667110388134976008804624141476513, 3380⟩), (28, ⟨[], 157239352376340524231485994405813969, 3624⟩), (30, ⟨[568972471024107865287021434301977158534824481], 1, 0⟩), (36, ⟨[], 803277538685749780369220805955965254302726549607, 4933⟩), (40, ⟨[], 5618625683912324853701642103898398248745324816485601140827, 5947⟩)], []⟩),
  (223, ⟨0, 13, [(4, ⟨[30431], 1, 0⟩), (6, ⟨[1709, 5076443], 1, 0⟩), (10, ⟨[], 636596037809183, 1524⟩), (12, ⟨[], 192301713437249830660141039, 2706⟩)], []⟩),
  (479, ⟨1, 6, [(2, ⟨[5347], 1, 0⟩), (4, ⟨[52753304641], 1, 0⟩)], []⟩),
  (607, ⟨0, 4, [], []⟩),
  (863, ⟨0, 3, [], []⟩),
  (991, ⟨1, 21, [(6, ⟨[85581973], 11078936989, 1034⟩), (10, ⟨[3614552054510785497940517237], 1, 0⟩), (12, ⟨[76245442970561142995885817173227], 1, 0⟩), (16, ⟨[], 447252277644063885250270822477529928428173, 4289⟩), (18, ⟨[], 4453801665849590448512230498737182143291673202554399, 5318⟩)], [(113, 5719)]⟩),
  (1439, ⟨0, 2, [], []⟩),
  (1567, ⟨0, 2, [], []⟩),
  (1759, ⟨0, 2, [], []⟩),
  (1823, ⟨0, 2, [], []⟩),
  (1951, ⟨0, 2, [], []⟩),
  (5023, ⟨0, 1, [], [(953, 94)]⟩),
  (5279, ⟨0, 2, [], [(67, 660)]⟩),
  (30431, ⟨0, 5, [], [(223, 2114)]⟩),
  (264031, ⟨0, 7, [(6, ⟨[], 1424488850227247544360408089, 2796⟩)], [(13, 3552)]⟩),
  (598303, ⟨0, 1, [], [(773, 282)]⟩),
  (19481464031, ⟨0, 2, [], [(727, 1598)]⟩),
  (13625956967612438879, ⟨0, 1, [], [(241, 347)]⟩),
  (43713986862401934971169718340891095138399, ⟨0, 1, [], [(181, 1350)]⟩)]

private def bucket32 : List (ℕ × Row) := []

private def bucket33 : List (ℕ × Row) := [(97, ⟨138, 34, [(4, ⟨[262321], 1, 0⟩), (6, ⟨[20241187, 967], 1, 0⟩), (10, ⟨[837197335075000483], 1, 0⟩), (12, ⟨[8224356155341457], 1, 0⟩), (16, ⟨[62065212901958868055012327674641], 1, 0⟩), (18, ⟨[], 27246376531261652103280501613899, 3237⟩), (22, ⟨[], 1099969889942338651814361473424613507172281, 4329⟩), (24, ⟨[262321], 1, 0⟩), (28, ⟨[], 43063473855579661053230277441618438645892773629932925021, 5729⟩), (30, ⟨[], 405184225507149030849843680448187889219205107084038891522687, 6138⟩)], []⟩),
  (353, ⟨1, 8, [(2, ⟨[6577], 1, 0⟩), (4, ⟨[3706621], 1, 0⟩), (6, ⟨[1940350890330343], 1, 0⟩)], []⟩),
  (673, ⟨1, 6, [(4, ⟨[], 192811, 544⟩)], [(1601, 717)]⟩),
  (929, ⟨0, 3, [(2, ⟨[5503], 1, 0⟩)], []⟩),
  (1249, ⟨1, 8, [(4, ⟨[], 2435553122501, 1275⟩), (6, ⟨[], 385458588480743, 1502⟩)], [(83, 2038)]⟩),
  (1697, ⟨0, 2, [], []⟩),
  (1889, ⟨0, 2, [], []⟩),
  (2017, ⟨1, 6, [(4, ⟨[], 617341, 596⟩)], [(79, 1658)]⟩),
  (3041, ⟨1, 4, [(2, ⟨[], 9250723, 717⟩)], [(151, 1230)]⟩),
  (6689, ⟨0, 5, [(4, ⟨[], 2002210411294021, 1575⟩)], [(83, 1764)]⟩),
  (8161, ⟨0, 7, [(6, ⟨[], 295470063999360671787367, 2416⟩)], [(83, 2744)]⟩),
  (13537, ⟨0, 3, [], [(419, 1097)]⟩),
  (384481, ⟨0, 4, [], [(17293, 2349)]⟩),
  (1396513, ⟨0, 4, [], [(83, 2274)]⟩),
  (1806113, ⟨2, 4, [(2, ⟨[], 171686630257, 1156⟩)], [(11, 2487)]⟩),
  (2961121, ⟨0, 2, [], [(317, 1125)]⟩),
  (14864609, ⟨0, 5, [(4, ⟨[], 38412134293819317956818211, 2634⟩)], [(151, 3615)]⟩),
  (39449441, ⟨1, 5, [(2, ⟨[140521], 1, 0⟩)], [(79, 3845)]⟩),
  (917087137, ⟨0, 6, [(1, ⟨[], 28729, 459⟩), (4, ⟨[], 707363113097541065394066657400343621, 3691⟩)], [(31, 5707)]⟩),
  (3276517921, ⟨0, 4, [], [(239, 3211)]⟩),
  (372649725281, ⟨0, 3, [(2, ⟨[], 303868310180256937099, 2109⟩)], [(10303, 2655)]⟩),
  (9468940004449, ⟨0, 2, [], [(13, 2110)]⟩),
  (23971944503021153, ⟨0, 2, [], [(109, 2951)]⟩),
  (50544702849929377, ⟨0, 2, [], [(11, 2878)]⟩),
  (703207451121161180833, ⟨0, 1, [], [(331, 805)]⟩),
  (8170509011431363408568150369, ⟨0, 1, [], [(13, 1421)]⟩),
  (298001434996696772340986314384801, ⟨0, 1, [], [(107, 1852)]⟩),
  (568972471024107865287021434301977158534824481, ⟨0, 1, [], [(31, 1902)]⟩)]

private def bucket34 : List (ℕ × Row) := []

private def bucket35 : List (ℕ × Row) := [(163, ⟨0, 19, [(4, ⟨[1301, 1601], 1, 0⟩), (6, ⟨[18871143464293], 1, 0⟩), (10, ⟨[579189657172292026411], 1, 0⟩), (12, ⟨[], 353935270032444417543418921, 2734⟩), (16, ⟨[], 1045385229073696091726753742628399, 3400⟩), (18, ⟨[], 6638186796150908519200060724906649994573, 4100⟩)], []⟩),
  (227, ⟨1, 13, [(2, ⟨[709], 1, 0⟩), (4, ⟨[2666986681], 1, 0⟩), (6, ⟨[947963087], 1, 0⟩), (8, ⟨[709], 1, 0⟩), (10, ⟨[], 61879224489115597301, 2038⟩), (12, ⟨[], 63305062436853931201, 2039⟩)], []⟩),
  (419, ⟨1, 6, [(2, ⟨[13537], 1, 0⟩), (4, ⟨[996625831], 1, 0⟩)], []⟩),
  (547, ⟨0, 5, [(4, ⟨[], 208097431, 856⟩)], []⟩),
  (739, ⟨0, 4, [], []⟩),
  (1123, ⟨0, 2, [], []⟩),
  (1187, ⟨0, 2, [], []⟩),
  (1571, ⟨0, 2, [], []⟩),
  (1699, ⟨0, 4, [], [(1301, 753)]⟩),
  (2083, ⟨0, 4, [], [(449, 980)]⟩),
  (2531, ⟨0, 6, [], [(107, 1595)]⟩),
  (5347, ⟨0, 3, [], [(479, 877)]⟩),
  (15971, ⟨0, 7, [(6, ⟨[], 16596627690138319525731877, 2597⟩)], [(443, 2734)]⟩),
  (32099, ⟨0, 3, [], [(167, 1149)]⟩),
  (20241187, ⟨0, 6, [(4, ⟨[], 1120844070837654791899961, 2476⟩)], [(97, 3989)]⟩),
  (47691619, ⟨0, 5, [(4, ⟨[], 20610785844495600149807387611, 2915⟩)], [(23, 3449)]⟩),
  (52379047267, ⟨0, 3, [], [(61, 3346)]⟩),
  (465900166691, ⟨0, 2, [], [(179, 2443)]⟩),
  (555085255645420259, ⟨0, 3, [], [(113, 3973)]⟩),
  (837197335075000483, ⟨0, 3, [], [(97, 4927)]⟩),
  (25061845458479893445539, ⟨0, 2, [], [(131, 3031)]⟩),
  (3016442826067111579027810742400547, ⟨0, 1, [], [(5113, 449)]⟩)]

private def bucket36 : List (ℕ × Row) := []

private def bucket37 : List (ℕ × Row) := [(37, ⟨14189, 29, [(4, ⟨[4271], 1, 0⟩), (6, ⟨[37140797], 1, 0⟩), (10, ⟨[1855860368209], 1, 0⟩), (12, ⟨[6765811783780036261], 1, 0⟩), (16, ⟨[], 20685514809952653407837, 2298⟩), (18, ⟨[], 17359221971967836881896586927, 2908⟩), (22, ⟨[], 692212272557557726349195515994581, 3381⟩), (24, ⟨[4271], 1, 0⟩), (28, ⟨[], 358254435586854489522308696526647569025677, 4279⟩)], []⟩),
  (101, ⟨1710, 25, [(2, ⟨[10303], 1, 0⟩), (6, ⟨[15100497917], 1, 0⟩), (8, ⟨[10303], 1, 0⟩), (10, ⟨[2585122674619], 1876403, 646⟩), (12, ⟨[60919], 2891083442729, 1283⟩), (16, ⟨[], 495524866683236613273561451103, 3057⟩), (18, ⟨[], 170902383709652215219813338051451, 3319⟩), (20, ⟨[10303], 1, 0⟩), (22, ⟨[2674814932656234398364682705905741356866709], 1, 0⟩)], []⟩),
  (229, ⟨1, 15, [(4, ⟨[251101831], 1, 0⟩), (6, ⟨[215227848907], 1, 0⟩), (10, ⟨[398341412240537151131351], 1, 0⟩), (12, ⟨[], 20889421999306008742479178021, 2916⟩)], [(53, 728)]⟩),
  (293, ⟨1, 10, [(2, ⟨[86143], 1, 0⟩), (4, ⟨[412891], 1, 0⟩), (6, ⟨[2197609], 6718489, 703⟩), (8, ⟨[86143], 1, 0⟩)], []⟩),
  (421, ⟨0, 6, [], []⟩),
  (613, ⟨0, 4, [], []⟩),
  (677, ⟨0, 4, [(2, ⟨[459007], 1, 0⟩)], []⟩),
  (997, ⟨0, 7, [(4, ⟨[], 461955121, 892⟩), (6, ⟨[], 983120539989861547, 1852⟩)], [(1301, 1472)]⟩),
  (1061, ⟨0, 3, [], []⟩),
  (1381, ⟨0, 2, [], []⟩),
  (1637, ⟨0, 2, [], []⟩),
  (8933, ⟨1, 4, [(2, ⟨[], 2574433, 660⟩)], [(137, 1423)]⟩),
  (13093, ⟨1, 4, [], [(1289, 1698)]⟩),
  (19301, ⟨0, 8, [(6, ⟨[], 1782803049176515245950183, 2497⟩)], [(167, 3214)]⟩),
  (88741, ⟨0, 5, [], [(17, 2544)]⟩),
  (77053541, ⟨0, 1, [], [(577, 27)]⟩),
  (3158528101, ⟨0, 2, [], [(11, 1672)]⟩),
  (11488911589, ⟨0, 2, [], [(233, 1469)]⟩),
  (12936304421, ⟨0, 2, [], [(337, 1347)]⟩),
  (18871143464293, ⟨0, 3, [], [(163, 2851)]⟩),
  (6115909044841454629, ⟨0, 2, [], [(11, 2657)]⟩),
  (6765811783780036261, ⟨0, 2, [], [(37, 2785)]⟩),
  (243270318891483838103593381595151809701, ⟨0, 1, [], [(19, 1028)]⟩)]

private def bucket38 : List (ℕ × Row) := []

private def bucket39 : List (ℕ × Row) := [(103, ⟨144, 31, [(4, ⟨[10332211], 1, 0⟩), (6, ⟨[585604027], 1, 0⟩), (10, ⟨[24837228904511], 27457, 457⟩), (12, ⟨[313], 4599804903375193615897, 2230⟩), (16, ⟨[], 9531993265696373376448650946993, 3190⟩), (18, ⟨[1719123581448138027562643544243028633], 1, 0⟩), (22, ⟨[], 382096079363662483730835826588152283, 3664⟩), (24, ⟨[10332211], 1, 0⟩), (28, ⟨[], 1493658648664006489393998788649990081056477, 4343⟩), (30, ⟨[], 2451059162083676616472308112358774921203735525684331027359273, 6218⟩)], []⟩),
  (167, ⟨1, 18, [(2, ⟨[28057], 1, 0⟩), (4, ⟨[19301], 1, 0⟩), (6, ⟨[31130721917], 1, 0⟩), (8, ⟨[28057], 1, 0⟩), (10, ⟨[32099], 1940599, 647⟩), (12, ⟨[], 473375783427855652553947921, 2747⟩), (14, ⟨[28057], 1, 0⟩), (16, ⟨[], 67575223230561311592283823, 2659⟩)], []⟩),
  (359, ⟨1, 8, [(4, ⟨[16656709681], 1, 0⟩), (6, ⟨[1303], 1, 0⟩)], []⟩),
  (487, ⟨0, 5, [(4, ⟨[2573621], 1, 0⟩)], []⟩),
  (743, ⟨1, 4, [(2, ⟨[552793], 1, 0⟩)], []⟩),
  (1063, ⟨0, 4, [], [(719, 356)]⟩),
  (1319, ⟨0, 2, [], []⟩),
  (1447, ⟨0, 2, [], []⟩),
  (1511, ⟨0, 2, [], []⟩),
  (1831, ⟨0, 2, [], []⟩),
  (2791, ⟨0, 5, [], [(5581, 1355)]⟩),
  (126631, ⟨0, 2, [], [(389, 681)]⟩),
  (996625831, ⟨0, 1, [], [(419, 540)]⟩),
  (1750258119644519, ⟨0, 2, [], [(79, 2634)]⟩),
  (1940350890330343, ⟨0, 1, [], [(353, 340)]⟩),
  (47834644354838156839, ⟨0, 2, [], [(127, 3047)]⟩),
  (2519545342349331183143, ⟨0, 2, [], [(13, 2368)]⟩),
  (362759437743508955104646759, ⟨0, 1, [], [(61, 1448)]⟩)]

private def bucket40 : List (ℕ × Row) := []

private def bucket41 : List (ℕ × Row) := [(41, ⟨11699, 32, [(2, ⟨[1723], 1, 0⟩), (6, ⟨[113229229], 1, 0⟩), (8, ⟨[1723], 1, 0⟩), (10, ⟨[4499415031], 1, 0⟩), (12, ⟨[17615988547], 110969, 519⟩), (16, ⟨[], 65353006687519380705093457, 2658⟩), (18, ⟨[], 8759939737000245511941799, 2568⟩), (20, ⟨[1723], 1, 0⟩), (22, ⟨[], 310433594228487172056958000515803743, 3654⟩), (26, ⟨[1723], 1, 0⟩), (28, ⟨[], 71613420061852753096102806653829320929859, 4207⟩), (30, ⟨[], 6645547020165572320541862496329566324277124747, 4718⟩)], []⟩),
  (233, ⟨0, 12, [(4, ⟨[95483851], 1, 0⟩), (6, ⟨[11488911589], 1, 0⟩), (10, ⟨[], 20592037022359530080981, 2297⟩)], []⟩),
  (617, ⟨1, 8, [(2, ⟨[3931], 1, 0⟩), (4, ⟨[], 145159381141, 1149⟩)], [(31, 1213)]⟩),
  (809, ⟨0, 3, [], []⟩),
  (937, ⟨0, 3, [], []⟩),
  (1129, ⟨0, 2, [], []⟩),
  (1193, ⟨0, 2, [], []⟩),
  (1321, ⟨0, 2, [], []⟩),
  (2857, ⟨0, 4, [], [(139, 1070)]⟩),
  (4969, ⟨0, 1, [], [(53, 213)]⟩),
  (140521, ⟨0, 5, [], [(39449441, 2230)]⟩),
  (156841, ⟨0, 8, [(6, ⟨[], 14885395730097038452031960789647, 3210⟩)], [(11411291417, 4001)]⟩),
  (2197609, ⟨0, 1, [], [(293, 91)]⟩),
  (3500201, ⟨1, 10, [(2, ⟨[28411], 238639, 553⟩), (6, ⟨[], 1838899655129319885229541111772954904207, 4043⟩), (8, ⟨[28411], 1, 0⟩)], [(43, 6598)]⟩),
  (87683177, ⟨1, 4, [(2, ⟨[], 309804289, 874⟩)], [(139, 2563)]⟩),
  (201261481, ⟨0, 3, [], [(691, 2510)]⟩),
  (73467869634582697, ⟨0, 1, [], [(647, 1390)]⟩)]

private def bucket42 : List (ℕ × Row) := []

private def bucket43 : List (ℕ × Row) := [(43, ⟨9003, 42, [(4, ⟨[3500201], 1, 0⟩), (10, ⟨[3664405207], 6038099, 698⟩), (12, ⟨[40911050578149780601], 1, 0⟩), (16, ⟨[647], 216177342546567307679383, 2403⟩), (18, ⟨[46399], 2137444528747943, 1578⟩), (22, ⟨[], 884148445987561332939645066201750893, 3701⟩), (24, ⟨[3500201], 1, 0⟩), (28, ⟨[], 1017855896372638698662525606765955653113, 4017⟩), (30, ⟨[], 1461890523671284075011765886003354761707899297, 4651⟩), (36, ⟨[], 65325623877055709952347792740871875927457800749857638861801, 6056⟩), (40, ⟨[], 17799897046027093188873562299377182616774420711039614696609883, 6307⟩)], []⟩),
  (107, ⟨1200, 25, [(4, ⟨[627091], 1, 0⟩), (6, ⟨[1214826131], 1, 0⟩), (10, ⟨[2531], 1170978015274541, 1551⟩), (12, ⟨[131], 17354493736051281660371, 2290⟩), (16, ⟨[298001434996696772340986314384801], 1, 0⟩), (18, ⟨[], 1458367844971174212254357, 2488⟩), (22, ⟨[], 447219798394099649308051042990396148865680557, 4598⟩), (24, ⟨[627091], 1, 0⟩)], []⟩),
  (491, ⟨0, 5, [(2, ⟨[6529], 1, 0⟩)], []⟩),
  (619, ⟨0, 4, [], []⟩),
  (683, ⟨0, 4, [], []⟩),
  (811, ⟨0, 4, [], [(941, 104)]⟩),
  (1259, ⟨0, 2, [], []⟩),
  (1451, ⟨0, 2, [], []⟩),
  (1579, ⟨0, 2, [], []⟩),
  (95531, ⟨0, 6, [], [(173, 3063)]⟩),
  (579883, ⟨0, 5, [(4, ⟨[], 535895119452349418771, 2134⟩)], [(761, 2610)]⟩),
  (93853931, ⟨1, 4, [(2, ⟨[628561], 1, 0⟩)], [(179, 2922)]⟩),
  (150332843, ⟨0, 5, [(2, ⟨[127473943], 840241, 610⟩), (4, ⟨[], 510758361936547368035080662373801, 3368⟩)], [(31, 3860)]⟩),
  (13739597803, ⟨0, 1, [], [(317, 593)]⟩),
  (805243954219, ⟨0, 2, [], [(59, 1337)]⟩),
  (4242586390571, ⟨0, 2, [], [(61, 2587)]⟩),
  (32528030679467, ⟨0, 2, [], [(313, 2440)]⟩),
  (61852291453291, ⟨0, 1, [], [(5107, 259)]⟩),
  (663625564212139, ⟨0, 2, [], [(92882357, 2080)]⟩),
  (579189657172292026411, ⟨0, 1, [], [(163, 1910)]⟩),
  (303309617049998388989376043, ⟨0, 1, [], [(11, 1550)]⟩),
  (607127818287731321660577427051, ⟨0, 1, [], [(61, 1068)]⟩),
  (76245442970561142995885817173227, ⟨0, 1, [], [(991, 2596)]⟩),
  (291173513911804236660449587340421782827, ⟨0, 1, [], [(137, 985)]⟩)]

private def bucket44 : List (ℕ × Row) := []

private def bucket45 : List (ℕ × Row) := [(109, ⟨1266, 24, [(4, ⟨[24061], 1, 0⟩), (6, ⟨[53306107], 1, 0⟩), (10, ⟨[23971944503021153], 1, 0⟩), (12, ⟨[], 2838707974206810175409941, 2518⟩), (16, ⟨[400706797255068758036954693985521], 1, 0⟩), (18, ⟨[], 2664128404134007786366568953129253, 3442⟩), (22, ⟨[], 17292468164115937822775139251397028589, 3834⟩)], []⟩),
  (173, ⟨2, 17, [(2, ⟨[30103], 1, 0⟩), (4, ⟨[95531], 1, 0⟩), (6, ⟨[3144079], 8576317, 713⟩), (8, ⟨[30103], 1, 0⟩), (10, ⟨[1050148826719336195721], 1, 0⟩), (12, ⟨[], 4604380875173944579871833, 2539⟩), (14, ⟨[30103], 1, 0⟩), (16, ⟨[], 576601210794774030777521445754267, 3373⟩)], []⟩),
  (557, ⟨0, 5, [(4, ⟨[96427561501], 1, 0⟩)], []⟩),
  (877, ⟨0, 3, [], []⟩),
  (941, ⟨1, 3, [(2, ⟨[811], 1, 0⟩)], []⟩),
  (1069, ⟨0, 3, [], []⟩),
  (1453, ⟨1, 8, [(4, ⟨[], 108787149781, 1136⟩), (6, ⟨[], 805939352429, 1226⟩)], [(131, 2004)]⟩),
  (1709, ⟨2, 4, [(2, ⟨[], 2922391, 665⟩)], [(223, 948)]⟩),
  (1901, ⟨0, 2, [], []⟩),
  (2861, ⟨1, 11, [(2, ⟨[430957], 1, 0⟩), (6, ⟨[], 548604002128702866067, 2135⟩), (8, ⟨[430957], 1, 0⟩), (10, ⟨[], 145281354936331105117552100448187, 3312⟩)], [(149, 3739)]⟩),
  (4013, ⟨0, 7, [(4, ⟨[23582627392631], 1, 0⟩), (6, ⟨[], 21303413155417, 1372⟩)], [(53, 2289)]⟩),
  (19501, ⟨0, 2, [], [(503, 804)]⟩),
  (60589, ⟨0, 1, [], [(887, 154)]⟩),
  (430957, ⟨0, 6, [(4, ⟨[], 34493460386459413395101, 2320⟩)], [(2861, 3246)]⟩),
  (3409261, ⟨0, 1, [], [(467, 349)]⟩),
  (113229229, ⟨0, 6, [(4, ⟨[], 14943128090790341631100983283831, 3210⟩)], [(41, 4373)]⟩),
  (2699538733, ⟨0, 1, [], [(17, 332)]⟩),
  (5908670381, ⟨1, 4, [(2, ⟨[], 456651611803531, 1509⟩)], [(277, 3587)]⟩),
  (19408913261, ⟨0, 1, [], [(373, 766)]⟩),
  (5695679040941, ⟨0, 2, [], [(30103, 1657)]⟩),
  (126867415853933, ⟨0, 4, [(2, ⟨[98744424573342927503113021], 1, 0⟩)], [(67, 5163)]⟩),
  (54865148032607481054509, ⟨0, 1, [], [(257, 138)]⟩),
  (751410597400064602523400427092397, ⟨0, 2, [], [(67, 4659)]⟩)]

private def bucket46 : List (ℕ × Row) := []

private def bucket47 : List (ℕ × Row) := [(47, ⟨14538, 2, [], []⟩),
  (239, ⟨0, 17, [(2, ⟨[3019], 1, 0⟩), (4, ⟨[3276517921], 1, 0⟩), (8, ⟨[3019], 1, 0⟩), (10, ⟨[26550464126812634441687], 1, 0⟩), (12, ⟨[], 1505656684590852648797983, 2489⟩), (14, ⟨[3019], 1, 0⟩), (16, ⟨[], 6694812798227075092224509037320167793, 3792⟩)], [(367, 1318)]⟩),
  (367, ⟨2, 36, [(4, ⟨[5885051, 281], 1, 0⟩), (6, ⟨[233437, 92882357], 1, 0⟩), (10, ⟨[1783], 24928392738061853664119, 2306⟩), (12, ⟨[112954068984392784784168156157], 1, 0⟩), (16, ⟨[239], 454406051013462760838522105594576896399, 3980⟩), (18, ⟨[], 14627635688583596304904549227422284256181294097, 4754⟩), (22, ⟨[], 265361792655217113569180781344050306870668083763495831857, 5810⟩), (24, ⟨[5885051], 1, 0⟩), (28, ⟨[], 131492134527525779887434804052965417280162531909825653333340702499851, 7014⟩), (30, ⟨[], 127863386520469286050296750921165585890430098572539918150756136031275240019, 7631⟩), (34, ⟨[5885051], 1, 0⟩)], [(83, 7772)]⟩),
  (431, ⟨0, 6, [], []⟩),
  (751, ⟨0, 4, [], [(569, 47)]⟩),
  (1327, ⟨0, 2, [], []⟩),
  (1583, ⟨0, 2, [], []⟩),
  (4271, ⟨1, 12, [(2, ⟨[277, 331], 1, 0⟩), (8, ⟨[277], 1, 0⟩), (10, ⟨[], 1580041359719490877472554303, 2800⟩)], [(37, 4119)]⟩),
  (9391, ⟨0, 1, [], [(983, 69)]⟩),
  (11503, ⟨0, 3, [], [(467, 917)]⟩),
  (249561007, ⟨0, 1, [], [(15797, 207)]⟩),
  (398137391, ⟨0, 2, [], [(257, 1675)]⟩),
  (3703062191, ⟨0, 1, [], [(449, 416)]⟩),
  (153436090543, ⟨0, 3, [], [(73, 3492)]⟩),
  (1890149702927663, ⟨0, 4, [], [(67, 6212)]⟩)]

private def bucket48 : List (ℕ × Row) := []

private def bucket49 : List (ℕ × Row) := [(113, ⟨1, 29, [(2, ⟨[991], 1, 0⟩), (4, ⟨[59581, 251], 1, 0⟩), (8, ⟨[991], 1, 0⟩), (10, ⟨[555085255645420259], 1, 0⟩), (12, ⟨[68147], 802198966531, 1225⟩), (14, ⟨[991], 1, 0⟩), (16, ⟨[], 566356365970842946503877118579, 3063⟩), (18, ⟨[], 9104841786285852222140180721263281123, 3806⟩), (22, ⟨[1484520425576434196455942238665054573307722183], 1, 0⟩), (24, ⟨[59581], 1, 0⟩), (26, ⟨[991], 1, 0⟩), (28, ⟨[], 3090699901812715724400209560241181333420642869189106280381, 5920⟩)], []⟩),
  (241, ⟨2, 12, [(6, ⟨[63113], 3117376319, 977⟩), (10, ⟨[13625956967612438879], 1, 0⟩)], []⟩),
  (433, ⟨1, 10, [(4, ⟨[1768661], 1, 0⟩), (6, ⟨[], 1706822489, 950⟩)], [(30941, 1031)]⟩),
  (881, ⟨1, 3, [(2, ⟨[40897], 1, 0⟩)], []⟩),
  (1009, ⟨0, 3, [], []⟩),
  (1201, ⟨0, 2, [], []⟩),
  (1777, ⟨0, 2, [], []⟩),
  (2161, ⟨0, 3, [], [(593, 579)]⟩),
  (6449, ⟨0, 1, [], [(139, 10)]⟩),
  (6577, ⟨0, 4, [], [(353, 1423)]⟩),
  (33457, ⟨0, 1, [], [(659, 452)]⟩),
  (262321, ⟨1, 11, [(1, ⟨[4231], 1, 0⟩), (6, ⟨[197], 85888626950341377279671, 2361⟩), (10, ⟨[], 920352797740949236348338921720525914292584563211, 4939⟩)], [(97, 6194)]⟩),
  (830833, ⟨1, 8, [(4, ⟨[], 1397336797170807890641, 2177⟩), (6, ⟨[], 328914448003502041859441764822572343, 3657⟩)], [(911, 4694)]⟩),
  (34770289, ⟨0, 3, [], [(443, 1863)]⟩),
  (52274161, ⟨0, 1, [], [(463, 364)]⟩),
  (2662289521, ⟨0, 1, [], [(193, 113)]⟩),
  (4802611441, ⟨0, 2, [], [(263, 1609)]⟩),
  (16656709681, ⟨0, 1, [], [(359, 845)]⟩),
  (1750240756974145601201, ⟨0, 1, [], [(24061, 1485)]⟩),
  (141451988078598368963321713, ⟨0, 2, [], [(151, 4517)]⟩),
  (400706797255068758036954693985521, ⟨0, 1, [], [(109, 1652)]⟩),
  (59416196556663663338167408436938801, ⟨0, 1, [], [(149, 967)]⟩),
  (137141688616858069571325203831551601, ⟨0, 1, [], [(157, 690)]⟩),
  (1334330052880007782765169510725896497, ⟨0, 1, [], [(181, 1830)]⟩)]

private def bucket50 : List (ℕ × Row) := []

private def bucket51 : List (ℕ × Row) := [(179, ⟨0, 17, [(4, ⟨[93853931], 1, 0⟩), (6, ⟨[465900166691], 1, 0⟩), (10, ⟨[], 1476506973452541937787, 2180⟩), (12, ⟨[], 13773436437177678648842599, 2588⟩), (16, ⟨[], 8614271778343053099690062630693, 3185⟩)], []⟩),
  (307, ⟨1, 20, [(4, ⟨[1051], 1, 0⟩), (6, ⟨[1274564409623], 1, 0⟩), (10, ⟨[], 324394040976417398686459, 2421⟩), (12, ⟨[], 20390887542170848365521, 2297⟩), (16, ⟨[], 22053675034602274485575902995876173, 3536⟩), (18, ⟨[], 588718532815098710796479125910413985451482557, 4610⟩)], [(17, 2806)]⟩),
  (499, ⟨0, 5, [(4, ⟨[55918991], 1, 0⟩)], []⟩),
  (563, ⟨1, 5, [(2, ⟨[10243], 1, 0⟩), (4, ⟨[100648118041], 1, 0⟩)], []⟩),
  (691, ⟨0, 17, [(6, ⟨[201261481], 88523, 509⟩), (10, ⟨[], 24854751785966517721989384461, 2924⟩), (12, ⟨[], 11867671737515078848413213281823433, 3508⟩), (16, ⟨[], 6107647843075281563923824418421953565086099, 4406⟩)], [(89, 3827)]⟩),
  (883, ⟨1, 8, [(4, ⟨[], 55327652971, 1106⟩)], [(199, 1574)]⟩),
  (947, ⟨0, 3, [], []⟩),
  (1459, ⟨0, 2, [], []⟩),
  (1523, ⟨0, 2, [], []⟩),
  (1907, ⟨0, 2, [], []⟩),
  (5107, ⟨0, 5, [(4, ⟨[61852291453291], 1, 0⟩)], [(311, 1700)]⟩),
  (68147, ⟨0, 5, [(4, ⟨[], 21567178880816699161, 1990⟩)], [(113, 2311)]⟩),
  (319411, ⟨0, 8, [], [(137, 4165)]⟩),
  (4534771, ⟨0, 2, [], [(2129, 908)]⟩),
  (5229043, ⟨0, 6, [(4, ⟨[], 4951217315114730776265551, 2543⟩)], [(13, 4263)]⟩),
  (10332211, ⟨0, 8, [], [(103, 5758)]⟩),
  (160174771, ⟨0, 1, [], [(257, 669)]⟩),
  (15954977651, ⟨0, 2, [], [(647, 1988)]⟩),
  (30223862073379814571187, ⟨0, 2, [], [(5581, 3983)]⟩)]

private def bucket52 : List (ℕ × Row) := []

private def bucket53 : List (ℕ × Row) := [(53, ⟨6211, 39, [(4, ⟨[5581], 1, 0⟩), (6, ⟨[778986167], 1, 0⟩), (10, ⟨[178250690949465223], 1, 0⟩), (12, ⟨[11681692691969], 3297113, 671⟩), (16, ⟨[4013], 121936356626073149, 1759⟩), (18, ⟨[229], 48462152114082501880441639027, 2954⟩), (22, ⟨[4969], 370555349068349587926562507, 2736⟩), (24, ⟨[5581], 1, 0⟩), (28, ⟨[], 557561594627818128454615555736113703293876861, 4607⟩), (30, ⟨[5451909197716512648567801549394409749475252856973123], 1, 0⟩), (34, ⟨[5581], 1, 0⟩), (36, ⟨[], 120838084300705448509353018182383428941167922570541284445173581, 6393⟩)], []⟩),
  (181, ⟨1, 24, [(6, ⟨[4338835663], 1, 0⟩), (10, ⟨[52198426022458982993], 1, 0⟩), (12, ⟨[], 1243222805588133145313080453, 2790⟩), (16, ⟨[1334330052880007782765169510725896497], 1, 0⟩), (18, ⟨[43713986862401934971169718340891095138399], 1, 0⟩), (22, ⟨[101773284709396412846629241478530447963663365783], 1, 0⟩)], [(59, 1834)]⟩),
  (373, ⟨0, 7, [(4, ⟨[19408913261], 1, 0⟩), (6, ⟨[93115265278967], 1, 0⟩)], []⟩),
  (757, ⟨1, 8, [(4, ⟨[2521], 62081, 493⟩)], [(59, 1457)]⟩),
  (821, ⟨0, 3, [], []⟩),
  (1013, ⟨0, 3, [(2, ⟨[14071], 1, 0⟩)], []⟩),
  (1973, ⟨1, 4, [(2, ⟨[], 3894703, 678⟩)], [(13, 1028)]⟩),
  (10037, ⟨1, 4, [(2, ⟨[26437], 1, 0⟩)], [(48037081, 1499)]⟩),
  (15797, ⟨1, 3, [(2, ⟨[249561007], 1, 0⟩)], [(11, 1056)]⟩),
  (2573621, ⟨0, 1, [], [(487, 281)]⟩),
  (92882357, ⟨0, 5, [(2, ⟨[663625564212139], 1, 0⟩), (4, ⟨[], 2400884242584364389402805395571, 3128⟩)], [(367, 3774)]⟩),
  (123210869, ⟨0, 2, [], [(131, 1476)]⟩),
  (192750517, ⟨0, 2, [], [(263, 1095)]⟩),
  (1205476469, ⟨0, 2, [], [(157, 1671)]⟩),
  (41284013010997, ⟨0, 2, [], [(571, 2144)]⟩),
  (3614552054510785497940517237, ⟨0, 2, [], [(991, 3233)]⟩)]

private def bucket54 : List (ℕ × Row) := []

private def bucket55 : List (ℕ × Row) := [(311, ⟨1, 9, [(2, ⟨[5107], 1, 0⟩), (6, ⟨[232096537], 1, 0⟩), (8, ⟨[5107], 1, 0⟩)], []⟩),
  (439, ⟨0, 6, [(4, ⟨[37226181521], 1, 0⟩)], [(1049, 18)]⟩),
  (503, ⟨1, 5, [(2, ⟨[19501], 1, 0⟩), (4, ⟨[64141071121], 1, 0⟩)], []⟩),
  (631, ⟨0, 6, [], [(587, 592)]⟩),
  (823, ⟨0, 3, [], []⟩),
  (887, ⟨1, 3, [(2, ⟨[60589], 1, 0⟩)], []⟩),
  (1399, ⟨0, 2, [], []⟩),
  (1783, ⟨1, 15, [(4, ⟨[4849081], 67271, 497⟩), (6, ⟨[32147832919817717593], 1, 0⟩), (10, ⟨[], 1766453229963965970785097323, 2805⟩), (12, ⟨[], 871340454160141838358855861097139, 3392⟩)], [(367, 4629)]⟩),
  (1847, ⟨0, 2, [], []⟩),
  (2551, ⟨0, 6, [], [(3019, 1855)]⟩),
  (14071, ⟨0, 1, [], [(1013, 45)]⟩),
  (60919, ⟨0, 3, [], [(101, 1341)]⟩),
  (778986167, ⟨1, 7, [(2, ⟨[606819449156338057], 1, 0⟩), (4, ⟨[], 33475440309245235533746923537320531, 3555⟩)], [(53, 5882)]⟩),
  (4499415031, ⟨0, 4, [], [(41, 3687)]⟩),
  (23582627392631, ⟨0, 1, [], [(4013, 930)]⟩),
  (93115265278967, ⟨0, 1, [], [(373, 219)]⟩),
  (27935336611728311, ⟨0, 2, [], [(45319, 2021)]⟩),
  (32142180034067960734115528951, ⟨0, 1, [], [(709, 504)]⟩)]

private def bucket56 : List (ℕ × Row) := []

private def bucket57 : List (ℕ × Row) := [(313, ⟨0, 16, [(4, ⟨[875335231], 1, 0⟩), (6, ⟨[32528030679467], 1, 0⟩), (10, ⟨[], 45496715226775242238997, 2333⟩), (12, ⟨[], 68230482393564369051965163217, 2969⟩)], [(103, 1815)]⟩),
  (569, ⟨0, 5, [(4, ⟨[751], 1, 0⟩)], []⟩),
  (761, ⟨1, 11, [(2, ⟨[579883], 1, 0⟩), (6, ⟨[], 28059705349957, 1384⟩), (8, ⟨[579883], 1, 0⟩), (10, ⟨[], 3664337015205264482921, 2220⟩)], [(67, 2312)]⟩),
  (953, ⟨0, 3, [(2, ⟨[5023], 1, 0⟩)], []⟩),
  (1657, ⟨0, 2, [], []⟩),
  (1721, ⟨0, 2, [], []⟩),
  (1913, ⟨0, 2, [], []⟩),
  (5113, ⟨1, 12, [(4, ⟨[13080080081], 1, 0⟩), (6, ⟨[10768274427527], 14686393, 738⟩), (10, ⟨[3016442826067111579027810742400547], 1, 0⟩)], [(71, 4256)]⟩),
  (11257, ⟨0, 1, [], [(3019, 184)]⟩),
  (18041, ⟨0, 9, [(6, ⟨[], 231220111734218208743, 2097⟩)], [(13, 3789)]⟩),
  (70841, ⟨1, 4, [(2, ⟨[], 5018518123, 998⟩)], [(19, 2020)]⟩),
  (222841, ⟨0, 4, [], [(709, 1805)]⟩),
  (461561, ⟨0, 4, [], [(73, 1866)]⟩),
  (704761, ⟨0, 1, [], [(839, 204)]⟩),
  (2180921, ⟨0, 2, [], [(331, 972)]⟩),
  (4849081, ⟨0, 5, [], [(1783, 3138)]⟩),
  (2666986681, ⟨0, 3, [], [(227, 2056)]⟩),
  (40911050578149780601, ⟨0, 3, [], [(43, 5209)]⟩)]

private def bucket58 : List (ℕ × Row) := []

private def bucket59 : List (ℕ × Row) := [(59, ⟨8619, 18, [(2, ⟨[3541], 1, 0⟩), (4, ⟨[181, 151], 1, 0⟩), (6, ⟨[757, 4691], 1, 0⟩), (8, ⟨[3541], 1, 0⟩), (10, ⟨[805243954219], 1, 0⟩), (12, ⟨[1809873235795386729241], 1, 0⟩), (14, ⟨[3541], 1, 0⟩), (16, ⟨[361353204962363828785531], 1, 0⟩)], []⟩),
  (251, ⟨0, 12, [(2, ⟨[1471], 1, 0⟩), (6, ⟨[251059142817757], 1, 0⟩), (8, ⟨[1471], 1, 0⟩), (10, ⟨[], 996485371546731729076261, 2471⟩)], [(113, 167)]⟩),
  (379, ⟨1, 7, [(4, ⟨[45869891], 1, 0⟩)], []⟩),
  (443, ⟨1, 16, [(4, ⟨[15971], 219721, 550⟩), (6, ⟨[34770289], 217869037, 858⟩), (10, ⟨[], 4648227196802681694379, 2231⟩), (12, ⟨[4404360096179607343163757878077], 1, 0⟩)], [(67, 2844)]⟩),
  (571, ⟨0, 14, [(6, ⟨[41284013010997], 1, 0⟩), (10, ⟨[], 8808628862455349608700119, 2568⟩), (12, ⟨[], 3309226438105732213448334229, 2833⟩)], [(31, 1751), (461, 937)]⟩),
  (827, ⟨0, 3, [(2, ⟨[684757], 1, 0⟩)], []⟩),
  (1019, ⟨0, 3, [], []⟩),
  (1531, ⟨0, 2, [], []⟩),
  (1723, ⟨1, 16, [(4, ⟨[6101], 1445413861, 943⟩), (10, ⟨[], 1767667399325495343379133, 2496⟩), (12, ⟨[], 55226652022619479793648525108175427, 3577⟩)], [(41, 5059)]⟩),
  (1787, ⟨0, 2, [], []⟩),
  (28411, ⟨0, 10, [(6, ⟨[], 18135787117613230353787073, 2601⟩)], [(3500201, 4653)]⟩),
  (5885051, ⟨1, 12, [(6, ⟨[], 1703364002236503286219207021380083513, 3731⟩), (10, ⟨[], 2166579082116958155313646687912286804292154256965297713469662188707, 6831⟩)], [(367, 8049)]⟩),
  (32508283, ⟨0, 3, [], [(1214826131, 1621)]⟩),
  (53306107, ⟨0, 5, [(4, ⟨[], 8074355653340698936673238920201, 3182⟩)], [(109, 3818)]⟩),
  (585604027, ⟨0, 6, [(4, ⟨[], 44869290061550428223518235328061, 3259⟩)], [(103, 5330)]⟩),
  (7960598843, ⟨1, 6, [(2, ⟨[63371133947133537493], 1, 0⟩), (4, ⟨[], 3159638565885970470399839957774658431, 3758⟩)], [(151, 5694)]⟩),
  (2141993519227, ⟨0, 2, [], [(17, 1759)]⟩),
  (2585122674619, ⟨0, 2, [], [(101, 2405)]⟩),
  (3937230404603, ⟨1, 4, [(2, ⟨[], 9536078993286905341, 1954⟩)], [(23, 4632)]⟩),
  (361353204962363828785531, ⟨0, 1, [], [(59, 207)]⟩)]

private def bucket60 : List (ℕ × Row) := []

private def bucket61 : List (ℕ × Row) := [(61, ⟨6964, 24, [(6, ⟨[52379047267], 1, 0⟩), (10, ⟨[4242586390571], 1, 0⟩), (12, ⟨[], 2698588123869212594293, 2206⟩), (16, ⟨[362759437743508955104646759], 1, 0⟩), (18, ⟨[607127818287731321660577427051], 1, 0⟩), (22, ⟨[40957844886377442763169709027626155549], 1, 0⟩)], []⟩),
  (317, ⟨0, 9, [(4, ⟨[2961121], 1, 0⟩), (6, ⟨[13739597803], 1, 0⟩)], []⟩),
  (509, ⟨1, 5, [(2, ⟨[6037], 1, 0⟩), (4, ⟨[6114099671], 1, 0⟩)], []⟩),
  (701, ⟨0, 11, [(2, ⟨[492103], 1, 0⟩), (8, ⟨[492103], 1, 0⟩), (10, ⟨[], 322411222976532914376077399, 2729⟩)], [(19, 2270)]⟩),
  (829, ⟨0, 6, [(4, ⟨[], 93249971, 820⟩)], [(11, 919)]⟩),
  (1021, ⟨0, 3, [], []⟩),
  (1213, ⟨0, 2, [], []⟩),
  (1277, ⟨0, 2, [], []⟩),
  (1597, ⟨0, 2, [], []⟩),
  (1789, ⟨0, 2, [], []⟩),
  (24061, ⟨1, 10, [(6, ⟨[1750240756974145601201], 1, 0⟩)], [(109, 4251)]⟩),
  (59581, ⟨0, 11, [(6, ⟨[], 395890950235806084732638099, 2739⟩), (10, ⟨[], 1420020660872365743337308830210159373429280763, 4649⟩)], [(113, 5115)]⟩),
  (3706621, ⟨0, 2, [], [(353, 881)]⟩),
  (37140797, ⟨1, 5, [(2, ⟨[1609, 51157], 1, 0⟩), (4, ⟨[], 1902851459131659791479107331261, 3118⟩)], [(37, 3786)]⟩),
  (4097920381, ⟨0, 2, [], [(1087, 1534)]⟩),
  (15100497917, ⟨0, 4, [(2, ⟨[228025037356421836807], 1, 0⟩)], [(101, 3903)]⟩),
  (31130721917, ⟨0, 3, [(2, ⟨[], 1990436931425263, 1575⟩)], [(167, 2741)]⟩),
  (98744424573342927503113021, ⟨0, 1, [], [(126867415853933, 2165)]⟩),
  (112954068984392784784168156157, ⟨0, 3, [], [(367, 6390)]⟩),
  (4404360096179607343163757878077, ⟨0, 1, [], [(443, 1034)]⟩)]

private def bucket62 : List (ℕ × Row) := []

private def bucket63 : List (ℕ × Row) := [(127, ⟨191, 24, [(4, ⟨[262209281], 1, 0⟩), (10, ⟨[47834644354838156839], 1, 0⟩), (12, ⟨[], 17745074512381246528093441, 2600⟩), (16, ⟨[], 4616286038541669433183364625464321, 3466⟩), (18, ⟨[], 74456077515638586287814488044114033537, 3900⟩), (22, ⟨[19369349555573971915591022666834837417546889857], 1, 0⟩)], []⟩),
  (191, ⟨1, 15, [(6, ⟨[10627], 183569, 542⟩), (10, ⟨[], 64955127378814706256961, 2349⟩), (12, ⟨[], 1347929376588283529, 1866⟩)], []⟩),
  (383, ⟨1, 7, [(2, ⟨[147073], 1, 0⟩), (4, ⟨[257351], 1, 0⟩), (6, ⟨[24918639887359], 1, 0⟩)], []⟩),
  (1087, ⟨0, 9, [(4, ⟨[4097920381], 1, 0⟩), (6, ⟨[1651113709150307137], 1, 0⟩)], [(257, 2187)]⟩),
  (1151, ⟨0, 2, [], []⟩),
  (1279, ⟨0, 2, [], []⟩),
  (1471, ⟨0, 9, [], [(251, 2422)]⟩),
  (1663, ⟨0, 2, [], []⟩),
  (5503, ⟨0, 1, [], [(929, 115)]⟩),
  (10303, ⟨1, 12, [(4, ⟨[372649725281], 30241, 461⟩), (6, ⟨[], 9419343444813078071359, 2262⟩), (10, ⟨[], 13479666657447977494975605754806702753473, 4132⟩)], [(101, 4755)]⟩),
  (46399, ⟨0, 6, [(4, ⟨[], 4634937078179747201, 1922⟩)], [(43, 2589)]⟩),
  (86143, ⟨0, 4, [], [(293, 1843)]⟩),
  (459007, ⟨0, 1, [], [(677, 422)]⟩),
  (5064511, ⟨0, 4, [], [(283, 2162)]⟩),
  (46753151, ⟨0, 2, [], [(347, 918)]⟩),
  (875335231, ⟨0, 4, [], [(313, 2970)]⟩),
  (502628805631, ⟨0, 3, [], [(89, 3413)]⟩),
  (24837228904511, ⟨0, 3, [], [(103, 4017)]⟩),
  (24918639887359, ⟨0, 1, [], [(383, 163)]⟩)]

def table : Table := #[bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9, bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19, bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29, bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39, bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49, bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59, bucket60, bucket61, bucket62, bucket63]

def support := tableSupport table

lemma coprime : support.Coprime (excluded table) := by decide +kernel

lemma coverage : (List.range 1979).all (smallOK table 105) = true := by decide +kernel

private def validPage (bs : List (ℕ × Row)) := bs.all (fun x => rowOK table known 105 15000 4620 support x.1)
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

lemma checked_rows : (keys table).all (rowOK table known 105 15000 4620 support) = true :=
  ResidualBound.all_keys (t := table) checkedPages

lemma budget : ((keys table).map (weight table)).sum = 343684 := by decide +kernel

end Cover105
end OddPerfectCertificates


open Nat Finset ArithmeticFunction SmallPrimeLedger ResidualBound OddPerfectCertificates
namespace OddPerfectChain

def gift (t : Table) (E n p q a : ℕ) :=
  grant E p (row t p).threshold (n.factorization p) a *
  grant E q (row t q).threshold (n.factorization q) a

lemma gift_ok {t : Table} {E n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (a : ℕ) (ha : a ∈ n.primeFactors) :
    gift t E n p q a = 1 ∨ ((selected (row t a) (n.factorization a)).part = 1 ∧
      gift t E n p q a ∣ sigma 1 (a^n.factorization a) ∧ (gift t E n p q a).Coprime E) := by
  by_cases h : p=a
  · subst a
    simpa only [gift, grant, if_neg (Ne.symm hne), mul_one] using (grant_ok (t := t) (E := E) hp p ha)
  · simpa only [gift, grant, if_neg h, one_mul] using (grant_ok (t := t) (E := E) hq a ha)

lemma product_cost {t : Table} {E n p q : ℕ} (hn : n ≠ 0) (hm : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hd : p ∣ E) (hs : n ≤ 10^1500)
    (paid : (∏ a ∈ n.primeFactors, gift t E n p q a)^31 *
      2^(32*15000) ≤ 2^(343684+4620)*(core t E n)^32) :
    (p^(n.factorization p-(row t p).threshold))^32 *
      (extraFactor E p (row t p).threshold (n.factorization p) *
        extraFactor E q (row t q).threshold (n.factorization q))^31 ≤ allowance := by
  have prodG (a : ℕ) (ha : a ∈ n.primeFactors) :
      (∏ x ∈ n.primeFactors, grant E a (row t a).threshold (n.factorization a) x) =
        extraFactor E a (row t a).threshold (n.factorization a) := by simp [grant,ha]
  simp only [gift,Finset.prod_mul_distrib,prodG p hm,prodG q hq] at paid
  have hal : allowance = ((10:ℕ)^1500)^32 / 2^131696 := by
    unfold allowance
    rw [binpow,binpow,←pow_mul]
  rw [hal]
  apply cancel_energy (x := core t E n) (h := (2:ℕ)^(32*15000)) (b := (2:ℕ)^(343684+4620))
  · exact pow_pos (by decide : 0 < 2) _
  · exact pow_pos (by decide : 0 < 2) _
  · exact paid
  · exact (split_component hn hm hd).trans hs
  · rw [←pow_add]

def grow (E q tq z f : ℕ) : Bool :=
  let s := geomFast q f
  if ¬ s.Coprime 105 ∨ 4 ∣ s then true else decide (z ≤ extraFactor E q tq f)

lemma growth {n E q tq z top : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) (hq : q.Prime) (hd : q ∣ n)
    (size : npowBinRec 1500 10 < npowBinRec (top+1) q)
    (checked : (List.range top).all (fun i => grow E q tq z (i+1)) = true) :
    z ≤ extraFactor E q tq (n.factorization q) := by
  let f := n.factorization q
  have pos := hq.factorization_pos_of_dvd hn.2.ne' hd
  have bound : f ≤ top := by
    by_contra! h
    have hdiv : q^f ∣ n := Nat.ordProj_dvd n q
    rw [binpow,binpow] at size
    exact (not_lt_of_ge hs) (size.trans_le ((Nat.pow_le_pow_right hq.pos h).trans (Nat.le_of_dvd hn.2 hdiv)))
  have hm : f-1 ∈ List.range top := List.mem_range.mpr (by dsimp [f] at *; omega)
  have good := List.all_eq_true.mp checked _ hm
  rw [show f-1+1=f by dsimp [f] at *; omega] at good
  have hsigma : sigma 1 n = 2*n := by
    rw [sigma_one_apply, (perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn]
  have hsum : geomFast q f ∣ 2*n := hsigma ▸ (geomFast_eq hq f ▸ factor_divisor_sum hn.2.ne' hq)
  have cop := ((by decide : Nat.Coprime 2 105).mul_left hc).coprime_dvd_left hsum
  have four : ¬4 ∣ geomFast q f := by
    intro h
    have := h.trans hsum
    obtain ⟨a,ha⟩ := ho
    omega
  simpa only [grow,not_or_intro (not_not.mpr cop) four,if_false,decide_eq_true_eq] using good

open OddPerfectCertificates.Cover105

theorem eliminate {n p q e v tq top z : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hq2 : q ≠ 2)
    (he : 0 < e) (hpB : p ≤ 23815) (ht : (row table p).threshold = v)
    (hu : (row table q).threshold = tq) (forced : q ∣ geomFast p e)
    (size : npowBinRec 1500 10 < npowBinRec (top+1) q)
    (checked : (List.range top).all (fun i => grow (excluded table) q tq z (i+1)) = true)
    (overspend : allowance < (npowBinRec (e-v) p)^32 * (extraFactor (excluded table) p v e * z)^31) :
    n.factorization p ≠ e := by
  intro val
  have pd : p ∣ n := by
    by_contra h
    have z := Nat.factorization_eq_zero_of_not_dvd h
    omega
  have hm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,pd,hn.2.ne'⟩
  have hsigma : sigma 1 n = 2*n := by
    rw [sigma_one_apply, (perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn]
  have hd : q ∣ n := by
    have aux := factor_divisor_sum hn.2.ne' hp
    rw [val, ←geomFast_eq hp,hsigma] at aux
    exact (hq.dvd_mul.mp (forced.trans aux)).resolve_left (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  have hqm := Nat.mem_primeFactors.mpr ⟨hq,hd,hn.2.ne'⟩
  have paid := core_energy (t := table) (k := 15000) (T := 1979) known_prime
    (by decide : Nat.Coprime 2 105) (by decide) (small_tail (by decide) (by decide +kernel))
    coverage checked_rows coprime (by decide) (large_tail (by decide) (by decide +kernel))
    (by decide +kernel) (small_divides table) (key_divides table) budget ho hn hc
    (gift table (excluded table) n p q) (gift_ok hp hq hne)
  have cost := product_cost hn.2.ne' hm hqm (small_divides table p hp.pos hpB) hs paid
  rw [ht,hu,val] at cost
  rw [binpow] at overspend
  have bigger := growth ho hn hs hc hq hd size checked
  exact (not_lt_of_ge cost) (overspend.trans_le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ bigger) 31)))

end OddPerfectChain



open Nat Finset ArithmeticFunction SmallPrimeLedger ResidualBound OddPerfectCertificates OddPerfectCertificates.Cover105

namespace OddPerfectChain

private def witnesses : List LucasRow := [
  ⟨3,2,[2]⟩,
  ⟨5,2,[2, 2]⟩,
  ⟨7,3,[2, 3]⟩,
  ⟨11,2,[2, 5]⟩,
  ⟨13,2,[2, 2, 3]⟩,
  ⟨17,3,[2, 2, 2, 2]⟩,
  ⟨19,2,[2, 3, 3]⟩,
  ⟨23,5,[2, 11]⟩,
  ⟨29,2,[2, 2, 7]⟩,
  ⟨31,3,[2, 3, 5]⟩,
  ⟨37,2,[2, 2, 3, 3]⟩,
  ⟨41,6,[2, 2, 2, 5]⟩,
  ⟨43,3,[2, 3, 7]⟩,
  ⟨47,5,[2, 23]⟩,
  ⟨53,2,[2, 2, 13]⟩,
  ⟨59,2,[2, 29]⟩,
  ⟨61,2,[2, 2, 3, 5]⟩,
  ⟨67,2,[2, 3, 11]⟩,
  ⟨71,7,[2, 5, 7]⟩,
  ⟨73,5,[2, 2, 2, 3, 3]⟩,
  ⟨79,3,[2, 3, 13]⟩,
  ⟨83,2,[2, 41]⟩,
  ⟨89,3,[2, 2, 2, 11]⟩,
  ⟨101,2,[2, 2, 5, 5]⟩,
  ⟨103,5,[2, 3, 17]⟩,
  ⟨137,3,[2, 2, 2, 17]⟩,
  ⟨139,2,[2, 3, 23]⟩,
  ⟨149,2,[2, 2, 37]⟩,
  ⟨151,6,[2, 3, 5, 5]⟩,
  ⟨167,5,[2, 83]⟩,
  ⟨179,2,[2, 89]⟩,
  ⟨181,2,[2, 2, 3, 3, 5]⟩,
  ⟨199,3,[2, 3, 3, 11]⟩,
  ⟨269,2,[2, 2, 67]⟩,
  ⟨293,2,[2, 2, 73]⟩,
  ⟨331,3,[2, 3, 5, 11]⟩,
  ⟨419,2,[2, 11, 19]⟩,
  ⟨443,2,[2, 13, 17]⟩,
  ⟨587,2,[2, 293]⟩,
  ⟨613,2,[2, 2, 3, 3, 17]⟩,
  ⟨619,2,[2, 3, 103]⟩,
  ⟨631,3,[2, 3, 3, 5, 7]⟩,
  ⟨673,5,[2, 2, 2, 2, 2, 3, 7]⟩,
  ⟨797,2,[2, 2, 199]⟩,
  ⟨839,11,[2, 419]⟩,
  ⟨991,6,[2, 3, 3, 5, 11]⟩,
  ⟨1289,6,[2, 2, 2, 7, 23]⟩,
  ⟨1381,2,[2, 2, 3, 5, 23]⟩,
  ⟨1567,3,[2, 3, 3, 3, 29]⟩,
  ⟨1801,11,[2, 2, 2, 3, 3, 5, 5]⟩,
  ⟨1877,2,[2, 2, 7, 67]⟩,
  ⟨2437,2,[2, 2, 3, 7, 29]⟩,
  ⟨2693,2,[2, 2, 673]⟩,
  ⟨2851,2,[2, 3, 5, 5, 19]⟩,
  ⟨3229,6,[2, 2, 3, 269]⟩,
  ⟨4603,2,[2, 3, 13, 59]⟩,
  ⟨4759,3,[2, 3, 13, 61]⟩,
  ⟨9403,3,[2, 3, 1567]⟩,
  ⟨9923,2,[2, 11, 11, 41]⟩,
  ⟨13903,3,[2, 3, 7, 331]⟩,
  ⟨16573,2,[2, 2, 3, 1381]⟩,
  ⟨24371,2,[2, 5, 2437]⟩,
  ⟨26849,3,[2, 2, 2, 2, 2, 839]⟩,
  ⟨47527,3,[2, 3, 89, 89]⟩,
  ⟨50287,3,[2, 3, 17, 17, 29]⟩,
  ⟨88741,2,[2, 2, 3, 3, 5, 17, 29]⟩,
  ⟨99439,3,[2, 3, 16573]⟩,
  ⟨126323,2,[2, 7, 7, 1289]⟩,
  ⟨248789,2,[2, 2, 37, 41, 41]⟩,
  ⟨282091,3,[2, 3, 5, 9403]⟩,
  ⟨574183,3,[2, 3, 3, 3, 7, 7, 7, 31]⟩,
  ⟨590077,6,[2, 2, 3, 3, 37, 443]⟩,
  ⟨1127809,17,[2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 89]⟩,
  ⟨1608487,3,[2, 3, 11, 24371]⟩,
  ⟨1772893,17,[2, 2, 3, 3, 11, 11, 11, 37]⟩,
  ⟨3084391,6,[2, 3, 3, 5, 43, 797]⟩,
  ⟨5741831,7,[2, 5, 574183]⟩,
  ⟨7138309,2,[2, 2, 3, 31, 31, 619]⟩,
  ⟨8990239,3,[2, 3, 151, 9923]⟩,
  ⟨11721217,11,[2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13, 587]⟩,
  ⟨12487381,17,[2, 2, 3, 5, 73, 2851]⟩,
  ⟨14283673,5,[2, 2, 2, 3, 13, 17, 2693]⟩,
  ⟨26278001,11,[2, 2, 2, 2, 5, 5, 5, 7, 1877]⟩,
  ⟨36301861,2,[2, 2, 3, 3, 5, 7, 47, 613]⟩,
  ⟨62060021,2,[2, 2, 5, 11, 282091]⟩,
  ⟨89913157,6,[2, 2, 3, 149, 50287]⟩,
  ⟨95648167,3,[2, 3, 3, 19, 149, 1877]⟩,
  ⟨499681631,7,[2, 5, 7, 7138309]⟩,
  ⟨999363263,5,[2, 499681631]⟩,
  ⟨2405818367,7,[2, 7, 7, 29, 37, 137, 167]⟩,
  ⟨169861439317,2,[2, 2, 3, 991, 14283673]⟩,
  ⟨559643427281,3,[2, 2, 2, 2, 5, 7, 999363263]⟩,
  ⟨831603031789,2,[2, 2, 3, 23, 83, 36301861]⟩,
  ⟨1335495402823,6,[2, 3, 7, 23, 13903, 99439]⟩,
  ⟨2141993519227,2,[2, 3, 3, 11, 17, 71, 101, 88741]⟩,
  ⟨9172517723119,3,[2, 3, 3, 3, 169861439317]⟩,
  ⟨9468940004449,22,[2, 2, 2, 2, 2, 3, 19, 4603, 1127809]⟩,
  ⟨36690070892477,2,[2, 2, 9172517723119]⟩,
  ⟨2752135920929651,2,[2, 5, 5, 137, 167, 2405818367]⟩,
  ⟨36035657195482151,7,[2, 5, 5, 1801, 248789, 1608487]⟩,
  ⟨1600854768590207131,2,[2, 3, 3, 5, 7, 11, 13, 53, 26849, 12487381]⟩,
  ⟨6115909044841454629,14,[2, 2, 3, 3, 3, 7, 11, 19, 37, 590077, 1772893]⟩,
  ⟨62246266355102810647,3,[2, 3, 17, 79, 101, 179, 47527, 8990239]⟩,
  ⟨20676640191111115303997,2,[2, 2, 3229, 1600854768590207131]⟩,
  ⟨26552618219228090162977481,3,[2, 2, 2, 5, 23, 137, 5741831, 36690070892477]⟩,
  ⟨347340647626008901939025023,5,[2, 3, 31, 43, 139, 181, 3084391, 559643427281]⟩,
  ⟨2035325753852213746064248693,5,[2, 2, 3, 13, 631, 20676640191111115303997]⟩,
  ⟨8170509011431363408568150369,6,[2, 2, 2, 2, 2, 13, 31, 4759, 126323, 11721217, 89913157]⟩]

private theorem verified_primes : ∀ q ∈ witnesses.map LucasRow.prime, Nat.Prime q :=
  chain_sound witnesses [2] (fun q h => (List.mem_singleton.mp h) ▸ Nat.prime_two) (by decide +kernel)

theorem not_11_148 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 11 ≠ 148 :=
  eliminate (p := 11) (q := 95648167) (e := 148) (v := 42) (tq := 1) (top := 187) (z := 27)
    ho hn hs hc (by decide) (verified_primes _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem not_11_132 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 11 ≠ 132 :=
  eliminate (p := 11) (q := 6115909044841454629) (e := 132) (v := 42) (tq := 2) (top := 79) (z := 2271082531161651753679835452959146546424805345812096803919582)
    ho hn hs hc (by decide) (verified_primes _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem not_13_132 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 13 ≠ 132 :=
  eliminate (p := 13) (q := 9468940004449) (e := 132) (v := 42) (tq := 2) (top := 115) (z := 983272441419703492227674429573396940281870)
    ho hn hs hc (by decide) (verified_primes _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem not_17_120 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 17 ≠ 120 :=
  eliminate (p := 17) (q := 2141993519227) (e := 120) (v := 24) (tq := 2) (top := 121) (z := 1782747201185)
    ho hn hs hc (by decide) (verified_primes _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem not_19_120 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 19 ≠ 120 :=
  eliminate (p := 19) (q := 62060021) (e := 120) (v := 38) (tq := 1) (top := 192) (z := 108940914351851895688)
    ho hn hs hc (by decide) (verified_primes _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem not_13_154 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 13 ≠ 154 :=
  eliminate (p := 13) (q := 8170509011431363408568150369) (e := 154) (v := 42) (tq := 1) (top := 53) (z := 12862451)
    ho hn hs hc (by decide) (verified_primes _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem not_13_124 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 13 ≠ 124 :=
  eliminate (p := 13) (q := 2752135920929651) (e := 124) (v := 42) (tq := 1) (top := 97) (z := 645273635534576553987819930711147475723928504662997)
    ho hn hs hc (by decide) (verified_primes _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem not_17_124 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 17 ≠ 124 :=
  eliminate (p := 17) (q := 26278001) (e := 124) (v := 24) (tq := 1) (top := 202) (z := 119575201)
    ho hn hs hc (by decide) (verified_primes _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem not_17_116 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 17 ≠ 116 :=
  eliminate (p := 17) (q := 2035325753852213746064248693) (e := 116) (v := 24) (tq := 1) (top := 54) (z := 1625080303357458422945)
    ho hn hs hc (by decide) (verified_primes _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem not_17_114 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 17 ≠ 114 :=
  eliminate (p := 17) (q := 26552618219228090162977481) (e := 114) (v := 24) (tq := 1) (top := 58) (z := 92926504015635098484308652436843557230918684701)
    ho hn hs hc (by decide) (verified_primes _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem not_17_92 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 17 ≠ 92 :=
  eliminate (p := 17) (q := 347340647626008901939025023) (e := 92) (v := 24) (tq := 1) (top := 56) (z := 10863369394880214178024139687158561289219316079597036600809658755003225916293)
    ho hn hs hc (by decide) (verified_primes _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem not_19_124 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 19 ≠ 124 :=
  eliminate (p := 19) (q := 36035657195482151) (e := 124) (v := 38) (tq := 1) (top := 90) (z := 381573160826)
    ho hn hs hc (by decide) (verified_primes _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem not_19_114 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 19 ≠ 114 :=
  eliminate (p := 19) (q := 1335495402823) (e := 114) (v := 38) (tq := 1) (top := 123) (z := 102926479599298323354621431652562791626931)
    ho hn hs hc (by decide) (verified_primes _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem not_23_118 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 23 ≠ 118 :=
  eliminate (p := 23) (q := 62246266355102810647) (e := 118) (v := 42) (tq := 2) (top := 75) (z := 99466734443328066291064398027945)
    ho hn hs hc (by decide) (verified_primes _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem not_23_114 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 23 ≠ 114 :=
  eliminate (p := 23) (q := 831603031789) (e := 114) (v := 42) (tq := 1) (top := 125) (z := 2045290200691206430228913)
    ho hn hs hc (by decide) (verified_primes _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end OddPerfectChain


open Nat Finset ArithmeticFunction SmallPrimeLedger ResidualBound OddPerfectCertificates OddPerfectCertificates.Cover105

namespace OddPerfectChain

lemma next_divides {n a b e : ℕ} (hn : n.Perfect) (ha : a.Prime) (hb : b.Prime) (h2 : b ≠ 2)
    (hv : n.factorization a = e) (h : b ∣ geomFast a e) : b ∣ n := by
  have hs : sigma 1 n = 2*n := by
    rw [sigma_one_apply, (perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn]
  have hd := factor_divisor_sum hn.2.ne' ha
  rw [hv, ←geomFast_eq ha,hs] at hd
  exact (hb.dvd_mul.mp (h.trans hd)).resolve_left (fun d => h2 ((Nat.prime_dvd_prime_iff_eq hb Nat.prime_two).mp d))

lemma survivors {n p q e v tq top z : ℕ} {keep : List ℕ} (ho : Odd n) (hn : n.Perfect)
    (hs : n ≤ 10^1500) (hc : n.Coprime 105) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hv : n.factorization p = e) (he : 0 < e) (hqD : q ∣ n) (hpB : p ≤ 23815)
    (ht : (row table p).threshold = v) (hu : (row table q).threshold = tq)
    (size : npowBinRec 1500 10 < npowBinRec (top+1) q)
    (checked : (List.range top).all (fun i => decide (i+1 ∈ keep) ||
      grow (excluded table) q tq z (i+1)) = true)
    (expensive : allowance < (npowBinRec (e-v) p)^32 * (extraFactor (excluded table) p v e * z)^31) :
    n.factorization q ∈ keep := by
  have pd : p ∣ n := by
    by_contra h
    have := Nat.factorization_eq_zero_of_not_dvd h
    omega
  have hm := Nat.mem_primeFactors.mpr ⟨hp,pd,hn.2.ne'⟩
  have hqm := Nat.mem_primeFactors.mpr ⟨hq,hqD,hn.2.ne'⟩
  have paid := core_energy (t := table) (k := 15000) (T := 1979) known_prime
    (by decide : Nat.Coprime 2 105) (by decide) (small_tail (by decide) (by decide +kernel))
    coverage checked_rows coprime (by decide) (large_tail (by decide) (by decide +kernel))
    (by decide +kernel) (small_divides table) (key_divides table) budget ho hn hc
    (gift table (excluded table) n p q) (gift_ok hp hq hne)
  have cost := product_cost hn.2.ne' hm hqm (small_divides table p hp.pos hpB) hs paid
  rw [ht,hu,hv] at cost
  rw [binpow] at expensive
  have small : ¬ z ≤ extraFactor (excluded table) q tq (n.factorization q) := by
    intro big
    exact (not_lt_of_ge cost) (expensive.trans_le (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ big) 31)))
  let f := n.factorization q
  have pos := hq.factorization_pos_of_dvd hn.2.ne' hqD
  have bound : f ≤ top := by
    by_contra! h
    have div : q^f ∣ n := Nat.ordProj_dvd n q
    rw [binpow,binpow] at size
    exact (not_lt_of_ge hs) (size.trans_le ((Nat.pow_le_pow_right hq.pos h).trans (Nat.le_of_dvd hn.2 div)))
  have mem := List.all_eq_true.mp checked (f-1) (List.mem_range.mpr (by dsimp [f] at *; omega))
  rw [show f-1+1=f by dsimp [f] at *; omega] at mem
  have hsum : sigma 1 n = 2*n := by
    rw [sigma_one_apply, (perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn]
  have sd : geomFast q f ∣ 2*n := hsum ▸ (geomFast_eq hq f ▸ factor_divisor_sum hn.2.ne' hq)
  have cop := ((by decide : Nat.Coprime 2 105).mul_left hc).coprime_dvd_left sd
  have four : ¬4 ∣ geomFast q f := by
    intro h
    have := h.trans sd
    obtain ⟨a,ha⟩ := ho
    omega
  simp only [Bool.or_eq_true,decide_eq_true_eq,grow,not_or_intro (not_not.mpr cop) four,
    if_false] at mem
  exact mem.resolve_right small

end OddPerfectChain


open Nat Finset ArithmeticFunction SmallPrimeLedger ResidualBound OddPerfectCertificates OddPerfectCertificates.Cover105

namespace OddPerfectChain

private def chainPrimes : List LucasRow := [
  ⟨3,2,[2]⟩,
  ⟨5,2,[2, 2]⟩,
  ⟨7,3,[2, 3]⟩,
  ⟨11,2,[2, 5]⟩,
  ⟨13,2,[2, 2, 3]⟩,
  ⟨17,3,[2, 2, 2, 2]⟩,
  ⟨19,2,[2, 3, 3]⟩,
  ⟨23,5,[2, 11]⟩,
  ⟨29,2,[2, 2, 7]⟩,
  ⟨31,3,[2, 3, 5]⟩,
  ⟨43,3,[2, 3, 7]⟩,
  ⟨67,2,[2, 3, 11]⟩,
  ⟨113,3,[2, 2, 2, 2, 7]⟩,
  ⟨127,3,[2, 3, 3, 7]⟩,
  ⟨131,2,[2, 5, 13]⟩,
  ⟨199,3,[2, 3, 3, 11]⟩,
  ⟨239,7,[2, 7, 17]⟩,
  ⟨263,5,[2, 131]⟩,
  ⟨401,3,[2, 2, 2, 2, 5, 5]⟩,
  ⟨479,13,[2, 239]⟩,
  ⟨491,2,[2, 5, 7, 7]⟩,
  ⟨523,2,[2, 3, 3, 29]⟩,
  ⟨829,2,[2, 2, 3, 3, 23]⟩,
  ⟨911,17,[2, 5, 7, 13]⟩,
  ⟨1459,3,[2, 3, 3, 3, 3, 3, 3]⟩,
  ⟨20011,12,[2, 3, 5, 23, 29]⟩,
  ⟨29989,2,[2, 2, 3, 3, 7, 7, 17]⟩,
  ⟨30187,5,[2, 3, 3, 3, 13, 43]⟩,
  ⟨93377,3,[2, 2, 2, 2, 2, 2, 1459]⟩,
  ⟨236377,10,[2, 2, 2, 3, 3, 7, 7, 67]⟩,
  ⟨847727,5,[2, 11, 11, 31, 113]⟩,
  ⟨1680787,2,[2, 3, 3, 93377]⟩,
  ⟨3262949,2,[2, 2, 13, 131, 479]⟩,
  ⟨40338889,7,[2, 2, 2, 3, 1680787]⟩,
  ⟨93249971,2,[2, 5, 11, 847727]⟩,
  ⟨619256119,3,[2, 3, 13, 263, 30187]⟩,
  ⟨1579264051,2,[2, 3, 5, 5, 7, 13, 127, 911]⟩,
  ⟨3158528101,2,[2, 2, 3, 5, 5, 7, 13, 127, 911]⟩,
  ⟨3937230404603,5,[2, 11, 17, 17, 619256119]⟩,
  ⟨9536078993286905341,2,[2, 2, 3, 5, 401, 491, 20011, 40338889]⟩,
  ⟨109912203092239643840221,10,[2, 2, 3, 3, 5, 7, 7, 7, 19, 127, 199, 523, 29989, 236377]⟩]
private theorem chainPrime : ∀ q ∈ chainPrimes.map LucasRow.prime, Nat.Prime q :=
  chain_sound chainPrimes [2] (fun q h => (List.mem_singleton.mp h) ▸ Nat.prime_two) (by decide +kernel)

theorem not_11_142 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 11 ≠ 142 := by
  intro rootVal
  have prime0 : Nat.Prime 11 := by decide
  have prime1 : Nat.Prime 3158528101 := chainPrime _ (by decide +kernel)
  have dvd1 : 3158528101 ∣ n := next_divides hn prime0 prime1 (by decide) rootVal (by decide +kernel)
  have members1 : n.factorization 3158528101 ∈ ([1] : List ℕ) :=
    survivors (p := 11) (q := 3158528101) (e := 142) (v := 42) (tq := 2) (top := 157) (z := 44191072796119607270692158199112643115260)
      ho hn hs hc prime0 prime1 (by decide) rootVal (by decide) dvd1 (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have value1 : n.factorization 3158528101 = 1 := List.mem_singleton.mp members1
  have prime2 : Nat.Prime 1579264051 := chainPrime _ (by decide +kernel)
  have dvd2 : 1579264051 ∣ n := next_divides hn prime1 prime2 (by decide) value1 (by decide +kernel)
  have members2 : n.factorization 1579264051 ∈ ([] : List ℕ) :=
    survivors (p := 11) (q := 1579264051) (e := 142) (v := 42) (tq := 1) (top := 163) (z := 44191072796119607270692158199112643115260)
      ho hn hs hc prime0 prime2 (by decide) rootVal (by decide) dvd2 (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (List.not_mem_nil members2)

theorem not_19_132 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 19 ≠ 132 := by
  intro rootVal
  have prime0 : Nat.Prime 19 := by decide
  have prime1 : Nat.Prime 109912203092239643840221 := chainPrime _ (by decide +kernel)
  have dvd1 : 109912203092239643840221 ∣ n := next_divides hn prime0 prime1 (by decide) rootVal (by decide +kernel)
  have members1 : n.factorization 109912203092239643840221 ∈ ([1] : List ℕ) :=
    survivors (p := 19) (q := 109912203092239643840221) (e := 132) (v := 38) (tq := 2) (top := 65) (z := 23536009)
      ho hn hs hc prime0 prime1 (by decide) rootVal (by decide) dvd1 (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have value1 : n.factorization 109912203092239643840221 = 1 := List.mem_singleton.mp members1
  have prime2 : Nat.Prime 3262949 := chainPrime _ (by decide +kernel)
  have dvd2 : 3262949 ∣ n := next_divides hn prime1 prime2 (by decide) value1 (by decide +kernel)
  have members2 : n.factorization 3262949 ∈ ([] : List ℕ) :=
    survivors (p := 19) (q := 3262949) (e := 132) (v := 38) (tq := 1) (top := 230) (z := 23536009)
      ho hn hs hc prime0 prime2 (by decide) rootVal (by decide) dvd2 (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (List.not_mem_nil members2)

theorem not_23_120 {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500)
    (hc : n.Coprime 105) : n.factorization 23 ≠ 120 := by
  intro rootVal
  have prime0 : Nat.Prime 23 := by decide
  have prime1 : Nat.Prime 3937230404603 := chainPrime _ (by decide +kernel)
  have dvd1 : 3937230404603 ∣ n := next_divides hn prime0 prime1 (by decide) rootVal (by decide +kernel)
  have members1 : n.factorization 3937230404603 ∈ ([2] : List ℕ) :=
    survivors (p := 23) (q := 3937230404603) (e := 120) (v := 42) (tq := 4) (top := 119) (z := 101344694043808)
      ho hn hs hc prime0 prime1 (by decide) rootVal (by decide) dvd1 (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have value1 : n.factorization 3937230404603 = 2 := List.mem_singleton.mp members1
  have prime2 : Nat.Prime 9536078993286905341 := chainPrime _ (by decide +kernel)
  have dvd2 : 9536078993286905341 ∣ n := next_divides hn prime1 prime2 (by decide) value1 (by decide +kernel)
  have members2 : n.factorization 9536078993286905341 ∈ ([1] : List ℕ) :=
    survivors (p := 23) (q := 9536078993286905341) (e := 120) (v := 42) (tq := 1) (top := 79) (z := 101344694043808)
      ho hn hs hc prime0 prime2 (by decide) rootVal (by decide) dvd2 (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have value2 : n.factorization 9536078993286905341 = 1 := List.mem_singleton.mp members2
  have prime3 : Nat.Prime 829 := chainPrime _ (by decide +kernel)
  have dvd3 : 829 ∣ n := next_divides hn prime2 prime3 (by decide) value2 (by decide +kernel)
  have members3 : n.factorization 829 ∈ ([4] : List ℕ) :=
    survivors (p := 23) (q := 829) (e := 120) (v := 42) (tq := 6) (top := 513) (z := 101344694043808)
      ho hn hs hc prime0 prime3 (by decide) rootVal (by decide) dvd3 (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have value3 : n.factorization 829 = 4 := List.mem_singleton.mp members3
  have prime4 : Nat.Prime 93249971 := chainPrime _ (by decide +kernel)
  have dvd4 : 93249971 ∣ n := next_divides hn prime3 prime4 (by decide) value3 (by decide +kernel)
  have members4 : n.factorization 93249971 ∈ ([] : List ℕ) :=
    survivors (p := 23) (q := 93249971) (e := 120) (v := 42) (tq := 1) (top := 188) (z := 101344694043808)
      ho hn hs hc prime0 prime4 (by decide) rootVal (by decide) dvd4 (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (List.not_mem_nil members4)

end OddPerfectChain


open Nat Finset ArithmeticFunction SmallPrimeLedger ResidualBound OddPerfectCertificates OddPerfectCertificates.Cover105

namespace OddPerfectChain

def accounted (E p v : ℕ) (keepers removed : List ℕ) (e : ℕ) : Bool :=
  decide (e = 0 ∨ e ∈ keepers ∨ e ∈ removed) || excludedExponent E p v e

lemma classify {n p v top : ℕ} {keepers removed : List ℕ} (ho : Odd n) (hn : n.Perfect)
    (hs : n ≤ 10^1500) (hc : n.Coprime 105) (hp : p.Prime) (hsmall : p ≤ 23815)
    (hd : p ∣ n) (ht : (row table p).threshold = v) (upper : n.factorization p ≤ top)
    (other : n.factorization p ∉ removed)
    (cover : (List.range (top+1)).all (accounted (excluded table) p v keepers removed) = true) :
    n.factorization p ∈ keepers := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩
  have pos := hp.factorization_pos_of_dvd hn.2.ne' hd
  have h := core_energy (t := table) (k := 15000) (T := 1979) known_prime
    (by decide : Nat.Coprime 2 105) (by decide) (small_tail (by decide) (by decide +kernel))
    coverage checked_rows coprime (by decide) (large_tail (by decide) (by decide +kernel))
    (by decide +kernel) (small_divides table) (key_divides table) budget ho hn hc
    (grant (excluded table) p (row table p).threshold (n.factorization p)) (grant_ok hp)
  have cost := valuation_cost hn.2.ne' hm (small_divides table p hp.pos hsmall) hs h
  dsimp only at cost
  rw [ht] at cost
  have hsum : sigma 1 n = 2*n := by
    rw [sigma_one_apply, (perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn]
  have sd : geomFast p (n.factorization p) ∣ 2*n :=
    hsum ▸ (geomFast_eq hp _ ▸ factor_divisor_sum hn.2.ne' hp)
  have cop := ((by decide : Nat.Coprime 2 105).mul_left hc).coprime_dvd_left sd
  have four : ¬4 ∣ geomFast p (n.factorization p) := by
    intro h
    have := h.trans sd
    obtain ⟨a,ha⟩ := ho
    omega
  have entry := List.all_eq_true.mp cover _ (List.mem_range.mpr (Nat.lt_succ_of_le upper))
  simp only [accounted,excludedExponent,not_or_intro (not_not.mpr cop) four,if_false,
    Bool.or_eq_true,decide_eq_true_eq,binpow] at entry
  rcases entry with (zero|mem|bad)|expensive
  · exact (pos.ne' zero).elim
  · exact mem
  · exact (other bad).elim
  · exact (not_lt_of_ge cost expensive).elim

end OddPerfectChain


open OddPerfectChain

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro n ho hn hs hc upper powers
  obtain ⟨u11,u13,u17,u19,u23⟩ := upper
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply classify (v := 42) (top := 148) (removed := [132, 142, 148]) ho hn hs hc (by decide) (by decide)
      (((by decide : 11 ∣ 11^6 * 13^4 * 17^2 * 19^4 * 23^4)).trans powers) (by decide +kernel) u11
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨not_11_132 ho hn hs hc, not_11_142 ho hn hs hc, not_11_148 ho hn hs hc⟩
    · decide +kernel
  · apply classify (v := 42) (top := 154) (removed := [124, 132, 154]) ho hn hs hc (by decide) (by decide)
      (((by decide : 13 ∣ 11^6 * 13^4 * 17^2 * 19^4 * 23^4)).trans powers) (by decide +kernel) u13
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨not_13_124 ho hn hs hc, not_13_132 ho hn hs hc, not_13_154 ho hn hs hc⟩
    · decide +kernel
  · apply classify (v := 24) (top := 124) (removed := [92, 114, 116, 120, 124]) ho hn hs hc (by decide) (by decide)
      (((by decide : 17 ∣ 11^6 * 13^4 * 17^2 * 19^4 * 23^4)).trans powers) (by decide +kernel) u17
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨not_17_92 ho hn hs hc, not_17_114 ho hn hs hc, not_17_116 ho hn hs hc, not_17_120 ho hn hs hc, not_17_124 ho hn hs hc⟩
    · decide +kernel
  · apply classify (v := 38) (top := 132) (removed := [114, 120, 124, 132]) ho hn hs hc (by decide) (by decide)
      (((by decide : 19 ∣ 11^6 * 13^4 * 17^2 * 19^4 * 23^4)).trans powers) (by decide +kernel) u19
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨not_19_114 ho hn hs hc, not_19_120 ho hn hs hc, not_19_124 ho hn hs hc, not_19_132 ho hn hs hc⟩
    · decide +kernel
  · apply classify (v := 42) (top := 120) (removed := [114, 118, 120]) ho hn hs hc (by decide) (by decide)
      (((by decide : 23 ∣ 11^6 * 13^4 * 17^2 * 19^4 * 23^4)).trans powers) (by decide +kernel) u23
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨not_23_114 ho hn hs hc, not_23_118 ho hn hs hc, not_23_120 ho hn hs hc⟩
    · decide +kernel
