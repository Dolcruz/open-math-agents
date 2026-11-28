import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! If an odd perfect number at most 10^1500 avoids 3, 5, and 7, then it is
divisible by 11^6 * 13^4 * 17^2. Three divisor-sum certificates force the
three primes. The product of the certified cofactors divides the part of the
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
      (c p).Coprime E ∧ 2^(gain p) ≤ (c p)^7) :
    2^(∑ p ∈ n.primeFactors, gain p) ≤ (∏ p ∈ n.primeFactors, outside n E p)^7 := by
  have hd := residual_divides hn htwo hs c (fun p hp => ⟨(h p hp).1, (h p hp).2.1⟩)
  have hpos : 0 < ∏ p ∈ n.primeFactors, outside n E p := by
    apply Finset.prod_pos
    intro p hp
    have hpp := (Nat.prime_of_mem_primeFactors hp).pos
    unfold outside
    split_ifs <;> positivity
  calc
    _ = ∏ p ∈ n.primeFactors, 2^(gain p) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ p ∈ n.primeFactors, (c p)^7 := Finset.prod_le_prod' (fun p hp => (h p hp).2.2)
    _ = (∏ p ∈ n.primeFactors, c p)^7 := Finset.prod_pow _ _ _
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_of_dvd hpos hd) 7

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
    (paid : 2^(∑ p ∈ n.primeFactors, gain p) ≤ (∏ p ∈ n.primeFactors, outside n E p)^7)
    (localBound : ∀ p ∈ n.primeFactors,
      (2^(refund p)*(outside n E p)^7)*p^(8*k) ≤
        (2^(w p+charge p+gain p)*(p^n.factorization p)^8)*(p-1)^(8*k)) :
    (sigma 1 n)^(8*k) ≤ 2^(∑ p ∈ n.primeFactors, w p)*n^8*n^(8*k) := by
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
    _ ≤ _ := Nat.mul_le_mul_right ((sigma 1 n)^(8*k)) compare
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
  decide (npowBinRec refund 2 * RatioBound.upper RatioBound.denominator p (p-1) (8*k).bits ≤
    (npowBinRec weight 2 * (p^e)^8) * RatioBound.denominator)

lemma fits_sound {k p r w e : ℕ} (hp : p.Prime) (h : fits k p r w e = true) :
    2^r * p^(8*k) ≤ 2^w * (p^e)^8 * (p-1)^(8*k) := by
  simp only [fits, decide_eq_true_eq, binpow] at h
  exact RatioBound.sound p (p-1) (8*k) _ _ (by have := hp.two_le; omega) h

def selected (r : Row) (e : ℕ) : ExponentCase :=
  if e < r.threshold then ((r.cases.find? (fun a => a.1 == e)).map Prod.snd).getD trivialCase
  else trivialCase

def valid (d : ExponentCase) (s E : ℕ) : Prop :=
  d.part ∣ s ∧ d.part.Coprime E ∧ 2^d.gain ≤ d.part^7

lemma valid_trivial (s E : ℕ) : valid trivialCase s E := by simp [valid, trivialCase]

def caseOK (t : Table) (known : ℕ → Bool) (F k A E p e : ℕ) : Bool :=
  let s := geometric p e
  if e = 0 ∨ ¬ s.Coprime F ∨ 4 ∣ s then true else
    let d := selected (row t p) e
    d.witnesses.all (fun q => decide (known q = true ∧ 2 < q ∧ q ∣ s)) &&
      (decide (d.part ∣ s ∧ d.part ∣ E ∧ npowBinRec d.gain 2 ≤ d.part^7) &&
       fits k p (refund t p) (((weight t p + (if 2 ∣ s then A else 0)) +
          ∑ q ∈ d.witnesses.toFinset, PrimeFlow.share p (incoming t q)) + d.gain) e)

def rowOK (t : Table) (known : ℕ → Bool) (F k A E p : ℕ) : Bool :=
  fits k p (refund t p) (weight t p) (row t p).threshold &&
    (List.range (row t p).threshold).all (caseOK t known F k A E p)

lemma upgrade {p e a k w v h : ℕ} (hp : p.Prime) (bound : h ≤ 2^w * (p^a)^8 * (p-1)^k)
    (hw : w ≤ v) (he : a ≤ e) : h ≤ 2^v * (p^e)^8 * (p-1)^k :=
  bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hw)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.pos he) 8)))

theorem local_bound {t : Table} {known : ℕ → Bool} {F k A T E C n p : ℕ}
    (primes : ∀ q, known q = true → Nat.Prime q) (hT : 2 ≤ T) (htail : T^k ≤ T*(T-1)^k)
    (cover : (List.range T).all (smallOK t F) = true)
    (rows : (keys t).all (rowOK t known F k A C) = true) (hC : C.Coprime E)
    (hn : n.Perfect) (hp : p.Prime) (h2 : p ≠ 2) (hc : p.Coprime F) (he : 0 < n.factorization p)
    (hs : sigma 1 n = 2*n) (hcσ : (sigma 1 n).Coprime F) (h4 : ¬ 4 ∣ sigma 1 n) :
    2^(refund t p)*p^(8*k) ≤
      2^(((weight t p + (if 2 ∣ sigma 1 (p^n.factorization p) then A else 0)) +
           PrimeFlow.charge n.primeFactors (incoming t) p) + (selected (row t p) (n.factorization p)).gain) *
        (p^n.factorization p)^8 * (p-1)^(8*k) ∧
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
      have hlow : p^(8*k) ≤ 2^0*(p^1)^8*(p-1)^(8*k) := by
        have h := Nat.pow_le_pow_left (tail_bound hT ht htail) 8
        simpa only [mul_pow, ← pow_mul, Nat.mul_comm k 8, pow_zero, one_mul, pow_one] using h
      exact upgrade hp hlow (by omega) he
    · have ht' : ¬ n.factorization p < 1 := by omega
      simpa [missing hkey, selected, emptyRow, ht'] using valid_trivial (sigma 1 (p^n.factorization p)) E

lemma outside_component {p e k v B : ℕ} (hp : p.Prime) (he : 0 < e) (hB : 2 ≤ B)
    (hlarge : B ≤ p) (tail : B^(8*k) ≤ B*(B-1)^(8*k)) :
    (p^e)^7 * p^(8*k) ≤ 2^v * (p^e)^8 * (p-1)^(8*k) := by
  have hpe : p ≤ p^e := by simpa using Nat.pow_le_pow_right hp.pos he
  calc
    _ ≤ (p^e)^7 * (p^e * (p-1)^(8*k)) :=
      Nat.mul_le_mul_left _ ((tail_bound hB hlarge tail).trans (Nat.mul_le_mul_right _ hpe))
    _ = (p^e)^8 * (p-1)^(8*k) := by rw [show (p^e)^8 = (p^e)^7 * p^e from pow_succ _ 7]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))

theorem cover_bound {t : Table} {known : ℕ → Bool} {F k A T W B E C n : ℕ}
    (primes : ∀ q, known q = true → Nat.Prime q) (hodd : Nat.Coprime 2 F)
    (hT : 2 ≤ T) (htail : T^k ≤ T*(T-1)^k)
    (cover : (List.range T).all (smallOK t F) = true)
    (rows : (keys t).all (rowOK t known F k A C) = true) (hC : C.Coprime E)
    (hB : 2 ≤ B) (bigTail : B^(8*k) ≤ B*(B-1)^(8*k))
    (smallDiv : ∀ p, 0 < p → p ≤ B → p ∣ E) (keyDiv : ∀ p ∈ keys t, p ∣ E)
    (budget : ((keys t).map (weight t)).sum = W)
    (limit : 2^(W+A)*(10^1500)^8 < 2^(8*k)) (ho : Odd n) (hn : n.Perfect) (hsize : n ≤ 10^1500) :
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
        exact outside_component hp (hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hm))
          hB hlarge bigTail)
  rw [hs, mul_pow] at hall
  have hle := Nat.le_of_mul_le_mul_right hall (pow_pos hn.2 _)
  exact (not_le_of_gt limit) (hle.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) hweights) (Nat.pow_le_pow_left hsize 8)))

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
  ⟨19485337, 5, [2, 2, 2, 3, 13, 19, 19, 173]⟩,
  ⟨48037081, 17, [2, 2, 2, 3, 5, 7, 13, 53, 83]⟩,
  ⟨232096537, 5, [2, 2, 2, 3, 3, 3, 7, 7, 21929]⟩,
  ⟨1706822489, 15, [2, 2, 2, 7, 7, 613, 7103]⟩,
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
  ⟨11078936989, 2, [2, 2, 3, 7, 131892107]⟩,
  ⟨24903325661, 2, [2, 2, 5, 199, 397, 15761]⟩,
  ⟨96427561501, 2, [2, 2, 3, 3, 5, 5, 5, 17, 31, 73, 557]⟩,
  ⟨324689634013, 2, [2, 2, 3, 17, 18787, 84719]⟩,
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
  ⟨4831, 3, [2, 3, 5, 7, 23]⟩,
  ⟨5023, 3, [2, 3, 3, 3, 3, 31]⟩,
  ⟨5279, 7, [2, 7, 13, 29]⟩,
  ⟨10847, 5, [2, 11, 17, 29]⟩,
  ⟨12959, 7, [2, 11, 19, 31]⟩,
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

def excluded (t : Table) := Nat.factorialBinarySplitting 32768 * (keys t).prod

lemma small_divides (t : Table) (p : ℕ) (hp : 0 < p) (hle : p ≤ 32768) : p ∣ excluded t := by
  unfold excluded
  rw [← Nat.factorial_eq_factorialBinarySplitting]
  exact dvd_mul_of_dvd_left (Nat.dvd_factorial hp hle) _

lemma key_divides (t : Table) (p : ℕ) (hp : p ∈ keys t) : p ∣ excluded t :=
  dvd_mul_of_dvd_right (List.dvd_prod hp) _

lemma small_tail : (2333:ℕ)^18000 ≤ 2333*(2333-1)^18000 := by
  rw [← binpow 18000 (2333:ℕ), ← binpow 18000 (2333-1:ℕ)]
  decide

lemma large_tail : (32768:ℕ)^(8*18000) ≤ 32768*(32768-1)^(8*18000) := by
  rw [show 8*18000=144000 by decide, ← binpow 144000 (32768:ℕ), ← binpow 144000 (32768-1:ℕ)]
  decide

lemma certify {t : Table} {F A W C n : ℕ} (hodd : Nat.Coprime 2 F)
    (cover : (List.range 2333).all (smallOK t F) = true)
    (rows : (keys t).all (rowOK t known F 18000 A C) = true) (cop : C.Coprime (excluded t))
    (budget : ((keys t).map (weight t)).sum = W)
    (limit : npowBinRec (W+A) (2:ℕ)*(npowBinRec 1500 (10:ℕ))^8 < npowBinRec (8*18000) (2:ℕ))
    (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500) : ¬n.Coprime F := by
  apply cover_bound known_prime hodd (by decide : 2 ≤ 2333) small_tail cover rows cop
    (by decide : 2 ≤ 32768) large_tail (small_divides t) (key_divides t) budget _ ho hn hs
  simpa only [binpow] using limit

namespace Cover1155

private def bucket0 : List (ℕ × Row) := []

private def bucket1 : List (ℕ × Row) := [(193, ⟨8, 18, [(4, ⟨[1394714501], 1, 0⟩), (6, ⟨[1208179545301], 1, 0⟩), (10, ⟨[644557], 1, 0⟩), (12, ⟨[], 20496159531710402967268271, 584⟩), (16, ⟨[], 1313213303729485733777638349539, 696⟩)], []⟩),
  (257, ⟨8, 13, [(2, ⟨[1087], 1, 0⟩), (6, ⟨[62273, 160174771], 1, 0⟩), (8, ⟨[1087], 1, 0⟩), (10, ⟨[], 54865148032607481054509, 528⟩), (12, ⟨[], 62808687065057200355608963, 592⟩)], []⟩),
  (449, ⟨8, 7, [(2, ⟨[2083], 1, 0⟩)], []⟩),
  (577, ⟨0, 5, [], []⟩),
  (641, ⟨0, 5, [], []⟩),
  (769, ⟨0, 4, [], []⟩),
  (1153, ⟨0, 3, [], []⟩),
  (1217, ⟨0, 3, [(2, ⟨[1482307], 1, 0⟩)], []⟩),
  (1409, ⟨0, 2, [], []⟩),
  (1601, ⟨0, 2, [], []⟩),
  (2113, ⟨0, 2, [], []⟩),
  (6529, ⟨8, 4, [], [(491, 376)]⟩),
  (13441, ⟨0, 1, [], [(26881, 80)]⟩),
  (20161, ⟨0, 1, [], [(613, 40)]⟩),
  (26881, ⟨0, 11, [(1, ⟨[13441], 1, 0⟩), (10, ⟨[], 2940326529998008443733812021851055130676633, 984⟩)], [(67, 1256)]⟩),
  (27457, ⟨0, 4, [], [(103, 464)]⟩),
  (37057, ⟨0, 3, [], [(1394714501, 352)]⟩),
  (40897, ⟨0, 1, [], [(881, 80)]⟩),
  (62273, ⟨0, 2, [], [(257, 248)]⟩),
  (147073, ⟨0, 3, [], [(383, 408)]⟩),
  (9170881, ⟨0, 7, [(6, ⟨[], 489297707644466946169672351971881801, 824⟩)], [(139, 1112)]⟩),
  (262209281, ⟨8, 4, [(2, ⟨[4296301150081], 1, 0⟩)], [(127, 792)]⟩),
  (52753304641, ⟨0, 1, [], [(479, 152)]⟩),
  (4296301150081, ⟨0, 2, [], [(262209281, 344)]⟩),
  (11681692691969, ⟨0, 1, [], [(53, 312)]⟩),
  (24674378796673, ⟨0, 2, [], [(197, 448)]⟩)]

private def bucket2 : List (ℕ × Row) := []

private def bucket3 : List (ℕ × Row) := [(67, ⟨1496, 34, [(4, ⟨[26881, 761], 1, 0⟩), (6, ⟨[522061, 175897], 1, 0⟩), (12, ⟨[126867415853933], 1, 0⟩), (16, ⟨[443], 2443553221327662287419, 496⟩), (18, ⟨[], 751410597400064602523400427092397, 760⟩), (22, ⟨[], 15141765868890987213265947337790570432357, 928⟩), (24, ⟨[26881], 1, 0⟩), (28, ⟨[], 163044360967198550222223840302868050243276539, 1024⟩), (30, ⟨[], 9002315813304505767134633721874848374856778467448319, 1208⟩)], []⟩),
  (131, ⟨400, 22, [(2, ⟨[17293], 1, 0⟩), (6, ⟨[211093], 1, 0⟩), (8, ⟨[17293], 1, 0⟩), (10, ⟨[123210869, 1453, 15401], 1, 0⟩), (12, ⟨[], 25061845458479893445539, 520⟩), (16, ⟨[], 7579990718342723909594243943849697, 784⟩), (18, ⟨[], 227811244689105928218120525955174519, 816⟩), (20, ⟨[17293], 1, 0⟩)], []⟩),
  (643, ⟨0, 5, [], []⟩),
  (1091, ⟨0, 3, [(2, ⟨[1191373], 1, 0⟩)], []⟩),
  (1283, ⟨0, 2, [], []⟩),
  (1667, ⟨0, 2, [], []⟩),
  (1987, ⟨0, 3, [], [(647, 112)]⟩),
  (2179, ⟨0, 2, [], []⟩),
  (2243, ⟨0, 2, [], []⟩),
  (10243, ⟨0, 3, [], [(563, 224)]⟩),
  (10627, ⟨0, 5, [(4, ⟨[25977783867691], 1, 0⟩)], [(191, 448)]⟩),
  (11779, ⟨0, 2, [], [(991, 152)]⟩),
  (14083, ⟨8, 6, [], [(30941, 648)]⟩),
  (26371, ⟨0, 6, [], [(2053, 688)]⟩),
  (29251, ⟨0, 3, [], [(19, 256)]⟩),
  (78787, ⟨0, 1, [], [(1223, 8)]⟩),
  (104707, ⟨0, 1, [], [(467, 16)]⟩),
  (1482307, ⟨0, 1, [], [(1217, 8)]⟩),
  (3044803, ⟨0, 4, [], [(19, 600)]⟩),
  (3482179, ⟨0, 3, [], [(2053, 512)]⟩),
  (745603139, ⟨0, 4, [(2, ⟨[], 17933033601040531, 376⟩)], [(137, 728)]⟩),
  (17615988547, ⟨0, 2, [], [(41, 304)]⟩),
  (802198966531, ⟨0, 1, [], [(113, 160)]⟩)]

private def bucket4 : List (ℕ × Row) := []

private def bucket5 : List (ℕ × Row) := [(197, ⟨0, 18, [(2, ⟨[2053], 1, 0⟩), (4, ⟨[2311], 1, 0⟩), (8, ⟨[2053], 1, 0⟩), (10, ⟨[24674378796673], 1, 0⟩), (12, ⟨[], 3434036198152417405310170981, 640⟩), (14, ⟨[2053], 1, 0⟩), (16, ⟨[], 9685006281551157807362016979, 648⟩)], []⟩),
  (389, ⟨8, 8, [(6, ⟨[148933], 1, 0⟩)], []⟩),
  (709, ⟨0, 15, [(6, ⟨[351837221], 1, 0⟩), (10, ⟨[], 32142180034067960734115528951, 656⟩), (12, ⟨[], 16157263201705316569785928208618341, 792⟩)], [(227, 792)]⟩),
  (773, ⟨8, 4, [(2, ⟨[598303], 1, 0⟩)], []⟩),
  (1093, ⟨0, 3, [], []⟩),
  (1669, ⟨0, 2, [], []⟩),
  (1733, ⟨0, 2, [], []⟩),
  (1861, ⟨0, 2, [], []⟩),
  (2053, ⟨0, 12, [(4, ⟨[26371], 1, 0⟩), (6, ⟨[3482179], 1, 0⟩), (10, ⟨[], 18508517525380638151201411, 584⟩)], [(197, 936)]⟩),
  (2309, ⟨0, 2, [], []⟩),
  (148933, ⟨0, 1, [], [(389, 120)]⟩),
  (1353733, ⟨0, 1, [], [(1163, 16)]⟩),
  (1394714501, ⟨8, 4, [(2, ⟨[37057], 1, 0⟩)], [(193, 840)]⟩),
  (15798461357509, ⟨0, 2, [], [(13, 536)]⟩)]

private def bucket6 : List (ℕ × Row) := []

private def bucket7 : List (ℕ × Row) := [(71, ⟨2064, 18, [(2, ⟨[5113], 1, 0⟩), (8, ⟨[5113], 1, 0⟩), (10, ⟨[], 143554218709131407, 392⟩), (12, ⟨[], 16644106779792822721873, 512⟩), (16, ⟨[], 1769685071205156724258530383, 632⟩)], []⟩),
  (199, ⟨8, 23, [(4, ⟨[22199431], 1, 0⟩), (6, ⟨[883, 11552213], 1, 0⟩), (12, ⟨[], 3876366244480481751001438801, 640⟩), (16, ⟨[], 6079069502027441361285577335138558401, 848⟩), (18, ⟨[], 574551864796631755007804649281198212979, 896⟩), (22, ⟨[], 328004833486485482879405389842082017919181064151, 1104⟩)], [(139, 328)]⟩),
  (263, ⟨0, 13, [(4, ⟨[4802611441], 1, 0⟩), (6, ⟨[192750517], 1, 0⟩), (10, ⟨[], 3124914562747294549, 424⟩), (12, ⟨[], 162380835016318135643005373, 608⟩)], []⟩),
  (647, ⟨0, 5, [(2, ⟨[1987, 211], 1, 0⟩)], []⟩),
  (839, ⟨0, 4, [(2, ⟨[704761], 1, 0⟩)], []⟩),
  (967, ⟨8, 4, [], [(97, 80), (1109, 24)]⟩),
  (1031, ⟨0, 3, [], []⟩),
  (1223, ⟨0, 3, [(2, ⟨[78787], 1, 0⟩)], []⟩),
  (1543, ⟨0, 2, [], []⟩),
  (1607, ⟨0, 2, [], []⟩),
  (2311, ⟨0, 11, [], [(197, 816)]⟩),
  (4999, ⟨0, 2, [], [(227, 64)]⟩),
  (67271, ⟨0, 1, [], [(1783, 64)]⟩),
  (75527, ⟨0, 4, [], [(83, 512)]⟩),
  (263047, ⟨0, 1, [], [(401, 104)]⟩),
  (492103, ⟨0, 1, [], [(701, 144)]⟩),
  (5694151, ⟨0, 3, [], [(3931, 456)]⟩),
  (12865927, ⟨0, 3, [], [(13, 472)]⟩),
  (22199431, ⟨0, 6, [], [(199, 1128)]⟩)]

private def bucket8 : List (ℕ × Row) := []

private def bucket9 : List (ℕ × Row) := [(73, ⟨1760, 23, [(4, ⟨[28792661], 1, 0⟩), (6, ⟨[153436090543], 1, 0⟩), (10, ⟨[461561, 3323], 1, 0⟩), (12, ⟨[], 23220132047135956749181, 520⟩), (16, ⟨[], 4813218291433505544005977993, 640⟩), (18, ⟨[], 3514000717681733693029076371283563, 776⟩), (22, ⟨[], 99791439254898834712459730799116101807103, 952⟩)], []⟩),
  (137, ⟨464, 19, [(6, ⟨[745603139], 1, 0⟩), (10, ⟨[], 2346320474383711003267, 496⟩), (12, ⟨[], 44038088983707871820318461, 592⟩), (16, ⟨[], 8859813646194068340402291825431, 712⟩), (18, ⟨[], 291173513911804236660449587340421782827, 888⟩)], []⟩),
  (457, ⟨0, 7, [(4, ⟨[43713558101], 1, 0⟩), (6, ⟨[1590233913227], 1, 0⟩)], []⟩),
  (521, ⟨0, 6, [(2, ⟨[283], 1, 0⟩)], []⟩),
  (1033, ⟨0, 3, [], []⟩),
  (1097, ⟨8, 3, [(2, ⟨[1204507], 1, 0⟩)], []⟩),
  (1289, ⟨8, 2, [], [(79, 8)]⟩),
  (1481, ⟨0, 2, [], []⟩),
  (1609, ⟨0, 2, [], []⟩),
  (1801, ⟨0, 2, [], []⟩),
  (1993, ⟨0, 2, [], []⟩),
  (14281, ⟨0, 3, [], [(727, 296)]⟩),
  (63113, ⟨0, 2, [], [(241, 248)]⟩),
  (92041, ⟨0, 3, [], [(191, 360)]⟩),
  (379721, ⟨0, 2, [], [(223, 296)]⟩),
  (19587401, ⟨0, 2, [], [(727, 384)]⟩)]

private def bucket10 : List (ℕ × Row) := []

private def bucket11 : List (ℕ × Row) := [(139, ⟨168, 24, [(4, ⟨[9170881], 1, 0⟩), (6, ⟨[87683177, 2857], 1, 0⟩), (10, ⟨[199], 13627953404099290499, 440⟩), (12, ⟨[6449], 8124954544332435409289, 504⟩), (16, ⟨[], 19560165178137036206087495923461281, 792⟩), (18, ⟨[], 901961697868223571689299543525526039, 832⟩), (22, ⟨[], 6133854690300195978932877329503506178292181307, 1064⟩)], []⟩),
  (331, ⟨8, 10, [(6, ⟨[2180921], 1, 0⟩)], []⟩),
  (523, ⟨0, 6, [(4, ⟨[3491], 1, 0⟩)], []⟩),
  (587, ⟨0, 5, [(2, ⟨[631], 1, 0⟩)], []⟩),
  (907, ⟨0, 3, [], []⟩),
  (971, ⟨0, 3, [(2, ⟨[919], 1, 0⟩)], []⟩),
  (1163, ⟨0, 3, [(2, ⟨[1353733], 1, 0⟩)], []⟩),
  (1291, ⟨0, 3, [], [(1063, 8)]⟩),
  (1483, ⟨0, 2, [], []⟩),
  (1867, ⟨0, 2, [], []⟩),
  (1931, ⟨0, 2, [], []⟩),
  (2251, ⟨0, 2, [], []⟩),
  (3019, ⟨8, 9, [(6, ⟨[21570026591], 1, 0⟩)], [(239, 744)]⟩),
  (8011, ⟨8, 10, [(6, ⟨[], 709205509254418541, 408⟩)], [(89, 1008)]⟩),
  (8971, ⟨0, 3, [], [(409, 232)]⟩),
  (735307, ⟨0, 1, [], [(857, 88)]⟩),
  (7908811, ⟨0, 3, [], [(31, 376)]⟩),
  (14255627, ⟨0, 1, [], [(439, 88)]⟩),
  (95483851, ⟨0, 4, [], [(233, 640)]⟩),
  (215227848907, ⟨0, 2, [], [(229, 536)]⟩),
  (1590233913227, ⟨0, 1, [], [(457, 32)]⟩)]

private def bucket12 : List (ℕ × Row) := []

private def bucket13 : List (ℕ × Row) := [(13, ⟨15632, 34, [(4, ⟨[30941], 1, 0⟩), (6, ⟨[5229043], 1, 0⟩), (10, ⟨[18041, 859], 1, 0⟩), (12, ⟨[264031], 1, 0⟩), (16, ⟨[15798461357509], 1, 0⟩), (18, ⟨[12865927], 1, 0⟩), (22, ⟨[], 2519545342349331183143, 496⟩), (24, ⟨[30941], 1, 0⟩), (28, ⟨[], 846041103974872866961, 480⟩), (30, ⟨[], 8170509011431363408568150369, 648⟩)], []⟩),
  (269, ⟨648, 2, [], []⟩),
  (397, ⟨0, 8, [(4, ⟨[24903325661], 1, 0⟩), (6, ⟨[927137], 1, 0⟩)], []⟩),
  (461, ⟨0, 7, [(2, ⟨[571], 1, 0⟩), (6, ⟨[], 9619414659135667, 368⟩)], []⟩),
  (653, ⟨0, 5, [], []⟩),
  (1229, ⟨0, 3, [], []⟩),
  (1549, ⟨0, 2, [], []⟩),
  (1613, ⟨0, 2, [], []⟩),
  (1741, ⟨0, 2, [], []⟩),
  (1933, ⟨0, 2, [], []⟩),
  (1997, ⟨0, 2, [], []⟩),
  (17293, ⟨0, 10, [(4, ⟨[232611722621, 384481], 1, 0⟩), (6, ⟨[], 26745280894946221262915443, 584⟩)], [(131, 1080)]⟩),
  (522061, ⟨0, 9, [], [(67, 1216)]⟩),
  (644557, ⟨0, 4, [], [(193, 472)]⟩),
  (1191373, ⟨0, 1, [], [(1091, 32)]⟩),
  (5336717, ⟨8, 5, [(2, ⟨[70671349069], 1, 0⟩), (4, ⟨[], 811141785630879065603160541, 624⟩)], [(23, 824)]⟩),
  (43355341, ⟨0, 2, [], [(271, 384)]⟩),
  (70671349069, ⟨0, 2, [], [(5336717, 464)]⟩)]

private def bucket14 : List (ℕ × Row) := []

private def bucket15 : List (ℕ × Row) := [(79, ⟨1552, 22, [(4, ⟨[39449441], 1, 0⟩), (6, ⟨[2017], 1, 0⟩), (10, ⟨[5479], 1750258119644519, 352⟩), (12, ⟨[], 4603776500495323586917, 496⟩), (16, ⟨[], 22632301735946234172923888087, 656⟩), (18, ⟨[], 14548564098806166089741452511749681, 792⟩)], []⟩),
  (271, ⟨0, 12, [(6, ⟨[43355341], 1, 0⟩), (10, ⟨[], 1047564066355114845263, 488⟩)], []⟩),
  (463, ⟨0, 7, [(4, ⟨[52274161], 1, 0⟩)], []⟩),
  (719, ⟨8, 4, [(2, ⟨[1063], 1, 0⟩)], []⟩),
  (911, ⟨0, 16, [(2, ⟨[830833], 1, 0⟩), (8, ⟨[830833], 1, 0⟩), (10, ⟨[], 5882825302415039208094793083, 640⟩), (12, ⟨[], 506685755999483649233531029001, 688⟩)], [(19, 1008)]⟩),
  (1039, ⟨0, 3, [], []⟩),
  (1103, ⟨0, 3, [], []⟩),
  (1231, ⟨0, 3, [], []⟩),
  (1423, ⟨0, 2, [], []⟩),
  (1487, ⟨0, 2, [], []⟩),
  (1871, ⟨0, 2, [], []⟩),
  (1999, ⟨0, 2, [], []⟩),
  (2063, ⟨0, 2, [], []⟩),
  (510031, ⟨0, 3, [], [(349, 328)]⟩),
  (947963087, ⟨8, 2, [], [(227, 480)]⟩),
  (4338835663, ⟨0, 4, [], [(181, 792)]⟩)]

private def bucket16 : List (ℕ × Row) := []

private def bucket17 : List (ℕ × Row) := [(17, ⟨12112, 15, [(2, ⟨[307], 1, 0⟩), (4, ⟨[88741], 1, 0⟩), (6, ⟨[25646167], 1, 0⟩), (8, ⟨[307], 1, 0⟩), (10, ⟨[2141993519227], 1, 0⟩), (12, ⟨[2919196853], 1, 0⟩), (14, ⟨[307], 1, 0⟩)], []⟩),
  (337, ⟨0, 10, [(4, ⟨[12936304421], 1, 0⟩)], []⟩),
  (401, ⟨0, 8, [(6, ⟨[263047], 1, 0⟩)], []⟩),
  (593, ⟨8, 5, [(2, ⟨[2161], 1, 0⟩), (4, ⟨[56277101], 1, 0⟩)], []⟩),
  (977, ⟨0, 3, [], []⟩),
  (1297, ⟨0, 2, [], []⟩),
  (1361, ⟨0, 2, [], []⟩),
  (1489, ⟨0, 2, [], []⟩),
  (1553, ⟨0, 2, [], []⟩),
  (1873, ⟨0, 2, [], []⟩),
  (2129, ⟨0, 2, [], []⟩),
  (183569, ⟨8, 2, [], [(191, 280)]⟩),
  (292561, ⟨0, 7, [(6, ⟨[], 688306226466406670842286517497, 688⟩)], [(23, 896)]⟩),
  (37226181521, ⟨0, 1, [], [(439, 232)]⟩),
  (64141071121, ⟨0, 1, [], [(503, 128)]⟩),
  (1855860368209, ⟨0, 2, [], [(37, 416)]⟩)]

private def bucket18 : List (ℕ × Row) := []

private def bucket19 : List (ℕ × Row) := [(19, ⟨10096, 34, [(4, ⟨[911], 1, 0⟩), (6, ⟨[70841], 1, 0⟩), (10, ⟨[62060021], 1, 0⟩), (12, ⟨[599, 29251], 1, 0⟩), (16, ⟨[3044803], 1, 0⟩), (18, ⟨[], 109912203092239643840221, 528⟩), (22, ⟨[], 22032686660724825185699, 512⟩), (24, ⟨[911], 1, 0⟩), (28, ⟨[], 49020077085866095408697255245043, 736⟩), (30, ⟨[], 243270318891483838103593381595151809701, 888⟩)], []⟩),
  (83, ⟨1504, 20, [(2, ⟨[367], 1, 0⟩), (4, ⟨[48037081], 1, 0⟩), (6, ⟨[11411291417], 1, 0⟩), (8, ⟨[367], 1, 0⟩), (10, ⟨[75527], 1, 0⟩), (12, ⟨[1396513], 1, 0⟩), (14, ⟨[367], 1, 0⟩), (16, ⟨[], 1221859590609954454331, 488⟩), (18, ⟨[], 443158482123528695131558369, 616⟩)], []⟩),
  (211, ⟨16, 17, [(10, ⟨[], 3693170746409441903, 424⟩), (12, ⟨[], 59728461534428847978185603, 592⟩), (16, ⟨[], 473657018821793557815477348357239, 752⟩)], [(647, 64)]⟩),
  (467, ⟨8, 7, [(2, ⟨[11503], 1, 0⟩), (6, ⟨[104707], 1, 0⟩)], []⟩),
  (659, ⟨0, 5, [(2, ⟨[33457], 1, 0⟩), (4, ⟨[993821], 1, 0⟩)], []⟩),
  (787, ⟨0, 4, [], []⟩),
  (1171, ⟨0, 3, [], []⟩),
  (1427, ⟨0, 2, [], []⟩),
  (1619, ⟨0, 2, [], []⟩),
  (1747, ⟨0, 2, [], []⟩),
  (1811, ⟨0, 2, [], []⟩),
  (2003, ⟨8, 3, [(2, ⟨[38971], 1, 0⟩)], [(89, 112)]⟩),
  (2131, ⟨0, 2, [], []⟩),
  (4051, ⟨0, 2, [], [(797, 104)]⟩),
  (4691, ⟨8, 2, [], [(59, 152)]⟩),
  (627091, ⟨0, 7, [(6, ⟨[], 2096940470909067558575566985954393, 768⟩)], [(107, 952)]⟩),
  (6038099, ⟨0, 4, [], [(43, 544)]⟩),
  (130298323, ⟨0, 2, [], [(277, 360)]⟩),
  (1214826131, ⟨0, 4, [(2, ⟨[5881], 1, 0⟩)], [(107, 840)]⟩),
  (2157039208787, ⟨0, 2, [], [(283, 600)]⟩)]

private def bucket20 : List (ℕ × Row) := []

private def bucket21 : List (ℕ × Row) := [(149, ⟨368, 18, [(4, ⟨[2861, 691], 1, 0⟩), (6, ⟨[11016462577051], 1, 0⟩), (10, ⟨[], 81042426245204504653, 456⟩), (12, ⟨[], 120547934639675608922684101, 600⟩), (16, ⟨[], 59416196556663663338167408436938801, 808⟩)], []⟩),
  (277, ⟨8, 12, [(4, ⟨[5908670381], 1, 0⟩), (6, ⟨[130298323], 1, 0⟩), (10, ⟨[], 39837637452925553691341, 520⟩)], []⟩),
  (661, ⟨0, 5, [], []⟩),
  (853, ⟨0, 4, [], []⟩),
  (1109, ⟨8, 3, [(2, ⟨[967], 1, 0⟩)], []⟩),
  (1237, ⟨0, 3, [], []⟩),
  (1301, ⟨0, 2, [], []⟩),
  (1429, ⟨0, 2, [], []⟩),
  (1493, ⟨0, 2, [], []⟩),
  (1621, ⟨8, 6, [], [(307, 384)]⟩),
  (1877, ⟨0, 2, [], []⟩),
  (2069, ⟨0, 2, [], []⟩),
  (3541, ⟨0, 11, [(6, ⟨[], 1971869752912886480347, 488⟩), (10, ⟨[], 310014446590939523050939797006548711, 824⟩)], [(59, 968)]⟩),
  (6037, ⟨0, 3, [], [(509, 264)]⟩),
  (14869, ⟨0, 1, [], [(479, 8)]⟩),
  (51157, ⟨0, 3, [], [(37140797, 288)]⟩),
  (128341, ⟨0, 6, [], [(70841, 688)]⟩),
  (211093, ⟨0, 7, [], [(131, 856)]⟩),
  (684757, ⟨0, 1, [], [(827, 96)]⟩),
  (11552213, ⟨8, 2, [], [(199, 376)]⟩),
  (28792661, ⟨0, 5, [], [(73, 920)]⟩),
  (85581973, ⟨0, 7, [], [(991, 1272)]⟩),
  (2229158741, ⟨0, 1, [], [(607, 48)]⟩),
  (43713558101, ⟨0, 1, [], [(457, 176)]⟩),
  (145159381141, ⟨0, 3, [], [(617, 832)]⟩),
  (1208179545301, ⟨0, 3, [], [(193, 712)]⟩)]

private def bucket22 : List (ℕ × Row) := []

private def bucket23 : List (ℕ × Row) := [(23, ⟨8200, 29, [(4, ⟨[292561], 1, 0⟩), (6, ⟨[5336717], 1, 0⟩), (12, ⟨[47691619], 1, 0⟩), (16, ⟨[], 62246266355102810647, 456⟩), (18, ⟨[], 1593054163875287385497, 488⟩), (22, ⟨[], 1597216194112486480522357, 560⟩), (24, ⟨[292561], 1, 0⟩), (28, ⟨[], 346361707161442899450733625059757, 752⟩)], []⟩),
  (151, ⟨88, 23, [(6, ⟨[7960598843, 1499], 1, 0⟩), (10, ⟨[14864609], 1, 0⟩), (12, ⟨[], 141451988078598368963321713, 608⟩), (16, ⟨[], 73538851834886948286116255722820417, 808⟩), (18, ⟨[], 551384202790942883219906855223948809, 824⟩), (22, ⟨[], 159764764739136995908858213297392839887603, 952⟩)], []⟩),
  (599, ⟨8, 12, [(6, ⟨[], 46268622795238201, 384⟩), (10, ⟨[], 2200420115771923410745843, 560⟩)], [(19, 480)]⟩),
  (727, ⟨8, 13, [(4, ⟨[19587401, 14281], 1, 0⟩), (6, ⟨[19481464031], 1, 0⟩), (12, ⟨[], 37383924394683041135267816627, 664⟩)], [(181, 96), (281, 608)]⟩),
  (919, ⟨0, 4, [], [(971, 56)]⟩),
  (983, ⟨0, 3, [(2, ⟨[9391], 1, 0⟩)], []⟩),
  (1303, ⟨0, 3, [], [(359, 32)]⟩),
  (1367, ⟨0, 2, [], []⟩),
  (1559, ⟨0, 2, [], []⟩),
  (1879, ⟨0, 2, [], []⟩),
  (30103, ⟨8, 9, [(4, ⟨[4651], 1, 0⟩), (6, ⟨[], 242624280173460781009, 472⟩)], [(173, 968)]⟩),
  (2922391, ⟨0, 1, [], [(1709, 56)]⟩),
  (25646167, ⟨0, 2, [], [(17, 296)]⟩),
  (208097431, ⟨0, 1, [], [(547, 88)]⟩),
  (1274564409623, ⟨8, 3, [(2, ⟨[1220002291], 1, 0⟩)], [(307, 712)]⟩)]

private def bucket24 : List (ℕ × Row) := []

private def bucket25 : List (ℕ × Row) := [(89, ⟨1240, 22, [(2, ⟨[8011], 1, 0⟩), (4, ⟨[691], 1, 0⟩), (6, ⟨[502628805631], 1, 0⟩), (8, ⟨[8011], 1, 0⟩), (12, ⟨[2003], 29785404613009501, 376⟩), (14, ⟨[8011], 1, 0⟩), (16, ⟨[], 38319879329876787695150038009, 664⟩), (18, ⟨[], 124144491546329200451312931487339291, 816⟩), (20, ⟨[8011], 1, 0⟩)], []⟩),
  (281, ⟨8, 12, [(2, ⟨[727], 1, 0⟩), (8, ⟨[727], 1, 0⟩), (10, ⟨[], 3080431016586387089431411, 568⟩)], []⟩),
  (409, ⟨0, 8, [(4, ⟨[8971], 1, 0⟩), (6, ⟨[15919], 1, 0⟩)], []⟩),
  (601, ⟨0, 5, [], []⟩),
  (857, ⟨0, 4, [(2, ⟨[735307], 1, 0⟩)], []⟩),
  (1049, ⟨0, 3, [(2, ⟨[439], 1, 0⟩)], []⟩),
  (1433, ⟨0, 2, [], []⟩),
  (1753, ⟨0, 2, [], []⟩),
  (2137, ⟨0, 2, [], []⟩),
  (3673, ⟨0, 1, [], [(1151, 16)]⟩),
  (5209, ⟨0, 2, [], [(433, 72)]⟩),
  (28057, ⟨0, 10, [(4, ⟨[26383494491], 1, 0⟩)], [(167, 1128)]⟩),
  (175897, ⟨0, 1, [], [(67, 128)]⟩),
  (552793, ⟨0, 1, [], [(743, 128)]⟩),
  (6718489, ⟨0, 2, [], [(293, 320)]⟩),
  (48037081, ⟨0, 5, [], [(83, 824)]⟩),
  (232096537, ⟨0, 2, [], [(311, 272)]⟩),
  (11411291417, ⟨0, 3, [(2, ⟨[156841], 1, 0⟩)], [(83, 720)]⟩),
  (100648118041, ⟨0, 1, [], [(563, 80)]⟩)]

private def bucket26 : List (ℕ × Row) := []

private def bucket27 : List (ℕ × Row) := [(283, ⟨8, 16, [(4, ⟨[5064511], 1, 0⟩), (6, ⟨[2157039208787], 1, 0⟩), (10, ⟨[13718321], 1, 0⟩), (12, ⟨[], 128034808568577646348913, 536⟩)], [(521, 256)]⟩),
  (347, ⟨8, 9, [(4, ⟨[46753151], 1, 0⟩), (6, ⟨[44236319], 1, 0⟩)], []⟩),
  (859, ⟨0, 4, [], [(13, 40)]⟩),
  (1051, ⟨0, 9, [], [(307, 456)]⟩),
  (1307, ⟨0, 2, [], []⟩),
  (1499, ⟨8, 2, [], [(151, 32)]⟩),
  (1627, ⟨0, 2, [], []⟩),
  (2011, ⟨0, 2, [], []⟩),
  (2203, ⟨0, 2, [], []⟩),
  (2267, ⟨0, 2, [], []⟩),
  (3931, ⟨0, 11, [(6, ⟨[5694151], 1, 0⟩), (10, ⟨[], 881334826022584328370949542112654661, 832⟩)], [(617, 976)]⟩),
  (412891, ⟨0, 4, [], [(293, 448)]⟩),
  (1204507, ⟨0, 1, [], [(1097, 24)]⟩),
  (5076443, ⟨8, 2, [], [(223, 360)]⟩),
  (26383494491, ⟨0, 3, [], [(28057, 664)]⟩),
  (11016462577051, ⟨0, 3, [], [(149, 696)]⟩)]

private def bucket28 : List (ℕ × Row) := []

private def bucket29 : List (ℕ × Row) := [(29, ⟨7216, 2, [], []⟩),
  (157, ⟨344, 17, [(6, ⟨[1205476469], 1, 0⟩), (10, ⟨[], 321910472390668481, 400⟩), (12, ⟨[], 17363110560953191417787977, 584⟩), (16, ⟨[], 137141688616858069571325203831551601, 816⟩)], []⟩),
  (349, ⟨0, 9, [(4, ⟨[510031], 1, 0⟩), (6, ⟨[], 1812169199976451, 352⟩)], []⟩),
  (541, ⟨0, 6, [], [(86143, 48)]⟩),
  (733, ⟨0, 4, [], []⟩),
  (797, ⟨8, 4, [(2, ⟨[4051], 1, 0⟩)], []⟩),
  (1117, ⟨0, 3, [], []⟩),
  (1181, ⟨0, 3, [(2, ⟨[1395943], 1, 0⟩)], []⟩),
  (1373, ⟨0, 2, [], []⟩),
  (1693, ⟨0, 4, [], [(1259, 184)]⟩),
  (1949, ⟨0, 2, [], []⟩),
  (2141, ⟨0, 2, [], []⟩),
  (2269, ⟨0, 2, [], []⟩),
  (30941, ⟨8, 8, [(2, ⟨[14083, 433], 1, 0⟩)], [(13, 888)]⟩),
  (233437, ⟨8, 5, [(4, ⟨[4113721], 1, 0⟩)], [(367, 664)]⟩),
  (993821, ⟨0, 1, [], [(659, 16)]⟩),
  (11078936989, ⟨0, 1, [], [(991, 96)]⟩),
  (24903325661, ⟨0, 1, [], [(397, 248)]⟩),
  (96427561501, ⟨0, 1, [], [(557, 80)]⟩),
  (251059142817757, ⟨0, 2, [], [(251, 448)]⟩)]

private def bucket30 : List (ℕ × Row) := []

private def bucket31 : List (ℕ × Row) := [(31, ⟨5632, 30, [(6, ⟨[917087137], 1, 0⟩), (10, ⟨[150332843], 1, 0⟩), (12, ⟨[7908811, 2426789], 1, 0⟩), (16, ⟨[], 751670559138758105956097, 552⟩), (18, ⟨[571], 88770666332610762169, 456⟩), (22, ⟨[], 667110388134976008804624141476513, 760⟩), (28, ⟨[], 157239352376340524231485994405813969, 816⟩)], []⟩),
  (223, ⟨0, 15, [(6, ⟨[5076443, 1709, 491], 1, 0⟩), (10, ⟨[379721, 1676483623], 1, 0⟩), (12, ⟨[], 192301713437249830660141039, 608⟩)], []⟩),
  (479, ⟨8, 6, [(2, ⟨[5347], 1, 0⟩), (4, ⟨[52753304641], 1, 0⟩)], []⟩),
  (607, ⟨0, 5, [(4, ⟨[2229158741], 1, 0⟩)], []⟩),
  (863, ⟨0, 4, [], []⟩),
  (991, ⟨8, 24, [(6, ⟨[85581973, 11078936989], 1, 0⟩), (12, ⟨[11779], 76245442970561142995885817173227, 736⟩), (16, ⟨[], 447252277644063885250270822477529928428173, 968⟩), (18, ⟨[], 4453801665849590448512230498737182143291673202554399, 1200⟩), (22, ⟨[], 4463475802162202365730165345008683689093228430965524623320729, 1408⟩)], [(113, 1640)]⟩),
  (1439, ⟨0, 2, [], []⟩),
  (1567, ⟨0, 2, [], []⟩),
  (1759, ⟨0, 2, [], []⟩),
  (1823, ⟨0, 2, [], []⟩),
  (1951, ⟨0, 6, [], [(113, 416)]⟩),
  (2143, ⟨0, 2, [], []⟩),
  (2207, ⟨0, 2, [], []⟩),
  (5023, ⟨0, 1, [], [(953, 56)]⟩),
  (264031, ⟨0, 5, [], [(13, 648)]⟩),
  (598303, ⟨0, 1, [], [(773, 112)]⟩),
  (44236319, ⟨0, 1, [], [(347, 192)]⟩),
  (19481464031, ⟨0, 2, [], [(727, 536)]⟩),
  (21570026591, ⟨0, 1, [], [(3019, 256)]⟩)]

private def bucket32 : List (ℕ × Row) := []

private def bucket33 : List (ℕ × Row) := [(97, ⟨1216, 18, [(6, ⟨[20241187, 967], 1, 0⟩), (10, ⟨[], 837197335075000483, 416⟩), (12, ⟨[], 8224356155341457, 368⟩), (16, ⟨[], 62065212901958868055012327674641, 736⟩)], []⟩),
  (353, ⟨0, 9, [(2, ⟨[6577], 1, 0⟩), (4, ⟨[4201], 1, 0⟩), (6, ⟨[], 1940350890330343, 352⟩), (8, ⟨[6577], 1, 0⟩)], []⟩),
  (673, ⟨8, 5, [(4, ⟨[192811], 1, 0⟩)], []⟩),
  (929, ⟨8, 3, [(2, ⟨[5503], 1, 0⟩)], []⟩),
  (1249, ⟨0, 3, [], []⟩),
  (1697, ⟨0, 2, [], []⟩),
  (1889, ⟨0, 2, [], []⟩),
  (2017, ⟨0, 11, [(10, ⟨[], 4419297420801248089593523, 568⟩)], [(79, 800)]⟩),
  (2081, ⟨0, 2, [], []⟩),
  (2273, ⟨0, 2, [], []⟩),
  (8353, ⟨0, 3, [], [(87683177, 280)]⟩),
  (13537, ⟨0, 4, [], [(419, 360)]⟩),
  (30241, ⟨0, 1, [], [(10303, 112)]⟩),
  (384481, ⟨0, 1, [], [(17293, 40)]⟩),
  (927137, ⟨0, 1, [], [(397, 112)]⟩),
  (1396513, ⟨0, 3, [], [(83, 416)]⟩),
  (14864609, ⟨0, 4, [], [(151, 720)]⟩),
  (39449441, ⟨0, 5, [(2, ⟨[140521], 1, 0⟩)], [(79, 904)]⟩),
  (917087137, ⟨0, 4, [], [(31, 952)]⟩),
  (3276517921, ⟨0, 3, [], [(239, 616)]⟩),
  (372649725281, ⟨8, 2, [], [(10303, 616)]⟩)]

private def bucket34 : List (ℕ × Row) := []

private def bucket35 : List (ℕ × Row) := [(163, ⟨216, 19, [(6, ⟨[18871143464293], 1, 0⟩), (10, ⟨[], 579189657172292026411, 480⟩), (12, ⟨[], 353935270032444417543418921, 616⟩), (16, ⟨[], 1045385229073696091726753742628399, 760⟩), (18, ⟨[], 6638186796150908519200060724906649994573, 920⟩)], []⟩),
  (227, ⟨8, 15, [(2, ⟨[709], 1, 0⟩), (4, ⟨[2666986681], 1, 0⟩), (6, ⟨[947963087, 4999], 1, 0⟩), (8, ⟨[709], 1, 0⟩), (10, ⟨[517243], 1, 0⟩), (12, ⟨[], 63305062436853931201, 456⟩), (14, ⟨[709], 1, 0⟩)], []⟩),
  (419, ⟨8, 8, [(2, ⟨[13537], 1, 0⟩), (4, ⟨[996625831], 1, 0⟩), (6, ⟨[7603], 1, 0⟩)], []⟩),
  (547, ⟨8, 6, [(4, ⟨[208097431], 1, 0⟩)], []⟩),
  (739, ⟨0, 4, [], []⟩),
  (1123, ⟨0, 3, [], []⟩),
  (1187, ⟨0, 3, [], []⟩),
  (1571, ⟨0, 2, [], []⟩),
  (1699, ⟨0, 2, [], []⟩),
  (2083, ⟨0, 5, [], [(449, 320)]⟩),
  (2531, ⟨0, 8, [(6, ⟨[], 262981074155234889637, 472⟩)], [(107, 624)]⟩),
  (3491, ⟨0, 2, [], [(523, 112)]⟩),
  (5347, ⟨0, 4, [], [(479, 288)]⟩),
  (32099, ⟨0, 4, [], [(167, 472)]⟩),
  (1084451, ⟨0, 1, [], [(6577, 80)]⟩),
  (20241187, ⟨0, 3, [], [(97, 552)]⟩),
  (47691619, ⟨0, 3, [], [(23, 608)]⟩),
  (52379047267, ⟨0, 3, [], [(61, 784)]⟩),
  (465900166691, ⟨0, 3, [(2, ⟨[], 434995922491317607327, 472⟩)], [(179, 728)]⟩)]

private def bucket36 : List (ℕ × Row) := []

private def bucket37 : List (ℕ × Row) := [(37, ⟨4760, 23, [(6, ⟨[37140797], 1, 0⟩), (10, ⟨[1855860368209, 2663], 1, 0⟩), (12, ⟨[], 6765811783780036261, 432⟩), (16, ⟨[], 20685514809952653407837, 512⟩), (18, ⟨[], 17359221971967836881896586927, 656⟩), (22, ⟨[], 692212272557557726349195515994581, 760⟩)], []⟩),
  (101, ⟨840, 24, [(2, ⟨[10303], 1, 0⟩), (6, ⟨[15100497917], 1, 0⟩), (8, ⟨[10303], 1, 0⟩), (10, ⟨[2585122674619], 1, 0⟩), (12, ⟨[2891083442729], 1, 0⟩), (16, ⟨[], 495524866683236613273561451103, 688⟩), (18, ⟨[], 170902383709652215219813338051451, 744⟩), (20, ⟨[10303], 1, 0⟩), (22, ⟨[], 2674814932656234398364682705905741356866709, 984⟩)], []⟩),
  (229, ⟨0, 15, [(6, ⟨[215227848907], 1, 0⟩), (10, ⟨[], 398341412240537151131351, 544⟩), (12, ⟨[], 20889421999306008742479178021, 656⟩)], []⟩),
  (293, ⟨8, 11, [(2, ⟨[86143], 1, 0⟩), (4, ⟨[412891], 1, 0⟩), (6, ⟨[6718489], 1, 0⟩), (8, ⟨[86143], 1, 0⟩), (10, ⟨[], 210988204328838971959, 472⟩)], []⟩),
  (421, ⟨0, 8, [], []⟩),
  (613, ⟨8, 5, [(4, ⟨[20161], 1, 0⟩)], []⟩),
  (677, ⟨0, 5, [(2, ⟨[459007], 1, 0⟩), (4, ⟨[1901], 1, 0⟩)], []⟩),
  (997, ⟨0, 3, [], []⟩),
  (1061, ⟨0, 3, [], []⟩),
  (1381, ⟨0, 2, [], []⟩),
  (1637, ⟨0, 2, [], []⟩),
  (2213, ⟨0, 2, [], []⟩),
  (19301, ⟨0, 9, [(6, ⟨[], 1782803049176515245950183, 560⟩)], [(167, 1008)]⟩),
  (88741, ⟨0, 3, [], [(17, 360)]⟩),
  (2426789, ⟨0, 2, [], [(31, 336)]⟩),
  (351837221, ⟨0, 3, [(2, ⟨[], 1135682848007707, 344⟩)], [(709, 632)]⟩),
  (1445413861, ⟨0, 5, [], [(1723, 976)]⟩),
  (11488911589, ⟨0, 2, [], [(233, 520)]⟩),
  (12936304421, ⟨0, 2, [], [(337, 352)]⟩),
  (18871143464293, ⟨0, 3, [], [(163, 720)]⟩)]

private def bucket38 : List (ℕ × Row) := []

private def bucket39 : List (ℕ × Row) := [(103, ⟨528, 29, [(6, ⟨[585604027], 1, 0⟩), (10, ⟨[24837228904511, 27457], 1, 0⟩), (12, ⟨[313], 4599804903375193615897, 496⟩), (16, ⟨[], 9531993265696373376448650946993, 720⟩), (18, ⟨[], 1719123581448138027562643544243028633, 840⟩), (22, ⟨[], 382096079363662483730835826588152283, 824⟩), (28, ⟨[], 1493658648664006489393998788649990081056477, 976⟩)], []⟩),
  (167, ⟨8, 21, [(2, ⟨[28057], 1, 0⟩), (4, ⟨[19301], 1, 0⟩), (6, ⟨[31130721917], 1, 0⟩), (8, ⟨[28057], 1, 0⟩), (10, ⟨[32099, 1940599], 1, 0⟩), (12, ⟨[], 473375783427855652553947921, 616⟩), (14, ⟨[28057], 1, 0⟩), (16, ⟨[], 67575223230561311592283823, 600⟩), (18, ⟨[], 10268449314768133715916636356439123166297, 928⟩), (20, ⟨[28057], 1, 0⟩)], []⟩),
  (359, ⟨8, 9, [(4, ⟨[16656709681], 1, 0⟩), (6, ⟨[4019, 1303], 1, 0⟩)], []⟩),
  (487, ⟨0, 6, [], []⟩),
  (743, ⟨0, 4, [(2, ⟨[552793], 1, 0⟩)], []⟩),
  (1063, ⟨8, 5, [(4, ⟨[1291], 1, 0⟩)], [(719, 136)]⟩),
  (1319, ⟨0, 2, [], []⟩),
  (1447, ⟨0, 2, [], []⟩),
  (1511, ⟨0, 2, [], []⟩),
  (1831, ⟨0, 2, [], []⟩),
  (2087, ⟨0, 2, [], []⟩),
  (2663, ⟨0, 2, [], [(37, 104)]⟩),
  (5479, ⟨0, 3, [], [(79, 248)]⟩),
  (9511, ⟨0, 1, [], [(569, 72)]⟩),
  (1395943, ⟨0, 1, [], [(1181, 16)]⟩),
  (996625831, ⟨0, 1, [], [(419, 216)]⟩),
  (1676483623, ⟨0, 1, [], [(223, 16)]⟩)]

private def bucket40 : List (ℕ × Row) := []

private def bucket41 : List (ℕ × Row) := [(41, ⟨3848, 30, [(2, ⟨[1723], 1, 0⟩), (6, ⟨[113229229], 1, 0⟩), (8, ⟨[1723], 1, 0⟩), (10, ⟨[4499415031], 1, 0⟩), (12, ⟨[17615988547, 110969, 11831], 1, 0⟩), (16, ⟨[], 65353006687519380705093457, 600⟩), (18, ⟨[], 8759939737000245511941799, 576⟩), (20, ⟨[1723], 1, 0⟩), (22, ⟨[], 10919610054116823386575609431067, 720⟩), (26, ⟨[1723], 1, 0⟩), (28, ⟨[], 71613420061852753096102806653829320929859, 944⟩)], []⟩),
  (233, ⟨8, 15, [(4, ⟨[95483851], 1, 0⟩), (6, ⟨[11488911589], 1, 0⟩), (10, ⟨[], 20592037022359530080981, 512⟩), (12, ⟨[], 8906195099362022915492443, 576⟩)], []⟩),
  (617, ⟨0, 16, [(2, ⟨[3931], 1, 0⟩), (4, ⟨[145159381141], 1, 0⟩), (8, ⟨[3931], 1, 0⟩), (12, ⟨[], 38592181531151807801943457426099, 728⟩), (14, ⟨[3931], 1, 0⟩)], [(113, 784)]⟩),
  (809, ⟨0, 4, [], []⟩),
  (937, ⟨0, 3, [], []⟩),
  (1129, ⟨0, 3, [], []⟩),
  (1193, ⟨8, 3, [(2, ⟨[1424443], 1, 0⟩)], []⟩),
  (1321, ⟨0, 2, [], []⟩),
  (2089, ⟨0, 2, [], []⟩),
  (2153, ⟨0, 2, [], []⟩),
  (2281, ⟨0, 2, [], []⟩),
  (2857, ⟨8, 4, [], [(139, 296)]⟩),
  (4201, ⟨0, 4, [], [(353, 320)]⟩),
  (15401, ⟨0, 1, [], [(131, 8)]⟩),
  (140521, ⟨0, 4, [], [(39449441, 504)]⟩),
  (156841, ⟨0, 2, [], [(11411291417, 192)]⟩),
  (3500201, ⟨0, 5, [(2, ⟨[28411], 1, 0⟩)], [(43, 800)]⟩),
  (87683177, ⟨8, 4, [(2, ⟨[8353], 1, 0⟩)], [(139, 704)]⟩),
  (201261481, ⟨0, 5, [], [(691, 960)]⟩),
  (2891083442729, ⟨0, 2, [], [(101, 600)]⟩)]

private def bucket42 : List (ℕ × Row) := []

private def bucket43 : List (ℕ × Row) := [(43, ⟨3920, 23, [(4, ⟨[3500201], 1, 0⟩), (10, ⟨[6038099], 1, 0⟩), (12, ⟨[], 40911050578149780601, 456⟩), (16, ⟨[], 216177342546567307679383, 536⟩), (18, ⟨[], 99175288689375807257, 464⟩), (22, ⟨[], 884148445987561332939645066201750893, 832⟩)], []⟩),
  (107, ⟨792, 22, [(4, ⟨[627091], 1, 0⟩), (6, ⟨[1214826131], 1, 0⟩), (10, ⟨[2531], 1, 0⟩), (12, ⟨[], 17354493736051281660371, 512⟩), (16, ⟨[], 298001434996696772340986314384801, 752⟩), (18, ⟨[], 1458367844971174212254357, 560⟩)], []⟩),
  (491, ⟨8, 8, [(2, ⟨[6529], 1, 0⟩)], [(223, 96)]⟩),
  (619, ⟨0, 5, [], []⟩),
  (683, ⟨8, 4, [], []⟩),
  (811, ⟨0, 5, [], [(941, 64)]⟩),
  (1259, ⟨8, 5, [(2, ⟨[1693], 1, 0⟩)], [(113, 184)]⟩),
  (1451, ⟨0, 2, [], []⟩),
  (1579, ⟨0, 2, [], []⟩),
  (2027, ⟨0, 2, [], []⟩),
  (4651, ⟨0, 6, [], [(30103, 496)]⟩),
  (95531, ⟨0, 7, [(6, ⟨[], 1805462172200657056568965897, 632⟩)], [(173, 848)]⟩),
  (192811, ⟨0, 1, [], [(673, 8)]⟩),
  (579883, ⟨0, 2, [], [(761, 304)]⟩),
  (150332843, ⟨0, 4, [(2, ⟨[840241], 1, 0⟩)], [(31, 792)]⟩),
  (13739597803, ⟨0, 1, [], [(317, 256)]⟩),
  (805243954219, ⟨0, 2, [], [(59, 592)]⟩),
  (4242586390571, ⟨0, 2, [], [(61, 592)]⟩),
  (25977783867691, ⟨0, 1, [], [(10627, 40)]⟩),
  (32528030679467, ⟨0, 3, [(2, ⟨[], 1058072779884378909726083557, 624⟩)], [(313, 736)]⟩)]

private def bucket44 : List (ℕ × Row) := []

private def bucket45 : List (ℕ × Row) := [(109, ⟨704, 23, [(4, ⟨[24061], 1, 0⟩), (6, ⟨[53306107], 1, 0⟩), (10, ⟨[9967], 23971944503021153, 376⟩), (12, ⟨[], 2838707974206810175409941, 568⟩), (16, ⟨[], 400706797255068758036954693985521, 752⟩), (18, ⟨[], 2664128404134007786366568953129253, 776⟩), (22, ⟨[], 17292468164115937822775139251397028589, 864⟩)], []⟩),
  (173, ⟨128, 19, [(2, ⟨[30103], 1, 0⟩), (4, ⟨[95531], 1, 0⟩), (6, ⟨[8576317], 1, 0⟩), (8, ⟨[30103], 1, 0⟩), (10, ⟨[], 1050148826719336195721, 488⟩), (12, ⟨[], 4604380875173944579871833, 568⟩), (14, ⟨[30103], 1, 0⟩), (16, ⟨[], 576601210794774030777521445754267, 760⟩), (18, ⟨[], 12135078677104344006949726606153368979, 856⟩)], []⟩),
  (557, ⟨8, 6, [(4, ⟨[96427561501], 1, 0⟩)], []⟩),
  (877, ⟨0, 4, [], []⟩),
  (941, ⟨0, 3, [(2, ⟨[811], 1, 0⟩)], []⟩),
  (1069, ⟨0, 3, [], []⟩),
  (1453, ⟨0, 4, [], [(131, 192)]⟩),
  (1709, ⟨8, 3, [(2, ⟨[2922391], 1, 0⟩)], [(223, 112)]⟩),
  (1901, ⟨0, 2, [], [(677, 8)]⟩),
  (2029, ⟨0, 2, [], []⟩),
  (2221, ⟨0, 2, [], []⟩),
  (2861, ⟨0, 8, [(2, ⟨[430957], 1, 0⟩), (6, ⟨[], 548604002128702866067, 480⟩)], [(149, 600)]⟩),
  (19501, ⟨0, 3, [], [(503, 272)]⟩),
  (60589, ⟨0, 1, [], [(887, 80)]⟩),
  (430957, ⟨0, 4, [], [(2861, 496)]⟩),
  (56277101, ⟨0, 1, [], [(593, 56)]⟩),
  (113229229, ⟨0, 5, [], [(41, 1032)]⟩),
  (217869037, ⟨0, 2, [], [(443, 408)]⟩),
  (5908670381, ⟨0, 2, [], [(277, 488)]⟩),
  (19408913261, ⟨0, 2, [], [(373, 288)]⟩),
  (126867415853933, ⟨0, 3, [(2, ⟨[], 98744424573342927503113021, 600⟩)], [(67, 1056)]⟩)]

private def bucket46 : List (ℕ × Row) := []

private def bucket47 : List (ℕ × Row) := [(47, ⟨4384, 2, [], []⟩),
  (239, ⟨8, 14, [(2, ⟨[3019], 1, 0⟩), (4, ⟨[3276517921], 1, 0⟩), (8, ⟨[3019], 1, 0⟩), (10, ⟨[], 26550464126812634441687, 520⟩), (12, ⟨[], 1505656684590852648797983, 560⟩)], []⟩),
  (367, ⟨8, 22, [(6, ⟨[233437, 92882357], 1, 0⟩), (10, ⟨[1783], 24928392738061853664119, 520⟩), (12, ⟨[], 112954068984392784784168156157, 672⟩), (16, ⟨[], 454406051013462760838522105594576896399, 896⟩), (18, ⟨[], 14627635688583596304904549227422284256181294097, 1072⟩)], [(83, 928)]⟩),
  (431, ⟨0, 7, [(6, ⟨[1009], 1, 0⟩)], []⟩),
  (751, ⟨0, 4, [], []⟩),
  (1327, ⟨0, 2, [], []⟩),
  (1583, ⟨0, 2, [], []⟩),
  (2287, ⟨0, 2, [], []⟩),
  (9391, ⟨0, 1, [], [(983, 56)]⟩),
  (9967, ⟨0, 3, [], [(109, 296)]⟩),
  (11503, ⟨0, 3, [], [(467, 304)]⟩),
  (15919, ⟨0, 1, [], [(409, 96)]⟩),
  (153436090543, ⟨0, 3, [], [(73, 816)]⟩)]

private def bucket48 : List (ℕ × Row) := []

private def bucket49 : List (ℕ × Row) := [(113, ⟨112, 32, [(2, ⟨[991], 1, 0⟩), (8, ⟨[991], 1, 0⟩), (10, ⟨[617], 555085255645420259, 408⟩), (12, ⟨[68147, 1951, 802198966531], 1, 0⟩), (16, ⟨[1259], 566356365970842946503877118579, 688⟩), (18, ⟨[], 9104841786285852222140180721263281123, 856⟩), (22, ⟨[], 1484520425576434196455942238665054573307722183, 1048⟩), (26, ⟨[991], 1, 0⟩), (28, ⟨[], 3090699901812715724400209560241181333420642869189106280381, 1336⟩), (30, ⟨[], 126897578926837836285743652330288245808515076516642116058473, 1368⟩)], []⟩),
  (241, ⟨8, 14, [(6, ⟨[63113, 3117376319], 1, 0⟩), (10, ⟨[], 13625956967612438879, 440⟩), (12, ⟨[], 1698257678577380445298567, 560⟩)], []⟩),
  (433, ⟨0, 7, [(6, ⟨[5209], 1, 0⟩)], [(30941, 8)]⟩),
  (881, ⟨0, 4, [(2, ⟨[40897], 1, 0⟩)], []⟩),
  (1009, ⟨0, 4, [], [(431, 64)]⟩),
  (1201, ⟨0, 3, [], []⟩),
  (1777, ⟨0, 2, [], []⟩),
  (2161, ⟨0, 4, [], [(593, 200)]⟩),
  (6449, ⟨0, 2, [], [(139, 152)]⟩),
  (6577, ⟨8, 5, [(4, ⟨[1084451], 1, 0⟩)], [(353, 456)]⟩),
  (33457, ⟨0, 2, [], [(659, 168)]⟩),
  (830833, ⟨0, 7, [(6, ⟨[], 328914448003502041859441764822572343, 824⟩)], [(911, 1080)]⟩),
  (840241, ⟨0, 3, [], [(150332843, 360)]⟩),
  (13718321, ⟨0, 2, [], [(283, 336)]⟩),
  (52274161, ⟨0, 1, [], [(463, 168)]⟩),
  (4802611441, ⟨0, 3, [], [(263, 536)]⟩),
  (16656709681, ⟨0, 2, [], [(359, 304)]⟩)]

private def bucket50 : List (ℕ × Row) := []

private def bucket51 : List (ℕ × Row) := [(179, ⟨80, 19, [(6, ⟨[465900166691], 1, 0⟩), (10, ⟨[], 1476506973452541937787, 488⟩), (12, ⟨[], 13773436437177678648842599, 584⟩), (16, ⟨[], 8614271778343053099690062630693, 712⟩), (18, ⟨[], 35792133474583554973841412894654212574781, 936⟩)], []⟩),
  (307, ⟨8, 17, [(4, ⟨[1051, 1621], 1, 0⟩), (6, ⟨[1274564409623], 1, 0⟩), (10, ⟨[], 12135499643725165489, 440⟩), (12, ⟨[], 20390887542170848365521, 512⟩), (16, ⟨[], 22053675034602274485575902995876173, 792⟩)], [(17, 424)]⟩),
  (499, ⟨0, 6, [], []⟩),
  (563, ⟨0, 6, [(2, ⟨[10243], 1, 0⟩), (4, ⟨[100648118041], 1, 0⟩)], []⟩),
  (691, ⟨8, 19, [(6, ⟨[201261481], 1, 0⟩), (10, ⟨[], 24854751785966517721989384461, 656⟩), (12, ⟨[], 11867671737515078848413213281823433, 792⟩), (16, ⟨[], 6107647843075281563923824418421953565086099, 992⟩), (18, ⟨[], 1291914609293426832775792841959712034923417907022909, 1184⟩)], [(89, 904), (149, 208)]⟩),
  (883, ⟨0, 12, [(10, ⟨[], 12542130584817661821301955131, 648⟩)], [(199, 632)]⟩),
  (947, ⟨0, 3, [], []⟩),
  (1459, ⟨0, 2, [], []⟩),
  (1523, ⟨0, 2, [], []⟩),
  (1907, ⟨0, 2, [], []⟩),
  (2099, ⟨0, 2, [], []⟩),
  (4019, ⟨0, 2, [], [(359, 136)]⟩),
  (5107, ⟨0, 6, [], [(311, 536)]⟩),
  (7603, ⟨0, 2, [], [(419, 80)]⟩),
  (68147, ⟨8, 4, [], [(113, 512)]⟩),
  (5229043, ⟨0, 5, [(4, ⟨[], 4951217315114730776265551, 568⟩)], [(13, 832)]⟩),
  (160174771, ⟨0, 1, [], [(257, 176)]⟩),
  (1220002291, ⟨0, 1, [], [(1274564409623, 64)]⟩)]

private def bucket52 : List (ℕ × Row) := []

private def bucket53 : List (ℕ × Row) := [(53, ⟨3104, 19, [(6, ⟨[778986167], 1, 0⟩), (10, ⟨[], 178250690949465223, 400⟩), (12, ⟨[11681692691969], 1, 0⟩), (16, ⟨[], 121936356626073149, 392⟩), (18, ⟨[], 48462152114082501880441639027, 664⟩)], []⟩),
  (181, ⟨0, 20, [(6, ⟨[4338835663], 1, 0⟩), (10, ⟨[727], 52198426022458982993, 456⟩), (12, ⟨[], 1243222805588133145313080453, 624⟩), (16, ⟨[], 1334330052880007782765169510725896497, 840⟩), (18, ⟨[], 43713986862401934971169718340891095138399, 944⟩)], []⟩),
  (373, ⟨8, 9, [(4, ⟨[19408913261], 1, 0⟩), (6, ⟨[93115265278967], 1, 0⟩)], []⟩),
  (757, ⟨0, 12, [(10, ⟨[], 695253001351430256034674463, 624⟩)], [(59, 624)]⟩),
  (821, ⟨0, 4, [], []⟩),
  (1013, ⟨0, 3, [(2, ⟨[14071], 1, 0⟩)], []⟩),
  (1973, ⟨0, 2, [], []⟩),
  (2293, ⟨0, 2, [], []⟩),
  (62060021, ⟨0, 4, [], [(19, 808)]⟩),
  (92882357, ⟨8, 2, [], [(367, 424)]⟩),
  (123210869, ⟨8, 2, [], [(131, 432)]⟩),
  (192750517, ⟨0, 2, [], [(263, 408)]⟩),
  (1205476469, ⟨0, 3, [(2, ⟨[], 1453173518518184431, 416⟩)], [(157, 640)]⟩),
  (2919196853, ⟨0, 1, [], [(17, 96)]⟩),
  (41284013010997, ⟨0, 1, [], [(571, 248)]⟩)]

private def bucket54 : List (ℕ × Row) := []

private def bucket55 : List (ℕ × Row) := [(311, ⟨8, 10, [(2, ⟨[5107], 1, 0⟩), (6, ⟨[232096537], 1, 0⟩), (8, ⟨[5107], 1, 0⟩)], []⟩),
  (439, ⟨8, 8, [(4, ⟨[37226181521], 1, 0⟩), (6, ⟨[14255627], 1, 0⟩)], [(1049, 40)]⟩),
  (503, ⟨0, 6, [(2, ⟨[19501], 1, 0⟩), (4, ⟨[64141071121], 1, 0⟩)], []⟩),
  (631, ⟨0, 8, [], [(587, 208)]⟩),
  (823, ⟨0, 4, [], []⟩),
  (887, ⟨0, 3, [(2, ⟨[60589], 1, 0⟩)], []⟩),
  (1399, ⟨0, 2, [], []⟩),
  (1783, ⟨0, 5, [(4, ⟨[67271], 1, 0⟩)], [(367, 288)]⟩),
  (1847, ⟨0, 2, [], []⟩),
  (2039, ⟨0, 2, [], []⟩),
  (11831, ⟨8, 2, [], [(41, 200)]⟩),
  (14071, ⟨0, 1, [], [(1013, 48)]⟩),
  (1940599, ⟨0, 2, [], [(167, 184)]⟩),
  (778986167, ⟨0, 3, [(2, ⟨[], 606819449156338057, 408⟩)], [(53, 584)]⟩),
  (4499415031, ⟨0, 4, [], [(41, 856)]⟩),
  (93115265278967, ⟨0, 1, [], [(373, 144)]⟩)]

private def bucket56 : List (ℕ × Row) := []

private def bucket57 : List (ℕ × Row) := [(313, ⟨0, 18, [(6, ⟨[32528030679467], 1, 0⟩), (10, ⟨[], 45496715226775242238997, 520⟩), (12, ⟨[], 68230482393564369051965163217, 664⟩), (16, ⟨[], 8513323650861412285292940499857514436561, 928⟩)], [(103, 464)]⟩),
  (569, ⟨8, 5, [(4, ⟨[9511], 1, 0⟩)], []⟩),
  (761, ⟨8, 6, [(2, ⟨[579883], 1, 0⟩)], [(67, 184)]⟩),
  (953, ⟨8, 3, [(2, ⟨[5023], 1, 0⟩)], []⟩),
  (1657, ⟨0, 2, [], []⟩),
  (1721, ⟨0, 2, [], []⟩),
  (1913, ⟨0, 2, [], []⟩),
  (2297, ⟨0, 2, [], []⟩),
  (5113, ⟨8, 9, [(6, ⟨[14686393], 1, 0⟩)], [(71, 792)]⟩),
  (5881, ⟨0, 4, [], [(1214826131, 360)]⟩),
  (18041, ⟨0, 6, [], [(13, 664)]⟩),
  (70841, ⟨8, 8, [(2, ⟨[128341], 1, 0⟩)], [(19, 944)]⟩),
  (110969, ⟨0, 2, [], [(41, 264)]⟩),
  (461561, ⟨0, 4, [], [(73, 496)]⟩),
  (704761, ⟨0, 1, [], [(839, 96)]⟩),
  (2180921, ⟨0, 2, [], [(331, 224)]⟩),
  (4113721, ⟨0, 1, [], [(233437, 88)]⟩),
  (14686393, ⟨0, 2, [], [(5113, 240)]⟩),
  (2666986681, ⟨0, 3, [], [(227, 664)]⟩)]

private def bucket58 : List (ℕ × Row) := []

private def bucket59 : List (ℕ × Row) := [(59, ⟨2504, 23, [(2, ⟨[3541], 1, 0⟩), (6, ⟨[757, 4691], 1, 0⟩), (8, ⟨[3541], 1, 0⟩), (10, ⟨[805243954219], 1, 0⟩), (12, ⟨[], 1809873235795386729241, 488⟩), (16, ⟨[], 361353204962363828785531, 544⟩), (18, ⟨[], 133697756407027732618836578191, 672⟩), (20, ⟨[3541], 1, 0⟩), (22, ⟨[], 3510560793849907751974626892589, 704⟩)], []⟩),
  (251, ⟨0, 14, [(2, ⟨[1471], 1, 0⟩), (6, ⟨[251059142817757], 1, 0⟩), (8, ⟨[1471], 1, 0⟩), (10, ⟨[], 996485371546731729076261, 552⟩), (12, ⟨[], 62779574892815645663533519513, 664⟩)], []⟩),
  (379, ⟨0, 9, [], []⟩),
  (443, ⟨8, 12, [(6, ⟨[217869037], 1, 0⟩), (10, ⟨[], 4648227196802681694379, 496⟩)], [(67, 368)]⟩),
  (571, ⟨8, 10, [(6, ⟨[41284013010997], 1, 0⟩)], [(31, 16), (461, 312)]⟩),
  (827, ⟨8, 4, [(2, ⟨[684757], 1, 0⟩)], []⟩),
  (1019, ⟨0, 3, [], []⟩),
  (1531, ⟨0, 2, [], []⟩),
  (1723, ⟨8, 16, [(4, ⟨[1445413861], 1, 0⟩), (10, ⟨[], 1767667399325495343379133, 560⟩), (12, ⟨[], 55226652022619479793648525108175427, 800⟩)], [(41, 1200)]⟩),
  (1787, ⟨0, 2, [], []⟩),
  (1979, ⟨0, 2, [], []⟩),
  (3323, ⟨8, 2, [], [(73, 128)]⟩),
  (4091, ⟨0, 1, [], [(86143, 8)]⟩),
  (28411, ⟨0, 4, [], [(3500201, 456)]⟩),
  (38971, ⟨0, 1, [], [(2003, 40)]⟩),
  (517243, ⟨0, 2, [], [(227, 288)]⟩),
  (1424443, ⟨0, 1, [], [(1193, 8)]⟩),
  (53306107, ⟨0, 5, [(4, ⟨[], 8074355653340698936673238920201, 712⟩)], [(109, 896)]⟩),
  (585604027, ⟨0, 6, [(4, ⟨[], 44869290061550428223518235328061, 736⟩)], [(103, 1184)]⟩),
  (7960598843, ⟨0, 4, [(2, ⟨[], 63371133947133537493, 456⟩)], [(151, 928)]⟩),
  (2141993519227, ⟨0, 1, [], [(17, 168)]⟩),
  (2585122674619, ⟨0, 3, [], [(101, 704)]⟩)]

private def bucket60 : List (ℕ × Row) := []

private def bucket61 : List (ℕ × Row) := [(61, ⟨2376, 23, [(6, ⟨[52379047267], 1, 0⟩), (10, ⟨[4242586390571], 1, 0⟩), (12, ⟨[], 2698588123869212594293, 496⟩), (16, ⟨[], 362759437743508955104646759, 616⟩), (18, ⟨[], 607127818287731321660577427051, 688⟩), (22, ⟨[], 40957844886377442763169709027626155549, 872⟩)], []⟩),
  (317, ⟨8, 10, [(6, ⟨[13739597803], 1, 0⟩)], []⟩),
  (509, ⟨8, 6, [(2, ⟨[6037], 1, 0⟩)], []⟩),
  (701, ⟨8, 4, [(2, ⟨[492103], 1, 0⟩)], []⟩),
  (829, ⟨0, 4, [], []⟩),
  (1021, ⟨0, 3, [], []⟩),
  (1213, ⟨0, 3, [], []⟩),
  (1277, ⟨0, 2, [], []⟩),
  (1597, ⟨0, 2, [], []⟩),
  (1789, ⟨0, 2, [], []⟩),
  (2237, ⟨0, 2, [], []⟩),
  (24061, ⟨0, 9, [(6, ⟨[], 1750240756974145601201, 488⟩)], [(109, 1000)]⟩),
  (8576317, ⟨0, 4, [], [(173, 728)]⟩),
  (37140797, ⟨0, 4, [(2, ⟨[51157], 1, 0⟩)], [(37, 688)]⟩),
  (15100497917, ⟨0, 4, [(2, ⟨[], 228025037356421836807, 472⟩)], [(101, 920)]⟩),
  (31130721917, ⟨0, 4, [(2, ⟨[], 1990436931425263, 352⟩)], [(167, 896)]⟩),
  (232611722621, ⟨8, 2, [], [(17293, 608)]⟩)]

private def bucket62 : List (ℕ × Row) := []

private def bucket63 : List (ℕ × Row) := [(127, ⟨632, 19, [(4, ⟨[262209281], 1, 0⟩), (10, ⟨[], 47834644354838156839, 456⟩), (12, ⟨[], 17745074512381246528093441, 584⟩), (16, ⟨[], 4616286038541669433183364625464321, 776⟩), (18, ⟨[], 74456077515638586287814488044114033537, 880⟩)], []⟩),
  (191, ⟨8, 18, [(6, ⟨[10627, 183569], 1, 0⟩), (10, ⟨[], 64955127378814706256961, 528⟩), (12, ⟨[92041], 1, 0⟩), (16, ⟨[], 3153651086937051299292748168322873857, 848⟩)], []⟩),
  (383, ⟨8, 8, [(2, ⟨[147073], 1, 0⟩), (6, ⟨[24918639887359], 1, 0⟩)], []⟩),
  (1087, ⟨0, 11, [(6, ⟨[], 1651113709150307137, 416⟩), (10, ⟨[], 381890583129299203178561, 544⟩)], [(257, 680)]⟩),
  (1151, ⟨8, 3, [(2, ⟨[3673], 1, 0⟩)], []⟩),
  (1279, ⟨0, 2, [], []⟩),
  (1471, ⟨0, 11, [(10, ⟨[], 4532707776990342372167053, 568⟩)], [(251, 704)]⟩),
  (1663, ⟨0, 2, [], []⟩),
  (2111, ⟨0, 2, [], []⟩),
  (2239, ⟨0, 2, [], []⟩),
  (5503, ⟨0, 2, [], [(929, 64)]⟩),
  (10303, ⟨8, 11, [(4, ⟨[372649725281, 30241], 1, 0⟩), (6, ⟨[], 9419343444813078071359, 504⟩), (10, ⟨[], 13479666657447977494975605754806702753473, 928⟩)], [(101, 1128)]⟩),
  (86143, ⟨0, 5, [(4, ⟨[541, 4091], 1, 0⟩)], [(293, 576)]⟩),
  (459007, ⟨0, 2, [], [(677, 160)]⟩),
  (5064511, ⟨0, 5, [], [(283, 728)]⟩),
  (46753151, ⟨0, 2, [], [(347, 328)]⟩),
  (3117376319, ⟨0, 1, [], [(241, 232)]⟩),
  (502628805631, ⟨0, 3, [], [(89, 808)]⟩),
  (24837228904511, ⟨0, 2, [], [(103, 504)]⟩),
  (24918639887359, ⟨0, 1, [], [(383, 128)]⟩)]

def table : Table := #[bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9, bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19, bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29, bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39, bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49, bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59, bucket60, bucket61, bucket62, bucket63]

def support : ℕ := fromLimbs [21221416687098105731402392508766989322365531627069201209205533977267595262815, 73330365202127000662870002463153634887363572527361616973816720893604145694531, 91541624341574584657663807946707001370784172938401868480944549646844934394254, 28904260119509195667932268711648428384657050739820662465949083438498446704131, 43128372926405182243691533033170804374898454775977459773888711331677004250370, 93934816085887954510448960276636801943655252144222932003689465371404274276334, 61635553436191501281287504601754895073791201137578466060737783377017189399097, 34710075262059811351663102182306567589352037112785081012245522931766723181341, 83460290330419825491357680512214137185319180116169253779416440025462276574706, 55373210070012792386587991454328852648648285479680779910617227569778843497822, 79275126490243054552337884794100354797624575462945375102017137037639635511647, 11574220907077851995743453524723500187795920029840568470304568263534928638690, 63277631511374092631033039697181466567272949404967470170513308304522379903027, 68686716932844225756829155408905226659698221414273560084465094851375735242284, 108965710304774457058486188126024103282529987705343281832602360348505274855477, 107989245919176132959923620113590748191903168835792112329639145902416893929891, 101382089477578416938300448717906336241951307576864257454682486772041160118122, 108403221585130181865435714820812611879849781794361031856147518983597346390742, 40889695934909923562450534013743677425302723156022654253025822245522410916, 82049817179923787363562295468629102744103447354100004179690406689309685036776, 31931566805299276011371113602767773470084414092820516601618489567206569220552, 61202836576205095437076834450982552186839556693412695262463005607077949716099, 40104687170276545324891592663965091734069447120718090007350087908028971071709, 12438099267497000766047346925920414084706193962137761782074011682700838822329, 17863891505420832064814150718675179974103415863977045861811848188622345393974, 47077281613903261581720575388756707044472386503768289055887759325697296341808, 6159703854726422850327292990499091526879790621657695113562590230351490443750, 10097031185531544337482964802212967826081386255156125391299198473821132784688, 14589524810535532885125522900321260964003109953322556044024842352855616425498, 62109328899326954355821008010210990586598312839925014778821816113638679464246, 81430988762431981412371058514494034871965458551781946308187367253265633777002, 41046664731052641843409652983625954428228908775343633170808703385726966659357, 83774635925749205781927420393830401453426641838469191631848411827752400855647, 21726594096824163316535514746532970074754628320860217583771698923222623342644, 75384428363994473536171047941196329550430410269793103231438120937099166289581, 66030149995608783358854222419491232615591984094849306332095031603155610903643, 111143566887028824730172354294102985947938071509692218744695027664654455828391, 24474819582179850133160857153074156558886743595625109182748526730490958917953, 200931454257535969869622244408975817130993477687621469729321778341238628491, 25312175092162450704233309957722694846830240489058366029045512660678759883482, 87996808692075569375650224952513288305614085739348571900258774335020580554657, 15525483670491472876195133654891120940626589837039023402640127853024060859809, 3052460747302886887731933077602537726062201599155762750108747506307947334025, 56197176643961248489422403741040085305964682485067063382245093817943789468421, 47836638037794828541189999040217821305437402999493856466416652711156946235353, 25704106997758360667002159059116301842273330943788723231575971114675178122258, 59894731389268927390790971395653652627197474092899623454818628784750056409597, 106709464504871322021568723444607481767066362608163146166345191554808331055541, 76056118913859456067456049883679254618030248524769662621421015343459837424959, 28372312381619302359581527764347581179900859661874871351866251401921114486876, 52996849156152501682900248672290236892282454343134927682935187977820114652202, 42728752048414687300243953585549705478417944785928962696304255383793897965655, 88290936496259707553245767049167942489626713758003963744372252654777732439837, 36241046558870282363443081736965972805804983817820857891354574409517016993214, 36566135164886784378522206566668322004682716145002513475976895356693312509078, 100674818931463493716185791094229227784644984154967449592216368811129948131749, 78746420938990859601301578716522050709451047398386649815867350005192691875622, 4417153937160072241780578791851190480987658159960211147149830287476848446558, 29032233399057134812025431349342764243256513027317609464875244299167611362735, 29263845489184970172095347792237419934731013803046830249417806874439094979899, 84628314321565860350317176968344695835721249144214341450156438143097524494475, 54350823222555517057940261459755337662151973297001625007660407104804871392375, 36229769618942681408966405058397679565184282716689195628958799972754637702441, 73939396358685985118198245763568751550655128250063741417240311967877739563656, 109985320420004252138995349607297773445985736072272732767829083787396408467096, 60402962304808082835935189570849400321241293236139472045341628869464686522411, 113818797811810340692757919529680753579571060953476838126361965050397282892997, 45880373391327115692332987073815516922447604231710831684726692984617737705957, 141250650790190611067114007415886719322780545764329034279491879635996954627, 103746184072001971054744664462755743214622930265314812872721588899732115065189, 15776302052147391122605244282166920599349048067308939004711767403629559009275, 33922914656355524020995646138670640230783806555117307208024074255005025439967, 170697325042180673410687412361237671612068144716174607706055677652270077875, 72276436244441855026900797380493938992113784061214984577844252520989805244925, 12297536139596905075215048913222665396266302102050194400380947056523249136605, 51198088912434830721758585796273822396510503803042563446681491994412129926682, 97764912889273891040373938683435211991612553510633829990832224810070353502324, 30361856782848196596901762737843513900465858641823268209146715147524680117902, 29495470746073878455566397670379963374637052602202542045766106136709698783993, 44580505255407945493770095561189564811050800731244204985973450877467120824370, 58503388722698037835840938059383564466623570131919761820577598039425380102410, 9992699103912269084580203751630722834935141181200040928697272104340395537053, 63335966634851849610161270615049751959705533439923441251385525166331083178200, 75286281670595791368919436264883346126178903651024486048792140612096184996772, 47076226716075591175923946871642778820534285201759620259573641351220209414859, 103994294257640097380728798757891461497135269529174826867492478721316535361461, 16625812657653]

private def inverse : ℕ := fromLimbs [11158403700718491752182734421766564388066009578114666828767339001788781208297, 97171574753686984111619113229748324157158399314842200675601261202496332869270, 29614862482268090978792209244374770873126544801787186118840179548464558904900, 63615010111138388962359614469814412016364569507955581198913728686841468990966, 19549953505807122973521876477116029653322757005640529265694560256964462543557, 69079052005689508056296997504976247154959298951077596740639320859897515399023, 112753652642520319498601101391004032859291528744349217553524082386659644085489, 43179851846183503521288399945737674926190566315294388196729589821891197867359, 662817187944466693117730273752484535624700940346425673836897731336589165068, 17003666562032586235407646131338039846087078603895695203234881983974750767742, 69333677921892706537825688521923957711538522365434181495527435744261087852600, 5698167074783251187640187647208061481249245824232881646236807528699165704844, 82730233917837560127384887891602740377495489341389993136944248355240719018971, 114385981114586312447856962647896627612139226784116458833081351419845297916741, 106369001375341676597076042385722340652918930816361724468165391046991516733311, 44836414220024087521331667081500146066260404133626555366891723400638471005183, 52584710677207524086721066677513512738760675277902362141978180353322624250174, 24928806802721276350674998580824543196624913230122955987698207117735279542210, 93862402780601530392433860289964215795175122891280778521984088733658361947349, 886342850828180393453046191192925217006561481205493451890100140294172262267, 31595628974959608010688003985899125557538194825651072336469665237338853695733, 115343540170010255664477122294337654100248988253382931499012987128846762451966, 57858768221076169216584391996216967103093955613128071276575043158304544810045, 27058917093762271031918103133341366332687428461859220550897670052300464727608, 36755550583161169948257854184101446465891771047865020139766333729008657078218, 88928942332038507254088296908410812426828527812844972746253640989528762579201, 115573930127016901148493071969705988425216539466563747253958278697785443698544, 107508812706812033054766584937741281184031990578357777280842158367014633609592, 27462483486026958665470452754901684100685164632941485686376198763489938491833, 85514602176837943336391994162067135230109188942624342737696338536829574849709, 15098131440208006531005488477636713598152570418223472388318724670418876344975, 50413702885175173737195632363696670948628916642976524103347343170002403502359, 107707136778957342458908216463890691119616102961401069876390566193283706125529, 111316641818600498550899530518097149854985271470815753949528442772833713513885, 88143821820478758660069531545856193848613210327315876770296562555971657219431, 15592918371953497635988734018790121492165703864078391369249135292817186337174, 47238023036913764400676470770371810034105131876532505073668982148320072948717, 32523654200683601720556712606845130918335898171160975369685356826455263833567, 50758406029915138083055213150699053241848009103173704049991288609197132700241, 79002250505316104098147713107769007491674255358228090067178168538618288992415, 1900324290117546936943938577223477466335704879715972791081577067391919574478, 13532110793710034848060480328880647094113598370695361240589216190235751231187, 28954921772830331063859613458718419386722909580192584538964702455199926063964, 113984057196858136179621763809323796858905200124781174873251193635592139044051, 63056214360136647520831185461380481996326038395989405637313281904040674902765, 44391673602842145444933432013340308128869121303391447283633164656196585838427, 27849942751409342429041111414296882653286507354493465077083648905964518350273, 77861098632423612302897736866483600580640298528667508537954098592042275812632, 97762210450855300806161280125338349758040211750433825836925667582317417773098, 69659966771962418692991385300741845938438736660673501005456972066142621692612, 29296342655517980969623996331016277866888708517980499897140344748112163058563, 14450854503650546381871794538425655034449926455205229533910967918602486995977, 80905362381798913761270894386271317286488557909231543987936989556791138119344, 80705090179029141778564425642034954264976377453767193657692117785738553294541, 106840604076656086899543394909991819836934923457248509409735067676821167470465, 8052715842862542247926970670905433097285336998321012624322617999970055441748, 53011318990703619023601747745706306393413598786354895842049411276184514775467, 70845285063302660061700522161736544875842953697201953232270695625957884846832, 102990077013701839611057302787756753768740317898919815588336373737820970190466, 70185204428284161177999750653948132250569541336646217256990224198226883889447, 75321124372609969513833722414657601851627034869091777834932827661465362444497, 63334328751406159669745091183776636294046926051647175997770955704442054917499, 55114255174953429222941325401662294412069053586190781052125796174675853830745, 21125378639737663964603699620340553307850011857322332869500362632078148771545, 18493907652781610859328441741887558619594806315959762424015754346198515432408, 19061889464901971874665056578181281716461011308460112601584929626195094769785, 82817072012095316210111978129250156686552221437453107575090409603643336607169, 112714118025374950949891441128443717744633044551615968165611214488539329522157, 5803093318365698025326331845555746652521508215864844084016502401263309111987, 90619278201718428962794614273138138440162390002489838753836435469727844323408, 85009727499885900611111319977815255429371352456746480732747962947398410031113, 17656744204908378997646482049885146130711132522117423324969316796162129686486, 102172648306452264643127799650210566224709639918740363447301423841631471554781, 27662290231920140074935078986621276142964523589303463692510679483184735607439, 101002306424649205246727408126002328486666438234016389889747591003704953743195, 81167646553526664381573009655131653473301720642708934450651717642304514621192, 102583302921878781381214172494063045829376917064261822413172958198268679746391, 70003989859784240215515790684218304860213450925312685186084364635627478414545, 46712091519792096757702421392074873952953421174039130854829927436354467573968, 73570205187916659489745360780482185964591978934590391896082296397554855894627, 30118837167419630522868332481849766017646951867163626912602018671579215936210, 22132993139621757910495436046287209640936281703041188321411670218979981574476, 19302436408082489765619487740895143402014257774831333660872999982646080170600, 64503239019100960368902992049730136487573304539080653685128090246131139192671, 113465117805286307697563410850323517002470605184134844506274616971402834539510, 27518146590814510677247405620784052159307021627122502814013234079353195700148, 10998836363830]

lemma coprime : support.Coprime (excluded table) := by
  apply ResidualSupport.coprime_of_inverse (u := inverse)
  decide +kernel

lemma coverage : (List.range 2333).all (smallOK table 1155) = true := by decide +kernel

private def validPage (bs : List (ℕ × Row)) := bs.all (fun x => rowOK table known 1155 18000 1072 support x.1)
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

lemma checked_rows : (keys table).all (rowOK table known 1155 18000 1072 support) = true :=
  ResidualBound.all_keys (t := table) checkedPages

lemma budget : ((keys table).map (weight table)).sum = 101888 := by decide +kernel

theorem divisor {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500) : ¬n.Coprime 1155 :=
  certify (by decide : Nat.Coprime 2 1155) coverage checked_rows coprime budget (by decide +kernel) ho hn hs

end Cover1155

namespace Cover1365

private def bucket0 : List (ℕ × Row) := []

private def bucket1 : List (ℕ × Row) := [(193, ⟨8, 18, [(4, ⟨[1394714501], 1, 0⟩), (6, ⟨[1208179545301], 1, 0⟩), (10, ⟨[2662289521], 1, 0⟩), (12, ⟨[], 20496159531710402967268271, 584⟩), (16, ⟨[], 1313213303729485733777638349539, 696⟩)], []⟩),
  (257, ⟨8, 13, [(2, ⟨[1087], 1, 0⟩), (4, ⟨[398137391], 1, 0⟩), (6, ⟨[160174771], 1, 0⟩), (8, ⟨[1087], 1, 0⟩), (10, ⟨[54865148032607481054509], 1, 0⟩), (12, ⟨[62808687065057200355608963], 1, 0⟩)], []⟩),
  (449, ⟨8, 7, [(2, ⟨[2083], 1, 0⟩), (4, ⟨[3703062191], 1, 0⟩)], []⟩),
  (577, ⟨8, 5, [(4, ⟨[77053541], 1, 0⟩)], []⟩),
  (641, ⟨0, 5, [], []⟩),
  (769, ⟨0, 4, [], []⟩),
  (1153, ⟨0, 3, [], []⟩),
  (1217, ⟨0, 3, [(2, ⟨[1482307], 1, 0⟩)], []⟩),
  (1409, ⟨0, 2, [], []⟩),
  (1601, ⟨0, 8, [(2, ⟨[673], 1, 0⟩), (6, ⟨[2843], 1, 0⟩)], [(163, 544)]⟩),
  (2113, ⟨0, 2, [], []⟩),
  (6529, ⟨0, 4, [], [(491, 280)]⟩),
  (13441, ⟨0, 3, [], [(26881, 208)]⟩),
  (26881, ⟨0, 13, [(1, ⟨[13441], 1, 0⟩), (10, ⟨[], 2940326529998008443733812021851055130676633, 984⟩), (12, ⟨[], 33998381749080903053820358863163617092574940526519, 1144⟩)], [(67, 1456)]⟩),
  (40897, ⟨0, 1, [], [(881, 80)]⟩),
  (62081, ⟨0, 2, [], [(757, 248)]⟩),
  (147073, ⟨0, 3, [], [(383, 408)]⟩),
  (9170881, ⟨0, 7, [(6, ⟨[], 489297707644466946169672351971881801, 824⟩)], [(139, 1272)]⟩),
  (262209281, ⟨0, 5, [], [(127, 1032)]⟩),
  (16912503169, ⟨0, 3, [], [(89, 600)]⟩),
  (52753304641, ⟨0, 1, [], [(479, 152)]⟩),
  (24674378796673, ⟨0, 2, [], [(197, 624)]⟩),
  (1651113709150307137, ⟨0, 1, [], [(1087, 392)]⟩),
  (381890583129299203178561, ⟨0, 1, [], [(1087, 64)]⟩),
  (751670559138758105956097, ⟨0, 2, [], [(31, 792)]⟩)]

private def bucket2 : List (ℕ × Row) := []

private def bucket3 : List (ℕ × Row) := [(67, ⟨1480, 34, [(4, ⟨[26881], 1, 0⟩), (6, ⟨[522061, 175897], 1, 0⟩), (10, ⟨[1890149702927663], 1, 0⟩), (12, ⟨[126867415853933, 5279], 1, 0⟩), (16, ⟨[443], 2443553221327662287419, 496⟩), (18, ⟨[751410597400064602523400427092397], 1, 0⟩), (22, ⟨[], 15141765868890987213265947337790570432357, 928⟩), (24, ⟨[26881], 1, 0⟩), (28, ⟨[], 163044360967198550222223840302868050243276539, 1024⟩), (30, ⟨[], 9002315813304505767134633721874848374856778467448319, 1208⟩)], []⟩),
  (131, ⟨232, 25, [(2, ⟨[17293], 1, 0⟩), (6, ⟨[189967, 211093], 1, 0⟩), (8, ⟨[17293], 1, 0⟩), (10, ⟨[15401, 1453], 1, 0⟩), (16, ⟨[], 7579990718342723909594243943849697, 784⟩), (18, ⟨[], 227811244689105928218120525955174519, 816⟩), (20, ⟨[17293], 1, 0⟩), (22, ⟨[], 21169179259842295601898786882680246643293, 936⟩)], []⟩),
  (643, ⟨8, 5, [(4, ⟨[4216801], 1, 0⟩)], []⟩),
  (1091, ⟨0, 3, [(2, ⟨[1191373], 1, 0⟩)], []⟩),
  (1283, ⟨0, 2, [], []⟩),
  (1667, ⟨0, 2, [], []⟩),
  (1987, ⟨8, 7, [(4, ⟨[15595887414521], 1, 0⟩), (6, ⟨[11467], 1, 0⟩)], [(647, 496)]⟩),
  (2179, ⟨0, 2, [], []⟩),
  (2243, ⟨0, 2, [], []⟩),
  (10243, ⟨0, 3, [], [(563, 224)]⟩),
  (10627, ⟨0, 4, [], [(191, 408)]⟩),
  (29251, ⟨0, 3, [], [(19, 312)]⟩),
  (78787, ⟨0, 1, [], [(1223, 8)]⟩),
  (104707, ⟨0, 1, [], [(467, 16)]⟩),
  (1482307, ⟨0, 1, [], [(1217, 8)]⟩),
  (3044803, ⟨0, 4, [], [(19, 608)]⟩),
  (3482179, ⟨0, 4, [], [(2053, 688)]⟩),
  (21472771, ⟨0, 1, [], [(523, 112)]⟩),
  (45869891, ⟨0, 2, [], [(379, 272)]⟩),
  (58735811, ⟨0, 1, [], [(1301, 160)]⟩),
  (745603139, ⟨8, 4, [(2, ⟨[17933033601040531], 1, 0⟩)], [(137, 752)]⟩),
  (17615988547, ⟨0, 2, [], [(41, 304)]⟩),
  (802198966531, ⟨0, 1, [], [(113, 256)]⟩),
  (1812169199976451, ⟨0, 1, [], [(349, 192)]⟩),
  (1132476710598889987, ⟨0, 1, [], [(269, 56)]⟩),
  (13627953404099290499, ⟨0, 2, [], [(139, 928)]⟩),
  (2346320474383711003267, ⟨0, 2, [], [(137, 712)]⟩),
  (62808687065057200355608963, ⟨0, 1, [], [(257, 40)]⟩)]

private def bucket4 : List (ℕ × Row) := []

private def bucket5 : List (ℕ × Row) := [(197, ⟨0, 21, [(2, ⟨[2053], 1, 0⟩), (4, ⟨[2311, 661, 991], 1, 0⟩), (8, ⟨[2053], 1, 0⟩), (10, ⟨[24674378796673], 1, 0⟩), (12, ⟨[], 3434036198152417405310170981, 640⟩), (14, ⟨[2053], 1, 0⟩), (16, ⟨[9685006281551157807362016979], 1, 0⟩), (18, ⟨[], 1050918067319996757153479109431053593137, 904⟩)], [(262321, 176)]⟩),
  (389, ⟨8, 8, [(4, ⟨[126631], 1, 0⟩), (6, ⟨[148933], 1, 0⟩)], []⟩),
  (709, ⟨0, 15, [(4, ⟨[222841], 1, 0⟩), (6, ⟨[8407757, 351837221], 1, 0⟩), (10, ⟨[32142180034067960734115528951], 1, 0⟩), (12, ⟨[], 16157263201705316569785928208618341, 792⟩)], [(227, 792)]⟩),
  (773, ⟨8, 4, [(2, ⟨[598303], 1, 0⟩)], []⟩),
  (1093, ⟨0, 4, [], [(941, 64)]⟩),
  (1669, ⟨0, 2, [], []⟩),
  (1733, ⟨0, 2, [], []⟩),
  (1861, ⟨0, 2, [], []⟩),
  (2053, ⟨0, 14, [(4, ⟨[2398471], 1, 0⟩), (6, ⟨[3482179], 1, 0⟩), (10, ⟨[], 18508517525380638151201411, 584⟩), (12, ⟨[], 5608916637762804392160121986403692383461, 920⟩)], [(197, 1112)]⟩),
  (2309, ⟨0, 2, [], []⟩),
  (3461, ⟨0, 2, [], [(3019, 88)]⟩),
  (148933, ⟨0, 1, [], [(389, 120)]⟩),
  (1353733, ⟨0, 1, [], [(1163, 16)]⟩),
  (43435141, ⟨0, 3, [], [(269, 512)]⟩),
  (1394714501, ⟨8, 4, [(2, ⟨[421], 1, 0⟩)], [(193, 840)]⟩),
  (120547934639675608922684101, ⟨0, 2, [], [(149, 704)]⟩)]

private def bucket6 : List (ℕ × Row) := []

private def bucket7 : List (ℕ × Row) := [(71, ⟨1848, 23, [(2, ⟨[5113], 1, 0⟩), (8, ⟨[5113], 1, 0⟩), (10, ⟨[143554218709131407], 1, 0⟩), (12, ⟨[], 16644106779792822721873, 512⟩), (16, ⟨[], 1769685071205156724258530383, 632⟩), (18, ⟨[], 2132114804102901616229953146908089, 768⟩), (22, ⟨[], 24527216503956734742426433686815072137, 864⟩)], []⟩),
  (199, ⟨16, 19, [(4, ⟨[22199431], 1, 0⟩), (6, ⟨[11552213, 883], 1, 0⟩), (10, ⟨[], 8898687692644312818091, 504⟩), (12, ⟨[], 3876366244480481751001438801, 640⟩), (16, ⟨[], 6079069502027441361285577335138558401, 848⟩), (18, ⟨[], 574551864796631755007804649281198212979, 896⟩)], [(313, 16), (4271, 64)]⟩),
  (263, ⟨0, 13, [(4, ⟨[4802611441], 1, 0⟩), (6, ⟨[192750517], 1, 0⟩), (10, ⟨[3124914562747294549], 1, 0⟩), (12, ⟨[], 162380835016318135643005373, 608⟩)], []⟩),
  (647, ⟨8, 9, [(2, ⟨[1987], 1, 0⟩), (4, ⟨[15954977651], 1, 0⟩), (6, ⟨[73467869634582697], 1, 0⟩), (8, ⟨[1987], 1, 0⟩)], [(43, 328)]⟩),
  (839, ⟨0, 4, [(2, ⟨[704761], 1, 0⟩)], []⟩),
  (967, ⟨8, 4, [], [(97, 32), (431, 48), (1109, 24)]⟩),
  (1031, ⟨0, 3, [], []⟩),
  (1223, ⟨0, 3, [(2, ⟨[78787], 1, 0⟩)], []⟩),
  (1543, ⟨0, 2, [], []⟩),
  (1607, ⟨0, 2, [], []⟩),
  (2311, ⟨8, 10, [], [(197, 808)]⟩),
  (3911, ⟨0, 2, [], [(29, 136)]⟩),
  (4231, ⟨0, 3, [], [(262321, 192)]⟩),
  (4999, ⟨8, 4, [], [(227, 352)]⟩),
  (8647, ⟨0, 1, [], [(17293, 16)]⟩),
  (20359, ⟨8, 4, [], [(97, 448)]⟩),
  (45319, ⟨8, 7, [(4, ⟨[27935336611728311], 1, 0⟩)], [(11, 832)]⟩),
  (67271, ⟨0, 6, [], [(1783, 664)]⟩),
  (75527, ⟨0, 4, [], [(83, 512)]⟩),
  (257351, ⟨0, 2, [], [(383, 272)]⟩),
  (263047, ⟨0, 1, [], [(401, 104)]⟩),
  (492103, ⟨0, 5, [(4, ⟨[], 58644182018092057118321, 528⟩)], [(701, 608)]⟩),
  (2398471, ⟨0, 6, [], [(2053, 864)]⟩),
  (22199431, ⟨0, 5, [], [(199, 880)]⟩),
  (251101831, ⟨0, 4, [], [(229, 728)]⟩),
  (713406215047, ⟨0, 1, [], [(419, 80)]⟩),
  (10768274427527, ⟨0, 2, [], [(5113, 456)]⟩),
  (178250690949465223, ⟨0, 3, [], [(53, 1096)]⟩),
  (228025037356421836807, ⟨0, 1, [], [(15100497917, 376)]⟩)]

private def bucket8 : List (ℕ × Row) := []

private def bucket9 : List (ℕ × Row) := [(73, ⟨1760, 23, [(4, ⟨[28792661], 1, 0⟩), (6, ⟨[153436090543], 1, 0⟩), (10, ⟨[461561], 1, 0⟩), (12, ⟨[], 23220132047135956749181, 520⟩), (16, ⟨[], 4813218291433505544005977993, 640⟩), (18, ⟨[], 3514000717681733693029076371283563, 776⟩), (22, ⟨[], 99791439254898834712459730799116101807103, 952⟩)], []⟩),
  (137, ⟨256, 23, [(4, ⟨[319411], 1, 0⟩), (6, ⟨[745603139, 8933], 1, 0⟩), (10, ⟨[2346320474383711003267], 1, 0⟩), (12, ⟨[], 44038088983707871820318461, 592⟩), (16, ⟨[8859813646194068340402291825431], 1, 0⟩), (18, ⟨[], 291173513911804236660449587340421782827, 888⟩), (22, ⟨[], 74274623263518725293909712384249177000468947, 1016⟩)], []⟩),
  (457, ⟨0, 7, [(4, ⟨[43713558101], 1, 0⟩), (6, ⟨[1590233913227], 1, 0⟩)], []⟩),
  (521, ⟨0, 6, [(2, ⟨[283], 1, 0⟩)], []⟩),
  (1033, ⟨0, 3, [], []⟩),
  (1097, ⟨8, 3, [(2, ⟨[1204507], 1, 0⟩)], []⟩),
  (1289, ⟨8, 2, [], [(79, 8)]⟩),
  (1481, ⟨0, 2, [], []⟩),
  (1609, ⟨0, 2, [], []⟩),
  (1801, ⟨0, 2, [], []⟩),
  (1993, ⟨0, 2, [], []⟩),
  (5897, ⟨8, 2, [], [(227, 168)]⟩),
  (14281, ⟨0, 3, [], [(727, 208)]⟩),
  (35401, ⟨0, 1, [], [(587, 56)]⟩),
  (44041, ⟨0, 2, [], [(409, 232)]⟩),
  (379721, ⟨0, 2, [], [(223, 296)]⟩),
  (1793161, ⟨0, 5, [], [(157, 760)]⟩),
  (19587401, ⟨0, 2, [], [(727, 384)]⟩),
  (606819449156338057, ⟨0, 2, [], [(778986167, 808)]⟩),
  (1050148826719336195721, ⟨0, 2, [], [(173, 576)]⟩)]

private def bucket10 : List (ℕ × Row) := []

private def bucket11 : List (ℕ × Row) := [(11, ⟨18808, 36, [(6, ⟨[45319], 1, 0⟩), (10, ⟨[1806113, 15797], 1, 0⟩), (12, ⟨[3158528101], 1, 0⟩), (16, ⟨[50544702849929377], 1, 0⟩), (18, ⟨[6115909044841454629], 1, 0⟩), (22, ⟨[3740221981231], 1, 0⟩), (28, ⟨[303309617049998388989376043], 1, 0⟩), (30, ⟨[], 19194342495775048050414684129181, 720⟩)], []⟩),
  (139, ⟨16, 27, [(4, ⟨[9170881], 1, 0⟩), (6, ⟨[87683177, 2857], 1, 0⟩), (10, ⟨[13627953404099290499], 1, 0⟩), (12, ⟨[6449], 8124954544332435409289, 504⟩), (16, ⟨[], 19560165178137036206087495923461281, 792⟩), (18, ⟨[], 901961697868223571689299543525526039, 832⟩), (22, ⟨[], 6133854690300195978932877329503506178292181307, 1064⟩), (24, ⟨[9170881], 1, 0⟩)], []⟩),
  (331, ⟨8, 21, [(6, ⟨[2180921, 604842197], 1, 0⟩), (10, ⟨[703207451121161180833], 1, 0⟩), (12, ⟨[], 32732118109864405795854003701, 656⟩), (16, ⟨[], 67830275161005444367425472761751089371, 872⟩), (18, ⟨[], 2281486702512879669534227181923814808490872549, 1048⟩)], [(4271, 728)]⟩),
  (523, ⟨0, 6, [(4, ⟨[21472771], 1, 0⟩)], []⟩),
  (587, ⟨8, 5, [(2, ⟨[631], 1, 0⟩), (4, ⟨[35401], 1, 0⟩)], []⟩),
  (907, ⟨0, 3, [], []⟩),
  (971, ⟨0, 3, [], []⟩),
  (1163, ⟨0, 3, [(2, ⟨[1353733], 1, 0⟩)], []⟩),
  (1291, ⟨0, 3, [], [(1063, 8)]⟩),
  (1483, ⟨0, 2, [], []⟩),
  (1867, ⟨0, 2, [], []⟩),
  (1931, ⟨0, 2, [], []⟩),
  (2251, ⟨0, 2, [], []⟩),
  (2699, ⟨8, 4, [], [(43, 288)]⟩),
  (3019, ⟨8, 10, [(4, ⟨[2551, 3461], 1, 0⟩), (6, ⟨[11257], 1, 0⟩)], [(239, 856)]⟩),
  (7883, ⟨0, 1, [], [(439, 56)]⟩),
  (8011, ⟨8, 10, [(6, ⟨[], 709205509254418541, 408⟩)], [(89, 1008)]⟩),
  (11467, ⟨0, 1, [], [(1987, 72)]⟩),
  (13003, ⟨8, 4, [], [(83, 424)]⟩),
  (88523, ⟨8, 2, [], [(691, 264)]⟩),
  (735307, ⟨0, 1, [], [(857, 88)]⟩),
  (7908811, ⟨0, 4, [], [(31, 608)]⟩),
  (95483851, ⟨0, 4, [], [(233, 640)]⟩),
  (215227848907, ⟨0, 2, [], [(229, 600)]⟩),
  (1590233913227, ⟨0, 1, [], [(457, 32)]⟩)]

private def bucket12 : List (ℕ × Row) := []

private def bucket13 : List (ℕ × Row) := [(269, ⟨8, 12, [(4, ⟨[43435141], 1, 0⟩), (6, ⟨[25229], 1, 0⟩), (10, ⟨[859, 1132476710598889987], 1, 0⟩)], []⟩),
  (397, ⟨0, 8, [(4, ⟨[24903325661], 1, 0⟩), (6, ⟨[1149457], 1, 0⟩)], []⟩),
  (461, ⟨8, 7, [(2, ⟨[571], 1, 0⟩), (6, ⟨[9619414659135667], 1, 0⟩)], []⟩),
  (653, ⟨8, 5, [(4, ⟨[534027881], 1, 0⟩)], []⟩),
  (1229, ⟨0, 3, [], []⟩),
  (1549, ⟨0, 2, [], []⟩),
  (1613, ⟨0, 2, [], []⟩),
  (1741, ⟨0, 2, [], []⟩),
  (1933, ⟨0, 2, [], []⟩),
  (1997, ⟨0, 2, [], []⟩),
  (5581, ⟨0, 15, [(1, ⟨[2791], 1, 0⟩), (6, ⟨[30223862073379814571187], 1, 0⟩), (10, ⟨[], 29322301079715516700458494403797892911, 864⟩), (12, ⟨[], 6023215009534896223606007151546520223941, 920⟩)], [(53, 1376)]⟩),
  (17293, ⟨16, 12, [(4, ⟨[232611722621, 384481], 1, 0⟩), (6, ⟨[], 26745280894946221262915443, 584⟩), (10, ⟨[], 217438200001868983714525970991485987709613, 960⟩)], [(131, 1256)]⟩),
  (25229, ⟨0, 4, [], [(269, 384)]⟩),
  (27277, ⟨0, 4, [], [(1214826131, 360)]⟩),
  (522061, ⟨0, 6, [], [(67, 800)]⟩),
  (1191373, ⟨0, 1, [], [(1091, 32)]⟩),
  (5336717, ⟨8, 6, [(4, ⟨[811141785630879065603160541], 1, 0⟩)], [(23, 1016)]⟩),
  (8407757, ⟨0, 2, [], [(709, 368)]⟩),
  (48063373, ⟨0, 1, [], [(409, 96)]⟩),
  (81042426245204504653, ⟨0, 2, [], [(149, 824)]⟩),
  (4532707776990342372167053, ⟨0, 1, [], [(1471, 96)]⟩)]

private def bucket14 : List (ℕ × Row) := []

private def bucket15 : List (ℕ × Row) := [(79, ⟨1184, 30, [(4, ⟨[39449441], 1, 0⟩), (6, ⟨[2017, 337], 1, 0⟩), (10, ⟨[1750258119644519], 1, 0⟩), (16, ⟨[], 22632301735946234172923888087, 656⟩), (18, ⟨[], 14548564098806166089741452511749681, 792⟩), (22, ⟨[], 86739285180191668834361372170565364637, 880⟩), (24, ⟨[39449441], 1, 0⟩), (28, ⟨[], 2334742737174407352974986322641252085177672950050259, 1192⟩)], []⟩),
  (271, ⟨0, 12, [(6, ⟨[9170197], 1, 0⟩), (10, ⟨[], 1047564066355114845263, 488⟩)], []⟩),
  (463, ⟨0, 7, [(4, ⟨[52274161], 1, 0⟩)], []⟩),
  (719, ⟨8, 4, [(2, ⟨[1063], 1, 0⟩)], []⟩),
  (911, ⟨0, 16, [(2, ⟨[830833], 1, 0⟩), (8, ⟨[830833], 1, 0⟩), (10, ⟨[], 5882825302415039208094793083, 640⟩)], [(19, 1016)]⟩),
  (1039, ⟨0, 3, [], []⟩),
  (1103, ⟨0, 3, [], []⟩),
  (1231, ⟨0, 3, [], []⟩),
  (1423, ⟨0, 2, [], []⟩),
  (1487, ⟨0, 2, [], []⟩),
  (1871, ⟨0, 2, [], []⟩),
  (1999, ⟨0, 2, [], []⟩),
  (2063, ⟨0, 2, [], []⟩),
  (189967, ⟨0, 4, [], [(131, 560)]⟩),
  (510031, ⟨0, 3, [], [(349, 328)]⟩),
  (3144079, ⟨0, 4, [], [(173, 688)]⟩),
  (55918991, ⟨0, 1, [], [(499, 128)]⟩),
  (947963087, ⟨0, 1, [], [(227, 192)]⟩),
  (4338835663, ⟨0, 4, [], [(181, 992)]⟩),
  (143554218709131407, ⟨0, 2, [], [(71, 616)]⟩)]

private def bucket16 : List (ℕ × Row) := []

private def bucket17 : List (ℕ × Row) := [(17, ⟨12112, 15, [(2, ⟨[307], 1, 0⟩), (4, ⟨[88741], 1, 0⟩), (6, ⟨[25646167], 1, 0⟩), (8, ⟨[307], 1, 0⟩), (10, ⟨[2141993519227], 1, 0⟩), (12, ⟨[2919196853], 1, 0⟩), (14, ⟨[307], 1, 0⟩)], []⟩),
  (337, ⟨8, 10, [(4, ⟨[12936304421], 1, 0⟩)], [(79, 40)]⟩),
  (401, ⟨0, 8, [(6, ⟨[263047], 1, 0⟩)], []⟩),
  (593, ⟨8, 5, [(2, ⟨[2161], 1, 0⟩), (4, ⟨[56277101], 1, 0⟩)], []⟩),
  (977, ⟨0, 3, [], []⟩),
  (1297, ⟨0, 2, [], []⟩),
  (1361, ⟨0, 2, [], []⟩),
  (1489, ⟨0, 2, [], []⟩),
  (1553, ⟨0, 2, [], []⟩),
  (1873, ⟨0, 2, [], []⟩),
  (2129, ⟨8, 3, [(2, ⟨[4534771], 1, 0⟩)], [(23, 88)]⟩),
  (4177, ⟨0, 3, [], [(5279, 160)]⟩),
  (183569, ⟨0, 3, [], [(191, 320)]⟩),
  (212561, ⟨0, 1, [], [(619, 40)]⟩),
  (292561, ⟨0, 8, [(6, ⟨[], 688306226466406670842286517497, 688⟩)], [(23, 1088)]⟩),
  (628561, ⟨0, 3, [], [(93853931, 424)]⟩),
  (1149457, ⟨0, 1, [], [(397, 112)]⟩),
  (13080080081, ⟨0, 3, [], [(5113, 656)]⟩),
  (37226181521, ⟨0, 1, [], [(439, 192)]⟩),
  (64141071121, ⟨0, 1, [], [(503, 128)]⟩),
  (219857721169, ⟨0, 2, [], [(11552213, 304)]⟩),
  (1855860368209, ⟨0, 3, [], [(37, 760)]⟩),
  (8224356155341457, ⟨0, 2, [], [(97, 600)]⟩),
  (52198426022458982993, ⟨0, 2, [], [(181, 752)]⟩),
  (62065212901958868055012327674641, ⟨0, 1, [], [(97, 840)]⟩)]

private def bucket18 : List (ℕ × Row) := []

private def bucket19 : List (ℕ × Row) := [(19, ⟨10088, 34, [(4, ⟨[911], 1, 0⟩), (6, ⟨[70841], 1, 0⟩), (10, ⟨[104281, 62060021], 1, 0⟩), (12, ⟨[133338869, 29251], 1, 0⟩), (16, ⟨[3044803], 1, 0⟩), (18, ⟨[109912203092239643840221], 1, 0⟩), (22, ⟨[], 22032686660724825185699, 512⟩), (24, ⟨[911], 1, 0⟩), (28, ⟨[], 49020077085866095408697255245043, 736⟩), (30, ⟨[], 243270318891483838103593381595151809701, 888⟩)], []⟩),
  (83, ⟨896, 32, [(2, ⟨[367], 1, 0⟩), (4, ⟨[48037081], 1, 0⟩), (6, ⟨[11411291417], 1, 0⟩), (8, ⟨[367], 1, 0⟩), (10, ⟨[75527, 13003, 15991874273], 1, 0⟩), (12, ⟨[1423319, 43580447], 1, 0⟩), (14, ⟨[367], 1, 0⟩), (16, ⟨[8161], 1221859590609954454331, 488⟩), (18, ⟨[6689], 443158482123528695131558369, 616⟩), (20, ⟨[367], 1, 0⟩), (22, ⟨[], 35717776412461579780294661897628959210459, 936⟩), (24, ⟨[48037081], 1, 0⟩), (26, ⟨[367], 1, 0⟩), (28, ⟨[], 548846408341430561173644534233476209064433838750797161, 1248⟩), (30, ⟨[], 12157565617569502044775682303326101621366188794708172483, 1280⟩)], []⟩),
  (211, ⟨0, 16, [(10, ⟨[2069, 3693170746409441903], 1, 0⟩), (12, ⟨[], 59728461534428847978185603, 592⟩)], []⟩),
  (467, ⟨8, 7, [(2, ⟨[11503], 1, 0⟩), (4, ⟨[3409261], 1, 0⟩), (6, ⟨[104707], 1, 0⟩)], []⟩),
  (659, ⟨0, 5, [(4, ⟨[993821], 1, 0⟩)], []⟩),
  (787, ⟨0, 4, [], []⟩),
  (1171, ⟨0, 3, [], []⟩),
  (1427, ⟨0, 2, [], []⟩),
  (1619, ⟨0, 2, [], []⟩),
  (1747, ⟨0, 2, [], []⟩),
  (1811, ⟨0, 2, [], []⟩),
  (2003, ⟨0, 2, [], []⟩),
  (2131, ⟨0, 2, [], []⟩),
  (4051, ⟨0, 2, [], [(797, 104)]⟩),
  (4691, ⟨0, 3, [(2, ⟨[2203], 1, 0⟩)], [(59, 176)]⟩),
  (6163, ⟨0, 1, [], [(39449441, 40)]⟩),
  (193811, ⟨0, 1, [], [(677, 8)]⟩),
  (627091, ⟨8, 7, [(6, ⟨[2096940470909067558575566985954393], 1, 0⟩)], [(107, 952)]⟩),
  (6038099, ⟨0, 7, [(4, ⟨[], 40097912790644244031, 448⟩), (6, ⟨[], 229677785935338392195790262700798641591, 888⟩)], [(43, 1128)]⟩),
  (130298323, ⟨0, 1, [], [(277, 168)]⟩),
  (1214826131, ⟨0, 4, [(2, ⟨[27277], 1, 0⟩)], [(107, 840)]⟩),
  (2157039208787, ⟨0, 2, [], [(283, 600)]⟩),
  (17933033601040531, ⟨0, 1, [], [(745603139, 280)]⟩),
  (548604002128702866067, ⟨0, 1, [], [(2861, 24)]⟩),
  (9685006281551157807362016979, ⟨0, 1, [], [(197, 264)]⟩)]

private def bucket20 : List (ℕ × Row) := []

private def bucket21 : List (ℕ × Row) := [(149, ⟨8, 25, [(4, ⟨[691, 2861], 1, 0⟩), (6, ⟨[11016462577051], 1, 0⟩), (10, ⟨[81042426245204504653], 1, 0⟩), (12, ⟨[120547934639675608922684101], 1, 0⟩), (16, ⟨[59416196556663663338167408436938801], 1, 0⟩), (18, ⟨[], 642522639919381388100659831811241267, 832⟩), (22, ⟨[], 13833261925446870758906494404386428658340416933, 1072⟩), (24, ⟨[691], 1, 0⟩)], []⟩),
  (277, ⟨0, 13, [(4, ⟨[5908670381], 1, 0⟩), (6, ⟨[119981, 130298323], 1, 0⟩), (10, ⟨[], 39837637452925553691341, 520⟩), (12, ⟨[654310030787252914425733357], 1, 0⟩)], [(4271, 72)]⟩),
  (661, ⟨8, 6, [], [(197, 136)]⟩),
  (853, ⟨0, 4, [], []⟩),
  (1109, ⟨8, 3, [(2, ⟨[967], 1, 0⟩)], []⟩),
  (1237, ⟨0, 3, [], []⟩),
  (1301, ⟨0, 8, [(2, ⟨[997, 1699], 1, 0⟩), (6, ⟨[58735811], 1, 0⟩)], [(163, 496)]⟩),
  (1429, ⟨0, 2, [], []⟩),
  (1493, ⟨0, 2, [], []⟩),
  (1621, ⟨8, 6, [], [(307, 384)]⟩),
  (1877, ⟨0, 2, [], []⟩),
  (2069, ⟨8, 4, [], [(211, 256)]⟩),
  (3541, ⟨0, 8, [(6, ⟨[], 1971869752912886480347, 488⟩)], [(59, 648)]⟩),
  (6037, ⟨0, 3, [], [(509, 264)]⟩),
  (6101, ⟨0, 6, [], [(1723, 568)]⟩),
  (14869, ⟨0, 1, [], [(479, 8)]⟩),
  (128341, ⟨0, 2, [], [(70841, 216)]⟩),
  (211093, ⟨0, 4, [], [(131, 472)]⟩),
  (684757, ⟨0, 1, [], [(827, 96)]⟩),
  (1768661, ⟨0, 2, [], [(433, 200)]⟩),
  (9170197, ⟨0, 3, [], [(271, 384)]⟩),
  (11552213, ⟨8, 4, [(2, ⟨[219857721169], 1, 0⟩)], [(199, 680)]⟩),
  (28792661, ⟨0, 5, [], [(73, 920)]⟩),
  (604842197, ⟨0, 2, [], [(331, 464)]⟩),
  (2229158741, ⟨0, 1, [], [(607, 48)]⟩),
  (43713558101, ⟨0, 1, [], [(457, 176)]⟩),
  (145159381141, ⟨0, 1, [], [(617, 40)]⟩),
  (1208179545301, ⟨0, 3, [], [(193, 712)]⟩),
  (3124914562747294549, ⟨0, 1, [], [(263, 152)]⟩),
  (63371133947133537493, ⟨0, 2, [], [(7960598843, 832)]⟩)]

private def bucket22 : List (ℕ × Row) := []

private def bucket23 : List (ℕ × Row) := [(23, ⟨8008, 34, [(4, ⟨[292561], 1, 0⟩), (6, ⟨[5336717], 1, 0⟩), (10, ⟨[3937230404603], 1, 0⟩), (12, ⟨[480393499], 1, 0⟩), (16, ⟨[62246266355102810647], 1, 0⟩), (18, ⟨[2129], 1593054163875287385497, 488⟩), (22, ⟨[], 1597216194112486480522357, 560⟩), (24, ⟨[292561], 1, 0⟩), (28, ⟨[], 346361707161442899450733625059757, 752⟩), (30, ⟨[], 74325910099840061343679988572167405743833, 944⟩)], []⟩),
  (151, ⟨8, 30, [(6, ⟨[7960598843, 1499], 1, 0⟩), (10, ⟨[18145704541823], 1, 0⟩), (12, ⟨[141451988078598368963321713], 1, 0⟩), (16, ⟨[], 73538851834886948286116255722820417, 808⟩), (18, ⟨[], 551384202790942883219906855223948809, 824⟩), (22, ⟨[], 159764764739136995908858213297392839887603, 952⟩), (28, ⟨[], 10333327940128053377465393536117755205850522803739374960650929, 1416⟩)], [(59, 360)]⟩),
  (599, ⟨8, 5, [(4, ⟨[2221], 1, 0⟩)], []⟩),
  (727, ⟨0, 12, [(4, ⟨[19587401, 14281], 1, 0⟩), (6, ⟨[19481464031], 1, 0⟩), (10, ⟨[], 3754474972017656226859415227, 640⟩)], [(281, 608)]⟩),
  (919, ⟨0, 3, [], []⟩),
  (983, ⟨0, 3, [(2, ⟨[9391], 1, 0⟩)], []⟩),
  (1303, ⟨0, 4, [], [(359, 168)]⟩),
  (1367, ⟨0, 2, [], []⟩),
  (1559, ⟨0, 2, [], []⟩),
  (1879, ⟨0, 2, [], []⟩),
  (12503, ⟨0, 2, [], [(157, 200)]⟩),
  (30103, ⟨8, 9, [(4, ⟨[4651], 1, 0⟩), (6, ⟨[], 242624280173460781009, 472⟩)], [(173, 1056)]⟩),
  (1423319, ⟨8, 4, [], [(83, 656)]⟩),
  (2922391, ⟨0, 1, [], [(1709, 152)]⟩),
  (25646167, ⟨0, 2, [], [(17, 296)]⟩),
  (208097431, ⟨0, 1, [], [(547, 88)]⟩),
  (6114099671, ⟨0, 1, [], [(509, 120)]⟩),
  (1274564409623, ⟨8, 3, [(2, ⟨[332144352187], 1, 0⟩)], [(307, 712)]⟩),
  (62246266355102810647, ⟨0, 2, [], [(23, 648)]⟩),
  (26550464126812634441687, ⟨0, 1, [], [(239, 344)]⟩),
  (398341412240537151131351, ⟨0, 1, [], [(229, 352)]⟩),
  (8859813646194068340402291825431, ⟨0, 1, [], [(137, 368)]⟩)]

private def bucket24 : List (ℕ × Row) := []

private def bucket25 : List (ℕ × Row) := [(89, ⟨1240, 22, [(2, ⟨[8011], 1, 0⟩), (4, ⟨[701, 691], 1, 0⟩), (6, ⟨[502628805631], 1, 0⟩), (8, ⟨[8011], 1, 0⟩), (10, ⟨[16912503169], 1, 0⟩), (12, ⟨[29785404613009501], 1, 0⟩), (14, ⟨[8011], 1, 0⟩), (16, ⟨[], 38319879329876787695150038009, 664⟩), (18, ⟨[], 124144491546329200451312931487339291, 816⟩), (20, ⟨[8011], 1, 0⟩)], []⟩),
  (281, ⟨8, 12, [(2, ⟨[727], 1, 0⟩), (8, ⟨[727], 1, 0⟩), (10, ⟨[], 3080431016586387089431411, 568⟩)], []⟩),
  (409, ⟨0, 8, [(4, ⟨[44041], 1, 0⟩), (6, ⟨[48063373], 1, 0⟩)], []⟩),
  (601, ⟨0, 5, [], []⟩),
  (857, ⟨0, 4, [(2, ⟨[735307], 1, 0⟩)], []⟩),
  (1049, ⟨0, 3, [], []⟩),
  (1433, ⟨0, 2, [], []⟩),
  (1753, ⟨0, 2, [], []⟩),
  (2137, ⟨0, 2, [], []⟩),
  (3673, ⟨0, 1, [], [(1151, 16)]⟩),
  (28057, ⟨0, 10, [(4, ⟨[26383494491], 1, 0⟩)], [(167, 1128)]⟩),
  (104281, ⟨8, 6, [], [(19, 800)]⟩),
  (175897, ⟨8, 4, [], [(67, 560)]⟩),
  (552793, ⟨0, 1, [], [(743, 128)]⟩),
  (6718489, ⟨0, 2, [], [(293, 320)]⟩),
  (48037081, ⟨0, 8, [(1, ⟨[10037], 1, 0⟩)], [(83, 1432)]⟩),
  (232096537, ⟨0, 2, [], [(311, 272)]⟩),
  (1706822489, ⟨0, 1, [], [(433, 56)]⟩),
  (11411291417, ⟨8, 5, [(2, ⟨[156841], 1, 0⟩), (4, ⟨[], 37597818199417207659191916514063308391, 872⟩)], [(83, 1328)]⟩),
  (100648118041, ⟨0, 1, [], [(563, 80)]⟩),
  (32147832919817717593, ⟨0, 1, [], [(1783, 496)]⟩),
  (1809873235795386729241, ⟨0, 1, [], [(59, 176)]⟩),
  (62779574892815645663533519513, ⟨0, 1, [], [(251, 424)]⟩),
  (2096940470909067558575566985954393, ⟨0, 1, [], [(627091, 24)]⟩)]

private def bucket26 : List (ℕ × Row) := []

private def bucket27 : List (ℕ × Row) := [(283, ⟨8, 16, [(4, ⟨[5064511], 1, 0⟩), (6, ⟨[2157039208787], 1, 0⟩), (10, ⟨[188686763], 1, 0⟩), (12, ⟨[], 128034808568577646348913, 536⟩)], [(521, 256)]⟩),
  (347, ⟨8, 9, [(4, ⟨[46753151], 1, 0⟩), (6, ⟨[44236319], 1, 0⟩)], []⟩),
  (859, ⟨8, 4, [], [(269, 72)]⟩),
  (1051, ⟨0, 9, [], [(307, 456)]⟩),
  (1307, ⟨0, 2, [], []⟩),
  (1499, ⟨8, 2, [], [(151, 32)]⟩),
  (1627, ⟨0, 2, [], []⟩),
  (2011, ⟨0, 2, [], []⟩),
  (2203, ⟨0, 2, [], [(4691, 32)]⟩),
  (2267, ⟨0, 2, [], []⟩),
  (2843, ⟨0, 3, [], [(1601, 168)]⟩),
  (2971, ⟨0, 6, [], [(87683177, 424)]⟩),
  (3931, ⟨0, 3, [], [(617, 192)]⟩),
  (148123, ⟨8, 4, [], [(29, 552)]⟩),
  (412891, ⟨0, 4, [], [(293, 448)]⟩),
  (1204507, ⟨0, 1, [], [(1097, 24)]⟩),
  (5076443, ⟨8, 2, [], [(223, 360)]⟩),
  (480393499, ⟨0, 4, [], [(23, 800)]⟩),
  (26383494491, ⟨0, 3, [], [(28057, 664)]⟩),
  (11016462577051, ⟨0, 4, [], [(149, 1056)]⟩),
  (576601210794774030777521445754267, ⟨0, 1, [], [(173, 224)]⟩)]

private def bucket28 : List (ℕ × Row) := []

private def bucket29 : List (ℕ × Row) := [(29, ⟨5984, 34, [(4, ⟨[732541], 1, 0⟩), (10, ⟨[18944890940537], 1, 0⟩), (12, ⟨[148123, 4748492087], 1, 0⟩), (16, ⟨[1977917, 3911], 1, 0⟩), (18, ⟨[], 217973615949642553199244631, 608⟩), (22, ⟨[], 154168597062479134669314941883571, 744⟩), (24, ⟨[732541], 1, 0⟩), (28, ⟨[], 92721436434980069480310399645413293, 808⟩), (30, ⟨[], 77122287671734948720232054592456591513307051, 1016⟩)], []⟩),
  (157, ⟨344, 17, [(4, ⟨[1793161], 1, 0⟩), (6, ⟨[1205476469, 12503], 1, 0⟩), (10, ⟨[], 321910472390668481, 400⟩), (16, ⟨[], 137141688616858069571325203831551601, 816⟩)], []⟩),
  (349, ⟨0, 9, [(4, ⟨[510031], 1, 0⟩), (6, ⟨[1812169199976451], 1, 0⟩)], []⟩),
  (541, ⟨0, 6, [], []⟩),
  (733, ⟨0, 4, [], []⟩),
  (797, ⟨8, 4, [(2, ⟨[4051], 1, 0⟩)], []⟩),
  (1117, ⟨0, 3, [], []⟩),
  (1181, ⟨0, 3, [(2, ⟨[1395943], 1, 0⟩)], []⟩),
  (1373, ⟨0, 2, [], []⟩),
  (1693, ⟨0, 4, [], [(1259, 184)]⟩),
  (1949, ⟨0, 2, [], []⟩),
  (2141, ⟨0, 2, [], []⟩),
  (2269, ⟨0, 2, [], []⟩),
  (2333, ⟨8, 4, [], [(1471, 272)]⟩),
  (5981, ⟨8, 2, [], [(227, 168)]⟩),
  (233437, ⟨0, 6, [(4, ⟨[4113721], 1, 0⟩)], [(367, 840)]⟩),
  (993821, ⟨0, 1, [], [(659, 16)]⟩),
  (24903325661, ⟨0, 1, [], [(397, 248)]⟩),
  (96427561501, ⟨0, 1, [], [(557, 80)]⟩),
  (251059142817757, ⟨0, 3, [], [(251, 808)]⟩),
  (29785404613009501, ⟨0, 2, [], [(89, 496)]⟩),
  (109912203092239643840221, ⟨0, 1, [], [(19, 544)]⟩),
  (811141785630879065603160541, ⟨0, 1, [], [(5336717, 296)]⟩)]

private def bucket30 : List (ℕ × Row) := []

private def bucket31 : List (ℕ × Row) := [(31, ⟨5400, 36, [(6, ⟨[917087137], 1, 0⟩), (10, ⟨[150332843], 1, 0⟩), (12, ⟨[7908811, 2426789], 1, 0⟩), (16, ⟨[751670559138758105956097], 1, 0⟩), (18, ⟨[571], 88770666332610762169, 456⟩), (22, ⟨[], 667110388134976008804624141476513, 760⟩), (28, ⟨[], 157239352376340524231485994405813969, 816⟩), (30, ⟨[], 568972471024107865287021434301977158534824481, 1040⟩)], []⟩),
  (223, ⟨0, 15, [(4, ⟨[30431], 1, 0⟩), (6, ⟨[5076443, 1709], 1, 0⟩), (10, ⟨[379721, 3499], 1, 0⟩), (12, ⟨[], 192301713437249830660141039, 608⟩)], []⟩),
  (479, ⟨8, 6, [(2, ⟨[5347], 1, 0⟩), (4, ⟨[52753304641], 1, 0⟩)], []⟩),
  (607, ⟨0, 5, [(4, ⟨[2229158741], 1, 0⟩)], []⟩),
  (863, ⟨0, 4, [], []⟩),
  (991, ⟨0, 4, [], [(197, 56)]⟩),
  (1439, ⟨0, 2, [], []⟩),
  (1567, ⟨0, 2, [], []⟩),
  (1759, ⟨0, 2, [], []⟩),
  (1823, ⟨0, 2, [], []⟩),
  (1951, ⟨0, 6, [], [(113, 416)]⟩),
  (2143, ⟨0, 2, [], []⟩),
  (2207, ⟨0, 2, [], []⟩),
  (4831, ⟨0, 6, [], [(37140797, 528)]⟩),
  (5023, ⟨0, 1, [], [(953, 56)]⟩),
  (5279, ⟨8, 4, [(2, ⟨[4177], 1, 0⟩)], [(67, 320)]⟩),
  (30431, ⟨0, 6, [], [(223, 688)]⟩),
  (598303, ⟨0, 1, [], [(773, 112)]⟩),
  (43580447, ⟨0, 2, [], [(83, 368)]⟩),
  (44236319, ⟨0, 1, [], [(347, 192)]⟩),
  (19481464031, ⟨0, 2, [], [(727, 440)]⟩),
  (13625956967612438879, ⟨0, 1, [], [(241, 232)]⟩),
  (434995922491317607327, ⟨0, 1, [], [(465900166691, 112)]⟩)]

private def bucket32 : List (ℕ × Row) := []

private def bucket33 : List (ℕ × Row) := [(97, ⟨480, 32, [(4, ⟨[262321], 1, 0⟩), (6, ⟨[20241187, 967], 1, 0⟩), (10, ⟨[837197335075000483], 1, 0⟩), (12, ⟨[8224356155341457, 20359], 1, 0⟩), (16, ⟨[62065212901958868055012327674641], 1, 0⟩), (18, ⟨[], 27246376531261652103280501613899, 728⟩), (22, ⟨[], 1099969889942338651814361473424613507172281, 976⟩), (24, ⟨[262321], 1, 0⟩), (28, ⟨[], 43063473855579661053230277441618438645892773629932925021, 1288⟩), (30, ⟨[], 405184225507149030849843680448187889219205107084038891522687, 1384⟩)], []⟩),
  (353, ⟨0, 9, [(2, ⟨[6577], 1, 0⟩), (4, ⟨[4201], 1, 0⟩), (6, ⟨[1940350890330343], 1, 0⟩), (8, ⟨[6577], 1, 0⟩)], []⟩),
  (673, ⟨8, 11, [(4, ⟨[192811], 1, 0⟩), (10, ⟨[], 41832052827966414311, 456⟩)], [(1601, 504)]⟩),
  (929, ⟨8, 3, [(2, ⟨[5503], 1, 0⟩)], []⟩),
  (1249, ⟨0, 3, [], []⟩),
  (1697, ⟨0, 2, [], []⟩),
  (1889, ⟨0, 2, [], []⟩),
  (2017, ⟨0, 14, [(4, ⟨[617341], 1, 0⟩), (10, ⟨[], 4419297420801248089593523, 568⟩), (12, ⟨[], 34626998914598963804823288893576727791, 872⟩)], [(79, 1120)]⟩),
  (2081, ⟨0, 2, [], []⟩),
  (2273, ⟨0, 2, [], []⟩),
  (6689, ⟨0, 2, [], [(83, 96)]⟩),
  (8161, ⟨0, 4, [], [(83, 328)]⟩),
  (30241, ⟨0, 7, [], [(10303, 728)]⟩),
  (384481, ⟨0, 2, [], [(17293, 216)]⟩),
  (1806113, ⟨8, 4, [(2, ⟨[171686630257], 1, 0⟩)], [(11, 512)]⟩),
  (2961121, ⟨0, 3, [], [(317, 392)]⟩),
  (4216801, ⟨0, 1, [], [(643, 24)]⟩),
  (39449441, ⟨8, 7, [(2, ⟨[140521, 6163], 1, 0⟩), (6, ⟨[], 659752293556513666386731532041114454228919, 968⟩)], [(79, 1264)]⟩),
  (917087137, ⟨0, 6, [(4, ⟨[], 707363113097541065394066657400343621, 832⟩)], [(31, 1192)]⟩),
  (3276517921, ⟨0, 3, [], [(239, 728)]⟩),
  (15991874273, ⟨0, 1, [], [(83, 184)]⟩),
  (23971944503021153, ⟨0, 1, [], [(109, 272)]⟩),
  (50544702849929377, ⟨0, 2, [], [(11, 552)]⟩),
  (703207451121161180833, ⟨0, 2, [], [(331, 688)]⟩),
  (298001434996696772340986314384801, ⟨0, 1, [], [(107, 304)]⟩)]

private def bucket34 : List (ℕ × Row) := []

private def bucket35 : List (ℕ × Row) := [(163, ⟨8, 22, [(4, ⟨[1601, 1301], 1, 0⟩), (6, ⟨[18871143464293], 1, 0⟩), (10, ⟨[579189657172292026411], 1, 0⟩), (12, ⟨[], 353935270032444417543418921, 616⟩), (16, ⟨[], 1045385229073696091726753742628399, 760⟩), (18, ⟨[], 6638186796150908519200060724906649994573, 920⟩)], []⟩),
  (227, ⟨8, 15, [(2, ⟨[709], 1, 0⟩), (4, ⟨[2666986681], 1, 0⟩), (6, ⟨[4999, 947963087], 1, 0⟩), (8, ⟨[709], 1, 0⟩), (10, ⟨[5897, 517243], 1, 0⟩), (12, ⟨[5981], 1, 0⟩), (14, ⟨[709], 1, 0⟩)], []⟩),
  (419, ⟨8, 8, [(4, ⟨[996625831], 1, 0⟩), (6, ⟨[713406215047], 1, 0⟩)], []⟩),
  (547, ⟨8, 6, [(4, ⟨[208097431], 1, 0⟩)], []⟩),
  (739, ⟨0, 4, [], []⟩),
  (1123, ⟨0, 3, [], []⟩),
  (1187, ⟨0, 3, [], []⟩),
  (1571, ⟨0, 2, [], []⟩),
  (1699, ⟨8, 4, [], [(1301, 224)]⟩),
  (2083, ⟨0, 5, [(4, ⟨[28070044711], 1, 0⟩)], [(449, 320)]⟩),
  (2531, ⟨8, 6, [], [(107, 464)]⟩),
  (5347, ⟨0, 4, [], [(479, 288)]⟩),
  (15971, ⟨0, 6, [], [(443, 568)]⟩),
  (20241187, ⟨8, 7, [(4, ⟨[], 1120844070837654791899961, 552⟩)], [(97, 1336)]⟩),
  (52379047267, ⟨0, 3, [], [(61, 784)]⟩),
  (465900166691, ⟨0, 3, [(2, ⟨[434995922491317607327], 1, 0⟩)], [(179, 728)]⟩),
  (555085255645420259, ⟨0, 3, [], [(113, 1296)]⟩),
  (837197335075000483, ⟨0, 3, [], [(97, 1152)]⟩),
  (3016442826067111579027810742400547, ⟨0, 1, [], [(5113, 64)]⟩)]

private def bucket36 : List (ℕ × Row) := []

private def bucket37 : List (ℕ × Row) := [(37, ⟨4520, 29, [(4, ⟨[4271], 1, 0⟩), (6, ⟨[37140797], 1, 0⟩), (10, ⟨[1855860368209], 1, 0⟩), (12, ⟨[6765811783780036261], 1, 0⟩), (16, ⟨[], 20685514809952653407837, 512⟩), (18, ⟨[], 17359221971967836881896586927, 656⟩), (22, ⟨[], 692212272557557726349195515994581, 760⟩), (24, ⟨[4271], 1, 0⟩), (28, ⟨[], 358254435586854489522308696526647569025677, 960⟩)], []⟩),
  (101, ⟨840, 24, [(2, ⟨[10303], 1, 0⟩), (6, ⟨[15100497917], 1, 0⟩), (8, ⟨[10303], 1, 0⟩), (10, ⟨[1876403, 2585122674619], 1, 0⟩), (12, ⟨[60919, 2891083442729], 1, 0⟩), (16, ⟨[], 495524866683236613273561451103, 688⟩), (18, ⟨[], 170902383709652215219813338051451, 744⟩), (20, ⟨[10303], 1, 0⟩), (22, ⟨[], 2674814932656234398364682705905741356866709, 984⟩)], []⟩),
  (229, ⟨0, 16, [(4, ⟨[251101831], 1, 0⟩), (6, ⟨[215227848907], 1, 0⟩), (10, ⟨[398341412240537151131351], 1, 0⟩), (12, ⟨[], 20889421999306008742479178021, 656⟩)], [(53, 64)]⟩),
  (293, ⟨8, 11, [(2, ⟨[86143], 1, 0⟩), (4, ⟨[412891], 1, 0⟩), (6, ⟨[6718489], 1, 0⟩), (8, ⟨[86143], 1, 0⟩), (10, ⟨[210988204328838971959], 1, 0⟩)], []⟩),
  (421, ⟨0, 13, [(10, ⟨[], 175329003232435390152089111, 608⟩), (12, ⟨[], 99575709554055482701323787, 600⟩)], [(1394714501, 352)]⟩),
  (613, ⟨8, 5, [(4, ⟨[53551], 1, 0⟩)], []⟩),
  (677, ⟨0, 5, [(2, ⟨[459007], 1, 0⟩), (4, ⟨[193811], 1, 0⟩)], []⟩),
  (997, ⟨8, 6, [(4, ⟨[461955121], 1, 0⟩)], [(1301, 272)]⟩),
  (1061, ⟨0, 3, [], []⟩),
  (1381, ⟨0, 2, [], []⟩),
  (1637, ⟨0, 2, [], []⟩),
  (2213, ⟨0, 2, [], []⟩),
  (8933, ⟨0, 2, [], [(137, 184)]⟩),
  (19301, ⟨0, 9, [(6, ⟨[1782803049176515245950183], 1, 0⟩)], [(167, 1008)]⟩),
  (88741, ⟨0, 3, [], [(17, 360)]⟩),
  (2426789, ⟨0, 2, [], [(31, 336)]⟩),
  (77053541, ⟨0, 1, [], [(577, 64)]⟩),
  (351837221, ⟨0, 2, [], [(709, 264)]⟩),
  (1445413861, ⟨0, 2, [], [(1723, 408)]⟩),
  (3158528101, ⟨0, 3, [], [(11, 664)]⟩),
  (11488911589, ⟨0, 2, [], [(233, 520)]⟩),
  (12936304421, ⟨0, 2, [], [(337, 384)]⟩),
  (18871143464293, ⟨0, 3, [], [(163, 928)]⟩),
  (6115909044841454629, ⟨0, 1, [], [(11, 496)]⟩),
  (6765811783780036261, ⟨0, 2, [], [(37, 680)]⟩),
  (2664128404134007786366568953129253, ⟨0, 1, [], [(109, 240)]⟩)]

private def bucket38 : List (ℕ × Row) := []

private def bucket39 : List (ℕ × Row) := [(103, ⟨456, 30, [(4, ⟨[10332211], 1, 0⟩), (6, ⟨[585604027], 1, 0⟩), (10, ⟨[24837228904511], 1, 0⟩), (12, ⟨[313], 4599804903375193615897, 496⟩), (16, ⟨[], 9531993265696373376448650946993, 720⟩), (18, ⟨[], 1719123581448138027562643544243028633, 840⟩), (22, ⟨[], 382096079363662483730835826588152283, 824⟩), (24, ⟨[10332211], 1, 0⟩), (28, ⟨[], 1493658648664006489393998788649990081056477, 976⟩)], []⟩),
  (167, ⟨8, 21, [(2, ⟨[28057], 1, 0⟩), (4, ⟨[19301], 1, 0⟩), (6, ⟨[31130721917], 1, 0⟩), (8, ⟨[28057], 1, 0⟩), (10, ⟨[1940599], 1, 0⟩), (12, ⟨[], 473375783427855652553947921, 616⟩), (14, ⟨[28057], 1, 0⟩), (16, ⟨[], 67575223230561311592283823, 600⟩), (18, ⟨[], 10268449314768133715916636356439123166297, 928⟩), (20, ⟨[28057], 1, 0⟩)], []⟩),
  (359, ⟨8, 9, [(4, ⟨[16656709681], 1, 0⟩), (6, ⟨[1303], 1, 0⟩)], []⟩),
  (487, ⟨0, 6, [(4, ⟨[2573621], 1, 0⟩)], []⟩),
  (743, ⟨0, 4, [(2, ⟨[552793], 1, 0⟩)], []⟩),
  (1063, ⟨8, 5, [(4, ⟨[1291], 1, 0⟩)], [(719, 136)]⟩),
  (1319, ⟨0, 2, [], []⟩),
  (1447, ⟨0, 2, [], []⟩),
  (1511, ⟨0, 2, [], []⟩),
  (1831, ⟨0, 2, [], []⟩),
  (2087, ⟨0, 2, [], []⟩),
  (2791, ⟨0, 3, [], [(5581, 176)]⟩),
  (4967, ⟨0, 4, [], [(307, 312)]⟩),
  (9511, ⟨0, 1, [], [(569, 72)]⟩),
  (126631, ⟨0, 2, [], [(389, 256)]⟩),
  (1395943, ⟨0, 1, [], [(1181, 16)]⟩),
  (996625831, ⟨0, 1, [], [(419, 216)]⟩),
  (28070044711, ⟨0, 1, [], [(2083, 72)]⟩),
  (1750258119644519, ⟨0, 3, [], [(79, 960)]⟩),
  (1940350890330343, ⟨0, 1, [], [(353, 184)]⟩),
  (47834644354838156839, ⟨0, 2, [], [(127, 696)]⟩),
  (1782803049176515245950183, ⟨0, 1, [], [(19301, 336)]⟩),
  (362759437743508955104646759, ⟨0, 1, [], [(61, 312)]⟩)]

private def bucket40 : List (ℕ × Row) := []

private def bucket41 : List (ℕ × Row) := [(41, ⟨3848, 30, [(2, ⟨[1723], 1, 0⟩), (6, ⟨[113229229], 1, 0⟩), (8, ⟨[1723], 1, 0⟩), (10, ⟨[4499415031], 1, 0⟩), (12, ⟨[17615988547, 110969, 11831], 1, 0⟩), (16, ⟨[], 65353006687519380705093457, 600⟩), (18, ⟨[], 8759939737000245511941799, 576⟩), (20, ⟨[1723], 1, 0⟩), (22, ⟨[], 10919610054116823386575609431067, 720⟩), (26, ⟨[1723], 1, 0⟩), (28, ⟨[], 71613420061852753096102806653829320929859, 944⟩)], []⟩),
  (233, ⟨8, 15, [(4, ⟨[95483851], 1, 0⟩), (6, ⟨[11488911589], 1, 0⟩), (10, ⟨[], 20592037022359530080981, 512⟩), (12, ⟨[], 8906195099362022915492443, 576⟩)], []⟩),
  (617, ⟨8, 5, [(2, ⟨[3931], 1, 0⟩), (4, ⟨[145159381141], 1, 0⟩)], []⟩),
  (809, ⟨0, 4, [], []⟩),
  (937, ⟨8, 4, [], [(1259, 96)]⟩),
  (1129, ⟨0, 3, [], []⟩),
  (1193, ⟨8, 3, [(2, ⟨[1424443], 1, 0⟩)], []⟩),
  (1321, ⟨0, 2, [], []⟩),
  (2089, ⟨0, 2, [], []⟩),
  (2153, ⟨0, 2, [], []⟩),
  (2281, ⟨0, 2, [], []⟩),
  (2857, ⟨8, 5, [(4, ⟨[2837431], 1, 0⟩)], [(139, 312)]⟩),
  (4201, ⟨0, 4, [], [(353, 320)]⟩),
  (15401, ⟨0, 6, [], [(131, 608)]⟩),
  (140521, ⟨0, 6, [], [(39449441, 816)]⟩),
  (156841, ⟨0, 6, [], [(11411291417, 792)]⟩),
  (3500201, ⟨0, 9, [(6, ⟨[], 1838899655129319885229541111772954904207, 912⟩)], [(43, 1392)]⟩),
  (87683177, ⟨8, 4, [(2, ⟨[2971], 1, 0⟩)], [(139, 848)]⟩),
  (201261481, ⟨0, 4, [], [(691, 704)]⟩),
  (534027881, ⟨0, 1, [], [(653, 16)]⟩),
  (2891083442729, ⟨0, 1, [], [(101, 96)]⟩),
  (73467869634582697, ⟨0, 1, [], [(647, 200)]⟩)]

private def bucket42 : List (ℕ × Row) := []

private def bucket43 : List (ℕ × Row) := [(43, ⟨3336, 36, [(4, ⟨[3500201], 1, 0⟩), (10, ⟨[6038099], 1, 0⟩), (12, ⟨[40911050578149780601], 1, 0⟩), (16, ⟨[647], 216177342546567307679383, 536⟩), (18, ⟨[46399, 2699], 1, 0⟩), (22, ⟨[], 884148445987561332939645066201750893, 832⟩), (24, ⟨[3500201], 1, 0⟩), (28, ⟨[], 1017855896372638698662525606765955653113, 904⟩), (30, ⟨[], 1461890523671284075011765886003354761707899297, 1048⟩)], []⟩),
  (107, ⟨792, 22, [(4, ⟨[627091], 1, 0⟩), (6, ⟨[1214826131], 1, 0⟩), (10, ⟨[2531, 715903], 1, 0⟩), (12, ⟨[], 17354493736051281660371, 512⟩), (16, ⟨[298001434996696772340986314384801], 1, 0⟩), (18, ⟨[], 1458367844971174212254357, 560⟩)], []⟩),
  (491, ⟨8, 6, [(2, ⟨[6529], 1, 0⟩)], []⟩),
  (619, ⟨0, 5, [(4, ⟨[212561], 1, 0⟩)], []⟩),
  (683, ⟨8, 4, [], []⟩),
  (811, ⟨0, 4, [], []⟩),
  (1259, ⟨8, 6, [(2, ⟨[1693, 937], 1, 0⟩), (4, ⟨[64012601], 1, 0⟩)], [(113, 280)]⟩),
  (1451, ⟨0, 2, [], []⟩),
  (1579, ⟨0, 2, [], []⟩),
  (2027, ⟨0, 2, [], []⟩),
  (3499, ⟨0, 1, [], [(223, 16)]⟩),
  (4651, ⟨0, 7, [(6, ⟨[], 10124449621171512510157, 504⟩)], [(30103, 584)]⟩),
  (95531, ⟨0, 8, [(6, ⟨[], 1805462172200657056568965897, 632⟩)], [(173, 936)]⟩),
  (192811, ⟨0, 4, [], [(673, 512)]⟩),
  (579883, ⟨0, 1, [], [(761, 120)]⟩),
  (93853931, ⟨8, 4, [(2, ⟨[628561], 1, 0⟩)], [(179, 848)]⟩),
  (150332843, ⟨8, 5, [(2, ⟨[840241], 1, 0⟩), (4, ⟨[], 510758361936547368035080662373801, 760⟩)], [(31, 1032)]⟩),
  (188686763, ⟨0, 2, [], [(283, 336)]⟩),
  (13739597803, ⟨0, 1, [], [(317, 256)]⟩),
  (601479790507, ⟨0, 1, [], [(398137391, 96)]⟩),
  (805243954219, ⟨0, 1, [], [(59, 272)]⟩),
  (4242586390571, ⟨0, 2, [], [(61, 592)]⟩),
  (32528030679467, ⟨0, 3, [(2, ⟨[], 1058072779884378909726083557, 624⟩)], [(313, 808)]⟩),
  (61852291453291, ⟨0, 1, [], [(5107, 184)]⟩),
  (579189657172292026411, ⟨0, 2, [], [(163, 688)]⟩),
  (303309617049998388989376043, ⟨0, 1, [], [(11, 224)]⟩),
  (607127818287731321660577427051, ⟨0, 1, [], [(61, 216)]⟩)]

private def bucket44 : List (ℕ × Row) := []

private def bucket45 : List (ℕ × Row) := [(109, ⟨704, 23, [(4, ⟨[24061], 1, 0⟩), (6, ⟨[53306107], 1, 0⟩), (10, ⟨[9967, 23971944503021153], 1, 0⟩), (12, ⟨[], 2838707974206810175409941, 568⟩), (16, ⟨[400706797255068758036954693985521], 1, 0⟩), (18, ⟨[2664128404134007786366568953129253], 1, 0⟩), (22, ⟨[], 17292468164115937822775139251397028589, 864⟩)], []⟩),
  (173, ⟨40, 20, [(2, ⟨[30103], 1, 0⟩), (4, ⟨[95531], 1, 0⟩), (6, ⟨[3144079, 8576317], 1, 0⟩), (8, ⟨[30103], 1, 0⟩), (10, ⟨[1050148826719336195721], 1, 0⟩), (12, ⟨[], 4604380875173944579871833, 568⟩), (14, ⟨[30103], 1, 0⟩), (16, ⟨[576601210794774030777521445754267], 1, 0⟩), (18, ⟨[], 12135078677104344006949726606153368979, 856⟩)], []⟩),
  (557, ⟨8, 6, [(4, ⟨[96427561501], 1, 0⟩)], []⟩),
  (877, ⟨0, 4, [], []⟩),
  (941, ⟨0, 3, [(2, ⟨[1093], 1, 0⟩)], []⟩),
  (1069, ⟨0, 3, [], []⟩),
  (1453, ⟨0, 4, [], [(131, 192)]⟩),
  (1709, ⟨0, 4, [(2, ⟨[2922391], 1, 0⟩)], [(223, 200)]⟩),
  (1901, ⟨0, 2, [], []⟩),
  (2029, ⟨0, 2, [], []⟩),
  (2221, ⟨0, 2, [], [(599, 48)]⟩),
  (2861, ⟨8, 7, [(2, ⟨[430957], 1, 0⟩), (6, ⟨[548604002128702866067], 1, 0⟩)], [(149, 504)]⟩),
  (4013, ⟨0, 5, [(4, ⟨[23582627392631], 1, 0⟩)], [(53, 424)]⟩),
  (119981, ⟨8, 2, [], [(277, 272)]⟩),
  (430957, ⟨0, 3, [], [(2861, 392)]⟩),
  (3409261, ⟨0, 1, [], [(467, 160)]⟩),
  (56277101, ⟨0, 1, [], [(593, 56)]⟩),
  (113229229, ⟨0, 5, [(4, ⟨[], 14943128090790341631100983283831, 720⟩)], [(41, 1032)]⟩),
  (5908670381, ⟨0, 3, [], [(277, 568)]⟩),
  (19408913261, ⟨0, 2, [], [(373, 288)]⟩),
  (126867415853933, ⟨8, 2, [], [(67, 752)]⟩),
  (54865148032607481054509, ⟨0, 1, [], [(257, 168)]⟩),
  (654310030787252914425733357, ⟨0, 1, [], [(277, 48)]⟩),
  (751410597400064602523400427092397, ⟨0, 1, [], [(67, 776)]⟩)]

private def bucket46 : List (ℕ × Row) := []

private def bucket47 : List (ℕ × Row) := [(47, ⟨4384, 2, [], []⟩),
  (239, ⟨0, 16, [(2, ⟨[3019], 1, 0⟩), (4, ⟨[3276517921], 1, 0⟩), (8, ⟨[3019], 1, 0⟩), (10, ⟨[26550464126812634441687], 1, 0⟩), (12, ⟨[], 1505656684590852648797983, 560⟩), (14, ⟨[3019], 1, 0⟩)], [(367, 104)]⟩),
  (367, ⟨8, 31, [(4, ⟨[5885051], 1, 0⟩), (6, ⟨[92882357, 233437], 1, 0⟩), (10, ⟨[1783], 24928392738061853664119, 520⟩), (12, ⟨[112954068984392784784168156157], 1, 0⟩), (16, ⟨[239], 454406051013462760838522105594576896399, 896⟩), (18, ⟨[], 14627635688583596304904549227422284256181294097, 1072⟩), (22, ⟨[], 265361792655217113569180781344050306870668083763495831857, 1312⟩), (24, ⟨[5885051], 1, 0⟩), (28, ⟨[], 131492134527525779887434804052965417280162531909825653333340702499851, 1584⟩), (30, ⟨[], 127863386520469286050296750921165585890430098572539918150756136031275240019, 1720⟩)], [(83, 1528)]⟩),
  (431, ⟨0, 7, [(6, ⟨[967, 1009], 1, 0⟩)], []⟩),
  (751, ⟨0, 5, [], [(6577, 80)]⟩),
  (1327, ⟨0, 2, [], []⟩),
  (1583, ⟨0, 2, [], []⟩),
  (2287, ⟨0, 2, [], []⟩),
  (3823, ⟨0, 4, [], [(24061, 312)]⟩),
  (4271, ⟨8, 11, [(2, ⟨[331, 277, 199], 1, 0⟩), (8, ⟨[331], 1, 0⟩), (10, ⟨[], 1580041359719490877472554303, 632⟩)], [(37, 1016)]⟩),
  (9391, ⟨0, 1, [], [(983, 56)]⟩),
  (9967, ⟨8, 4, [], [(109, 408)]⟩),
  (11503, ⟨0, 3, [], [(467, 304)]⟩),
  (53551, ⟨0, 1, [], [(613, 40)]⟩),
  (398137391, ⟨0, 3, [(2, ⟨[601479790507], 1, 0⟩)], [(257, 552)]⟩),
  (3703062191, ⟨0, 1, [], [(449, 184)]⟩),
  (153436090543, ⟨0, 3, [], [(73, 816)]⟩),
  (3740221981231, ⟨0, 2, [], [(11, 384)]⟩),
  (1890149702927663, ⟨0, 3, [], [(67, 1168)]⟩),
  (3693170746409441903, ⟨0, 1, [], [(211, 120)]⟩)]

private def bucket48 : List (ℕ × Row) := []

private def bucket49 : List (ℕ × Row) := [(113, ⟨16, 34, [(4, ⟨[59581, 251], 1, 0⟩), (10, ⟨[555085255645420259], 1, 0⟩), (12, ⟨[68147, 1951, 802198966531], 1, 0⟩), (16, ⟨[1259], 566356365970842946503877118579, 688⟩), (18, ⟨[], 9104841786285852222140180721263281123, 856⟩), (22, ⟨[], 1484520425576434196455942238665054573307722183, 1048⟩), (24, ⟨[59581], 1, 0⟩), (28, ⟨[], 3090699901812715724400209560241181333420642869189106280381, 1336⟩), (30, ⟨[], 126897578926837836285743652330288245808515076516642116058473, 1368⟩)], []⟩),
  (241, ⟨8, 14, [(6, ⟨[3117376319], 1, 0⟩), (10, ⟨[13625956967612438879], 1, 0⟩), (12, ⟨[], 1698257678577380445298567, 560⟩)], []⟩),
  (433, ⟨8, 7, [(4, ⟨[1768661], 1, 0⟩), (6, ⟨[1706822489], 1, 0⟩)], []⟩),
  (881, ⟨0, 4, [(2, ⟨[40897], 1, 0⟩)], []⟩),
  (1009, ⟨0, 3, [], [(431, 16)]⟩),
  (1201, ⟨0, 3, [], []⟩),
  (1777, ⟨0, 2, [], []⟩),
  (2161, ⟨0, 4, [], [(593, 200)]⟩),
  (6449, ⟨0, 4, [], [(139, 304)]⟩),
  (6577, ⟨8, 5, [(4, ⟨[751], 1, 0⟩)], [(353, 456)]⟩),
  (262321, ⟨16, 11, [(1, ⟨[4231], 1, 0⟩), (6, ⟨[197], 2676575366958813839, 424⟩), (10, ⟨[], 920352797740949236348338921720525914292584563211, 1112⟩)], [(97, 1472)]⟩),
  (830833, ⟨0, 7, [(4, ⟨[], 1397336797170807890641, 488⟩), (6, ⟨[], 328914448003502041859441764822572343, 824⟩)], [(911, 1088)]⟩),
  (840241, ⟨0, 4, [], [(150332843, 592)]⟩),
  (34770289, ⟨0, 3, [], [(443, 424)]⟩),
  (52274161, ⟨0, 1, [], [(463, 168)]⟩),
  (461955121, ⟨0, 1, [], [(997, 160)]⟩),
  (2662289521, ⟨0, 2, [], [(193, 472)]⟩),
  (4802611441, ⟨0, 3, [], [(263, 536)]⟩),
  (16656709681, ⟨0, 2, [], [(359, 304)]⟩),
  (171686630257, ⟨0, 1, [], [(1806113, 176)]⟩),
  (141451988078598368963321713, ⟨0, 2, [], [(151, 1040)]⟩),
  (400706797255068758036954693985521, ⟨0, 1, [], [(109, 352)]⟩),
  (59416196556663663338167408436938801, ⟨0, 1, [], [(149, 472)]⟩)]

private def bucket50 : List (ℕ × Row) := []

private def bucket51 : List (ℕ × Row) := [(179, ⟨80, 19, [(4, ⟨[93853931], 1, 0⟩), (6, ⟨[465900166691], 1, 0⟩), (10, ⟨[], 1476506973452541937787, 488⟩), (12, ⟨[], 13773436437177678648842599, 584⟩), (16, ⟨[], 8614271778343053099690062630693, 712⟩), (18, ⟨[], 35792133474583554973841412894654212574781, 936⟩)], []⟩),
  (307, ⟨8, 17, [(4, ⟨[1051, 1621], 1, 0⟩), (6, ⟨[1274564409623], 1, 0⟩), (10, ⟨[], 12135499643725165489, 440⟩), (12, ⟨[4967], 1, 0⟩), (16, ⟨[], 22053675034602274485575902995876173, 792⟩)], [(17, 424)]⟩),
  (499, ⟨8, 6, [(4, ⟨[55918991], 1, 0⟩)], []⟩),
  (563, ⟨0, 6, [(2, ⟨[10243], 1, 0⟩), (4, ⟨[100648118041], 1, 0⟩)], []⟩),
  (691, ⟨8, 19, [(6, ⟨[201261481, 88523], 1, 0⟩), (10, ⟨[], 24854751785966517721989384461, 656⟩), (12, ⟨[], 11867671737515078848413213281823433, 792⟩), (16, ⟨[], 6107647843075281563923824418421953565086099, 992⟩), (18, ⟨[], 1291914609293426832775792841959712034923417907022909, 1184⟩)], [(89, 448), (149, 664)]⟩),
  (883, ⟨8, 4, [], [(199, 80)]⟩),
  (947, ⟨0, 3, [], []⟩),
  (1459, ⟨0, 2, [], []⟩),
  (1523, ⟨0, 2, [], []⟩),
  (1907, ⟨0, 2, [], []⟩),
  (2099, ⟨0, 2, [], []⟩),
  (5107, ⟨0, 6, [(4, ⟨[61852291453291], 1, 0⟩)], [(311, 536)]⟩),
  (68147, ⟨8, 4, [], [(113, 512)]⟩),
  (319411, ⟨0, 8, [], [(137, 1048)]⟩),
  (1876403, ⟨0, 4, [], [(101, 664)]⟩),
  (4534771, ⟨0, 1, [], [(2129, 8)]⟩),
  (10332211, ⟨0, 8, [], [(103, 1360)]⟩),
  (160174771, ⟨0, 2, [], [(257, 424)]⟩),
  (15954977651, ⟨0, 2, [], [(647, 352)]⟩),
  (9619414659135667, ⟨0, 1, [], [(461, 24)]⟩),
  (30223862073379814571187, ⟨0, 2, [], [(5581, 816)]⟩)]

private def bucket52 : List (ℕ × Row) := []

private def bucket53 : List (ℕ × Row) := [(53, ⟨2416, 34, [(4, ⟨[5581], 1, 0⟩), (6, ⟨[778986167], 1, 0⟩), (10, ⟨[178250690949465223], 1, 0⟩), (16, ⟨[4013], 121936356626073149, 392⟩), (18, ⟨[229], 48462152114082501880441639027, 664⟩), (22, ⟨[], 370555349068349587926562507, 616⟩), (24, ⟨[5581], 1, 0⟩), (28, ⟨[], 557561594627818128454615555736113703293876861, 1040⟩), (30, ⟨[], 5451909197716512648567801549394409749475252856973123, 1200⟩)], []⟩),
  (181, ⟨8, 23, [(6, ⟨[4338835663], 1, 0⟩), (10, ⟨[52198426022458982993], 1, 0⟩), (12, ⟨[], 1243222805588133145313080453, 624⟩), (16, ⟨[], 1334330052880007782765169510725896497, 840⟩), (18, ⟨[], 43713986862401934971169718340891095138399, 944⟩), (22, ⟨[], 101773284709396412846629241478530447963663365783, 1088⟩)], [(59, 200)]⟩),
  (373, ⟨8, 9, [(4, ⟨[19408913261], 1, 0⟩), (6, ⟨[93115265278967], 1, 0⟩)], []⟩),
  (757, ⟨8, 8, [(4, ⟨[62081], 1, 0⟩)], [(59, 280)]⟩),
  (821, ⟨0, 4, [], []⟩),
  (1013, ⟨0, 3, [(2, ⟨[14071], 1, 0⟩)], []⟩),
  (1973, ⟨0, 2, [], []⟩),
  (2293, ⟨0, 2, [], []⟩),
  (10037, ⟨0, 2, [], [(48037081, 88)]⟩),
  (15797, ⟨0, 2, [], [(11, 208)]⟩),
  (2573621, ⟨0, 1, [], [(487, 144)]⟩),
  (62060021, ⟨0, 1, [], [(19, 16)]⟩),
  (92882357, ⟨8, 4, [], [(367, 848)]⟩),
  (133338869, ⟨8, 2, [], [(19, 432)]⟩),
  (192750517, ⟨0, 2, [], [(263, 408)]⟩),
  (1205476469, ⟨0, 2, [], [(157, 440)]⟩),
  (2919196853, ⟨0, 1, [], [(17, 96)]⟩),
  (41284013010997, ⟨0, 2, [], [(571, 480)]⟩)]

private def bucket54 : List (ℕ × Row) := []

private def bucket55 : List (ℕ × Row) := [(311, ⟨8, 10, [(2, ⟨[5107], 1, 0⟩), (6, ⟨[232096537], 1, 0⟩), (8, ⟨[5107], 1, 0⟩)], []⟩),
  (439, ⟨8, 7, [(4, ⟨[37226181521], 1, 0⟩), (6, ⟨[7883], 1, 0⟩)], []⟩),
  (503, ⟨0, 6, [(4, ⟨[64141071121], 1, 0⟩)], []⟩),
  (631, ⟨0, 8, [], [(587, 208)]⟩),
  (823, ⟨0, 4, [], []⟩),
  (887, ⟨0, 3, [], []⟩),
  (1399, ⟨0, 2, [], []⟩),
  (1783, ⟨8, 12, [(4, ⟨[67271], 1, 0⟩), (6, ⟨[32147832919817717593], 1, 0⟩), (10, ⟨[], 1766453229963965970785097323, 632⟩)], [(367, 896)]⟩),
  (1847, ⟨0, 2, [], []⟩),
  (2039, ⟨0, 2, [], []⟩),
  (2551, ⟨8, 6, [], [(3019, 464)]⟩),
  (3511, ⟨0, 3, [], [(3937230404603, 200)]⟩),
  (11831, ⟨8, 2, [], [(41, 200)]⟩),
  (14071, ⟨0, 1, [], [(1013, 48)]⟩),
  (60919, ⟨0, 4, [], [(101, 504)]⟩),
  (1940599, ⟨0, 4, [], [(167, 656)]⟩),
  (2837431, ⟨0, 1, [], [(2857, 16)]⟩),
  (778986167, ⟨0, 6, [(2, ⟨[606819449156338057], 1, 0⟩), (4, ⟨[], 33475440309245235533746923537320531, 800⟩)], [(53, 1280)]⟩),
  (4499415031, ⟨0, 4, [], [(41, 856)]⟩),
  (4748492087, ⟨0, 2, [], [(29, 296)]⟩),
  (23582627392631, ⟨0, 1, [], [(4013, 96)]⟩),
  (93115265278967, ⟨0, 1, [], [(373, 144)]⟩),
  (27935336611728311, ⟨0, 1, [], [(45319, 336)]⟩),
  (210988204328838971959, ⟨0, 1, [], [(293, 56)]⟩),
  (32142180034067960734115528951, ⟨0, 1, [], [(709, 328)]⟩)]

private def bucket56 : List (ℕ × Row) := []

private def bucket57 : List (ℕ × Row) := [(313, ⟨8, 18, [(4, ⟨[875335231], 1, 0⟩), (6, ⟨[32528030679467], 1, 0⟩), (10, ⟨[199], 45496715226775242238997, 520⟩), (16, ⟨[], 8513323650861412285292940499857514436561, 928⟩)], [(103, 536)]⟩),
  (569, ⟨8, 5, [(4, ⟨[9511], 1, 0⟩)], []⟩),
  (761, ⟨8, 4, [(2, ⟨[579883], 1, 0⟩)], []⟩),
  (953, ⟨8, 3, [(2, ⟨[5023], 1, 0⟩)], []⟩),
  (1657, ⟨0, 2, [], []⟩),
  (1721, ⟨0, 2, [], []⟩),
  (1913, ⟨0, 2, [], []⟩),
  (2297, ⟨0, 2, [], []⟩),
  (5113, ⟨8, 11, [(4, ⟨[13080080081], 1, 0⟩), (6, ⟨[10768274427527], 1, 0⟩), (10, ⟨[3016442826067111579027810742400547], 1, 0⟩)], [(71, 1008)]⟩),
  (11257, ⟨0, 4, [], [(3019, 368)]⟩),
  (70841, ⟨8, 8, [(2, ⟨[39103, 128341], 1, 0⟩)], [(19, 952)]⟩),
  (110969, ⟨0, 2, [], [(41, 264)]⟩),
  (222841, ⟨0, 6, [], [(709, 784)]⟩),
  (461561, ⟨0, 5, [], [(73, 616)]⟩),
  (704761, ⟨0, 1, [], [(839, 96)]⟩),
  (2180921, ⟨0, 3, [(2, ⟨[1478526139], 1, 0⟩)], [(331, 488)]⟩),
  (4113721, ⟨0, 2, [], [(233437, 272)]⟩),
  (64012601, ⟨0, 1, [], [(1259, 112)]⟩),
  (2666986681, ⟨0, 3, [], [(227, 664)]⟩),
  (15595887414521, ⟨0, 1, [], [(1987, 248)]⟩),
  (18944890940537, ⟨0, 3, [], [(29, 920)]⟩),
  (40911050578149780601, ⟨0, 2, [], [(43, 1040)]⟩)]

private def bucket58 : List (ℕ × Row) := []

private def bucket59 : List (ℕ × Row) := [(59, ⟨2816, 16, [(2, ⟨[3541], 1, 0⟩), (4, ⟨[151, 181], 1, 0⟩), (6, ⟨[757, 4691], 1, 0⟩), (8, ⟨[3541], 1, 0⟩), (10, ⟨[805243954219], 1, 0⟩), (12, ⟨[1809873235795386729241], 1, 0⟩), (14, ⟨[3541], 1, 0⟩)], []⟩),
  (251, ⟨8, 19, [(2, ⟨[1471], 1, 0⟩), (6, ⟨[251059142817757], 1, 0⟩), (8, ⟨[1471], 1, 0⟩), (10, ⟨[], 996485371546731729076261, 552⟩), (12, ⟨[62779574892815645663533519513], 1, 0⟩), (16, ⟨[], 249180043038801367302733789834105034017, 888⟩), (18, ⟨[], 1207214305487490710839975196313994249, 832⟩)], [(113, 360)]⟩),
  (379, ⟨8, 8, [(4, ⟨[45869891], 1, 0⟩)], []⟩),
  (443, ⟨0, 13, [(4, ⟨[15971], 1, 0⟩), (6, ⟨[34770289], 1, 0⟩), (10, ⟨[], 4648227196802681694379, 496⟩)], [(67, 376)]⟩),
  (571, ⟨8, 13, [(6, ⟨[41284013010997], 1, 0⟩), (10, ⟨[], 8808628862455349608700119, 576⟩), (12, ⟨[], 3309226438105732213448334229, 632⟩)], [(31, 248), (461, 312)]⟩),
  (827, ⟨8, 4, [(2, ⟨[684757], 1, 0⟩)], []⟩),
  (1019, ⟨0, 3, [], []⟩),
  (1531, ⟨0, 2, [], []⟩),
  (1723, ⟨8, 16, [(4, ⟨[6101, 1445413861], 1, 0⟩), (10, ⟨[], 1767667399325495343379133, 560⟩), (12, ⟨[], 55226652022619479793648525108175427, 800⟩)], [(41, 1200)]⟩),
  (1787, ⟨0, 2, [], []⟩),
  (1979, ⟨0, 2, [], []⟩),
  (4091, ⟨0, 2, [], [(86143, 56)]⟩),
  (301627, ⟨0, 3, [], [(191, 360)]⟩),
  (517243, ⟨0, 1, [], [(227, 128)]⟩),
  (1424443, ⟨0, 1, [], [(1193, 8)]⟩),
  (5885051, ⟨0, 11, [(6, ⟨[], 1703364002236503286219207021380083513, 840⟩), (10, ⟨[], 2166579082116958155313646687912286804292154256965297713469662188707, 1536⟩)], [(367, 1824)]⟩),
  (53306107, ⟨0, 5, [(4, ⟨[], 8074355653340698936673238920201, 712⟩)], [(109, 896)]⟩),
  (585604027, ⟨0, 6, [(4, ⟨[], 44869290061550428223518235328061, 736⟩)], [(103, 1256)]⟩),
  (1478526139, ⟨0, 1, [], [(2180921, 152)]⟩),
  (7960598843, ⟨8, 6, [(2, ⟨[63371133947133537493], 1, 0⟩), (4, ⟨[], 3159638565885970470399839957774658431, 848⟩)], [(151, 1360)]⟩),
  (332144352187, ⟨0, 1, [], [(1274564409623, 64)]⟩),
  (2141993519227, ⟨0, 1, [], [(17, 168)]⟩),
  (2585122674619, ⟨0, 1, [], [(101, 40)]⟩),
  (3937230404603, ⟨8, 3, [(2, ⟨[3511], 1, 0⟩)], [(23, 872)]⟩)]

private def bucket60 : List (ℕ × Row) := []

private def bucket61 : List (ℕ × Row) := [(61, ⟨2376, 23, [(6, ⟨[52379047267], 1, 0⟩), (10, ⟨[4242586390571], 1, 0⟩), (12, ⟨[], 2698588123869212594293, 496⟩), (16, ⟨[362759437743508955104646759], 1, 0⟩), (18, ⟨[607127818287731321660577427051], 1, 0⟩), (22, ⟨[], 40957844886377442763169709027626155549, 872⟩)], []⟩),
  (317, ⟨8, 10, [(4, ⟨[2961121], 1, 0⟩), (6, ⟨[13739597803], 1, 0⟩)], []⟩),
  (509, ⟨8, 6, [(2, ⟨[6037], 1, 0⟩), (4, ⟨[6114099671], 1, 0⟩)], []⟩),
  (701, ⟨0, 10, [(2, ⟨[492103], 1, 0⟩), (8, ⟨[492103], 1, 0⟩)], [(89, 456)]⟩),
  (829, ⟨0, 4, [], []⟩),
  (1021, ⟨0, 3, [], []⟩),
  (1213, ⟨0, 3, [], []⟩),
  (1277, ⟨0, 2, [], []⟩),
  (1597, ⟨0, 2, [], []⟩),
  (1789, ⟨0, 2, [], []⟩),
  (2237, ⟨0, 2, [], []⟩),
  (24061, ⟨0, 9, [(6, ⟨[3823], 1, 0⟩)], [(109, 1000)]⟩),
  (59581, ⟨0, 10, [(6, ⟨[], 395890950235806084732638099, 616⟩)], [(113, 1264)]⟩),
  (617341, ⟨0, 6, [], [(2017, 872)]⟩),
  (732541, ⟨0, 8, [(6, ⟨[], 154522673919080310634923725508989347, 816⟩)], [(29, 1160)]⟩),
  (1977917, ⟨0, 4, [], [(29, 552)]⟩),
  (8576317, ⟨0, 1, [], [(173, 128)]⟩),
  (37140797, ⟨0, 5, [(2, ⟨[4831], 1, 0⟩), (4, ⟨[], 1902851459131659791479107331261, 704⟩)], [(37, 928)]⟩),
  (4097920381, ⟨0, 3, [], [(1087, 552)]⟩),
  (15100497917, ⟨8, 4, [(2, ⟨[228025037356421836807], 1, 0⟩)], [(101, 920)]⟩),
  (31130721917, ⟨0, 4, [], [(167, 896)]⟩),
  (232611722621, ⟨8, 2, [], [(17293, 608)]⟩),
  (112954068984392784784168156157, ⟨0, 2, [], [(367, 1280)]⟩)]

private def bucket62 : List (ℕ × Row) := []

private def bucket63 : List (ℕ × Row) := [(127, ⟨392, 23, [(4, ⟨[262209281], 1, 0⟩), (10, ⟨[47834644354838156839], 1, 0⟩), (12, ⟨[], 17745074512381246528093441, 584⟩), (16, ⟨[], 4616286038541669433183364625464321, 776⟩), (18, ⟨[], 74456077515638586287814488044114033537, 880⟩), (22, ⟨[], 19369349555573971915591022666834837417546889857, 1072⟩)], []⟩),
  (191, ⟨8, 18, [(6, ⟨[10627, 183569], 1, 0⟩), (10, ⟨[], 64955127378814706256961, 528⟩), (12, ⟨[301627], 1, 0⟩), (16, ⟨[], 3153651086937051299292748168322873857, 848⟩)], []⟩),
  (383, ⟨8, 8, [(2, ⟨[147073], 1, 0⟩), (4, ⟨[257351], 1, 0⟩), (6, ⟨[24918639887359], 1, 0⟩)], []⟩),
  (1087, ⟨8, 11, [(4, ⟨[4097920381], 1, 0⟩), (6, ⟨[1651113709150307137], 1, 0⟩), (10, ⟨[381890583129299203178561], 1, 0⟩)], [(257, 680)]⟩),
  (1151, ⟨8, 3, [(2, ⟨[3673], 1, 0⟩)], []⟩),
  (1279, ⟨0, 2, [], []⟩),
  (1471, ⟨0, 15, [(10, ⟨[2333, 4532707776990342372167053], 1, 0⟩), (12, ⟨[], 102718202448455962998021356542005747073, 880⟩)], [(251, 1064)]⟩),
  (1663, ⟨0, 2, [], []⟩),
  (2111, ⟨0, 2, [], []⟩),
  (2239, ⟨0, 2, [], []⟩),
  (5503, ⟨0, 2, [], [(929, 64)]⟩),
  (10303, ⟨8, 11, [(4, ⟨[30241], 1, 0⟩), (6, ⟨[], 9419343444813078071359, 504⟩), (10, ⟨[], 13479666657447977494975605754806702753473, 928⟩)], [(101, 1128)]⟩),
  (39103, ⟨0, 4, [], [(70841, 480)]⟩),
  (46399, ⟨0, 4, [], [(43, 488)]⟩),
  (86143, ⟨0, 5, [(4, ⟨[4091], 1, 0⟩)], [(293, 576)]⟩),
  (459007, ⟨0, 2, [], [(677, 160)]⟩),
  (715903, ⟨0, 2, [], [(107, 168)]⟩),
  (5064511, ⟨0, 5, [], [(283, 728)]⟩),
  (46753151, ⟨0, 2, [], [(347, 328)]⟩),
  (875335231, ⟨0, 4, [], [(313, 936)]⟩),
  (3117376319, ⟨0, 2, [], [(241, 480)]⟩),
  (502628805631, ⟨0, 3, [], [(89, 808)]⟩),
  (18145704541823, ⟨0, 4, [(2, ⟨[], 43651941312362985027271, 520⟩)], [(151, 1160)]⟩),
  (24837228904511, ⟨0, 3, [], [(103, 1040)]⟩),
  (24918639887359, ⟨0, 1, [], [(383, 128)]⟩),
  (369211100186859029135807, ⟨0, 1, [], [(311, 8)]⟩)]

def table : Table := #[bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9, bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19, bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29, bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39, bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49, bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59, bucket60, bucket61, bucket62, bucket63]

def support : ℕ := fromLimbs [49202771859089200419759021839676467847414730820694498843947411815597172830633, 99141682241815528310932776288009777329418011148532218056535508911916484200660, 104384818882149156669846073493459208530318004571942974868762175178813156292621, 61664174725693296886276818455207251472628134930546043223571718410231480362855, 22250228707076734593226796507479855203430585026811861612086295151750183954644, 16537363009892173370843476954165127410271228367390261494321643316727260229394, 20982949738942243364140879124261729911171860809140170734816332711184206977898, 11402445208734718620013475150565652438403068870314784270765142649323018560085, 13245644597147437592439433167054102836443776055373337002563782861760979748746, 76172640685218209339992504993557737247707535268596535296604866554418011359219, 98000413956029439651823579402389052462233963697966658398562277476043726939111, 100724178177326486055472801726672585623014576552495122767344213086487189438662, 32623192448217028537865739529351144186704379271121230861824991540686409487351, 104842486828397504334136366222186720718106570554445042533584427903661806337656, 113122405719921094010965460688910919137350000743035726749069509333804607830332, 98273626912517752690099403174880551978052785943509605609644315704310477695117, 27312986178931150815204203138404461069553019922494039629130460047028452482214, 30977157927596334528394824978944745613087355895829565081519251333496919350700, 67224009356997393658379421783753348008062110765161168984508229231262572876410, 102756615711763581561998564276452935188198823180115554754138536296247833519953, 91527391172302386465734478563264554753591163298107482574494529989482316622371, 48025704239104393000568071668184867672257040471051941573562203235590438084996, 89935148292890921815960790477968239912619454613930134513231247989903253824164, 67241656279236738303134054863790141447459178329317443604089048515624592019328, 82336409406414943496232652105724700967420583741384723680742703884727609985772, 114757486169391845130886015622044804569483120714692013569800426152251078818509, 57832847401323305666697784061792576273791648803172665277836283780174724445040, 32109198327328731223482374259116745808239913427724066910046884722590747946195, 79917056209127611642911685876406371471774667820183545804261546105872421795481, 29294097630397440019441346420046887349396463634003058484270982017069449705857, 252252928901060754120341542171175246760497168587875823195169529080566108164, 85210546710781519141212175616380352600861377026794950408317117038280365256298, 55048082955795680316426200397368651190166646309099033708144328944668623988773, 97480927388359968186166756901677908777541143133008310243439591646415864333152, 31533186256722751462453059439101194294371817429232284316218925585678105523194, 31172129513478029609574965514921801590257720567329153899496304159278843534106, 40695114670612124019978531011946370392578617755649308451832929298687877556145, 93209615319298694950323721344445892555537178619351486220389232249261869298746, 73886008548041035337012241434514693362014718059365809093757327392397823002338, 48576965395263810045214071784689733058780675008732945586760144764677131144430, 101947296047778643674503935440212020964890445230386395976193260060043351185149, 68986877674440131532698996518099375997168682126779085949254897669750164809936, 9675054668869476967726827868521132076294473914170525100325359069239120854056, 59176540016148426301377525908686550135013222228131831297995415103483885937604, 104193390928257673460074928426347703836453153180835719367818521666540215959942, 66352461822924418362040999939915090838601184794598924865360414866491095308640, 105916933118549943538087545625531889596377666517534905194278333397937531069546, 11939885008193411717951231124326207044437683473001366907271669744656449060563, 12008468100815785122508948069740077510668959154898879896324551036075411510021, 16532115979977938869543141061796727964511050803461849908682838393617539446298, 55901990480177478473859673144491254550322868395411604062547870147474247622960, 108869412212468785879846846491353703819089767342174571360244302998489722570678, 42111753836378189811173812140890803388599938199444914542599352230253718767360, 107626634521227592102495234615176563608259898478836994788208776386667669691320, 65370021486701747851778882684240308561714921595434087960417662052020068113479, 68696949858731566337387137021422314724417175902069276928449145192982180323186, 45419268816885482274543140089197955952559577761350887105448203266785831158460, 84302783954888107912920876307261502481017113286815775658142795201097543210967, 20402214905142624797759397528908206870585915171036547814035018293595681548032, 77529373768773771016876370329999466843116876993296950333130184987401362814894, 101321462519077349503494518088604740077219686630432903973007772618876860501587, 104397833471241106959290265945117548853214798382647447027368844646897864124449, 37289667105768221302265720838321611460577241920367105150923676928846672142677, 29870018037452426902148318318366768225857490398112355388984379466357977148597, 26429772631565258910951463934460214871042050451061668635650136480896334534714, 60891746149334083670194792364249289961034937850859173355533333167066085982363, 11149728109984904506092201232921878119107119809873740065170158144721858427193, 19289004191609855985024286218754850128324492663909799657778984360947252142180, 7763529412358490898109963424690526075109308777137758041527356596134490805469, 101361890356011893668201160700589101735566785834485497058014585255038706850727, 15913499542780174693236422058495747570526218716604159531457880838995261248331, 78423464542538179404298190006039510355421235674459427233811098642843664489486, 77191100956525098784934207399008165219913125903216375278179540080090932063279, 44867647581774257920338288106552223003732913257971374720377364896973680984004, 102528613824271314182132550295725055589742313114974399607545711240342231843091, 72131008357868874437873949359845598868277111478213413153540832229792258145033, 6322875857670751849946050516348095513318393246297297338934785386397669826181, 108590026116885359866145427185957133669356010108227399752549590000163586989263, 56491825725086113989887380801454799169310433788808065114478688636604769928678, 21120158915181713630571701287702132389047433367257590200328087152202120832233, 28208982771493155015577329879714312874652762729601330094825623654921148469684, 101453858700206403756302213333523211805833177879830208313128983799985496156440, 110314725931852765477305330403249228137975889076125166005638496035704146294902, 43725629239622409107231030232371450263909866528074275760111892339782469871098, 109102678883154997648882745168923492389655109554562208167339728452585213611965, 28064841239682447573736997934252734539407178653461448854501748407424755589376, 84330090571051958840308996882951264875261984991016605979747184743121687060796, 28982072581909825381861459440989269418119719918903088195883973421040717056066, 41714341252436610722514068060747502218774956998288689358956921145708348265405, 85584734428947209779996701541590620155593673011796347371624950207888654636302, 101780442534977819263661738281305332532082543804043725881022395816041125437433, 114110657891920387913239506811914403844648483773544819944450211310706679957773, 42435120950631552062500063583382700489507090840763666283924239993179475481143, 51456283638819898921662423985861524307561956759052730902061509218537890827877, 5278803450872608404706]

private def inverse : ℕ := fromLimbs [26496589225418346900406764564934273502157579223326596834289872554695101644074, 26415384807155242781577171375494643421308612913318740931000466725793145993040, 66630224112292544667222232397061120151595328030075539470157505737385884924629, 46784992093416475513310946652737990978853010485403271074570942523880186242741, 107940467421177269679771387947071002084590313210672279690676387271839999071447, 91869494204117432842108706208041940360454176938240561072243812790977310796716, 33669293480560310416124971537630252597262802226701443537028610892207945244106, 5008100701434997758378098252830950821926776996801057084411987280161043292116, 107293804997291928958411810764317400168148844167690659013896165999543349076705, 85064678456202256334432806443014784636517314187277627548733769192098132213332, 80449210881714773830869292698995912115368257623826831441517128038475610331764, 96032746465626661501410544349509595026513144523142373421562219468935521964194, 66823067918041964137152806623933632939160177789065178039849844975869686460691, 23764525644840352863616842213962430511707928722688441914093262304796611968007, 89478166555926935043018344607407862143357402973592399945094077908461458456317, 8880647086318097898989885507966481683690837911207527479775488066120160466495, 63497125713814364112350098241066214994441550300430686008856829797919251085600, 70983348708021494395161207200928521817487328214824827982049544238990734732248, 89132069927699898198280373592991950057624141095484706952435902637447053592089, 24829667029139895198728609990514477435370452660631073995111860360186585610431, 37535770227169869776868928288159555883611123311119744324884872970736179301250, 79679529744230779209862407482433144334848397416809466850424014200107636342497, 63073856005018024280690120493085997865514914365740517490405109484250772521631, 98583705257602574032421192218195502145379682001759609029636147014363830529555, 86037217043552794013183580573564758272258477174326734309909330289195223222168, 27886159665794022443058213267824600959907527227566856458373775045237437676337, 105591091775305438937901039144387533640201066637611249901525301138678519720898, 97205918125418716650407301667670608527105676143392974896019193085284394883448, 8391347415854424611170747157258083004609446666558506195357825747858569552192, 85177061794880663681550410485012950698031935032495265393468087842844903484555, 20793591257717340286264337243762165768068995188791761950609731260312625761923, 2527262076106106871108037018992073199736011347350630606444070293717032570814, 38449274065681540098974411725857102587643350192669223751427978381988130755925, 4844285526593359951660555675840829311780898553041356508085303478237598513493, 53991768000420747630067216662609571521299378411325446966442379439410132680858, 95196473642387066246654839589657771327150994761403992692246617643905970765053, 75733910365246145505690554446687508325326950784685377235397529589428612333047, 71862411910962991603812068497799344281843535546043572326039067162610918437377, 103565014258191147867302605843381000996791765413615230552989015208096218698437, 37562511340620773602650918317684248588767813171224090564645684664248251726793, 115477137535997280462671150569537606511577695160461880789936559008411097236741, 53540800661852308051750017270000218928158801179140078809937087094854562930116, 7094217296156857164326771939654328799923480162030258158963634405681859300768, 33984112901230917388317606207636868333060385040244264086713899892225142799554, 33550936277593066018867154597286591276927683074415218293929573920915312919235, 83360068634867048312281250656677907979283814385572302257869764542294631821569, 98005937001323704373365222524277059264165599138972754729441010224750624697773, 10976624504352055332124330162983520569023047575290459950100615566918455627800, 29245772255597383427593516916212680485295665901221916265809151043359439986920, 22489636597303322977878825802636824373249421739024384795713057153172693424361, 52834629541282774084503694062338971913326711645668961757065319637969315503437, 23491619211580677600056088179578207086004921194042089001472050476250801957054, 90149967767098041268935873113143246328480078817141024749948912819997842831410, 33936047030945895689427169563032407210063506262918423623029083509460006265594, 37132878244668619300252718900760358579833224539192343231764257474532066375402, 18923051830640131432732487338709640912978807580868599587066930460132729094940, 91284258082638889154499556388077751032528662071659342725062842156453167890888, 98566169612100198515910907912310586601990276614057438540839128710024521574153, 88208802017385862483489665942998336027393192479212772610970448005362729055223, 2662351636678007652552539285820879097593529024401509934750315378044804247560, 19679356363121733322278729003329117049272659855946517262103499365814507672059, 93307691529200700624171926260965455911238082670773664802990033107982371096010, 54288455761132487327997332969381188600607376421423653023061425497038137137921, 73171748324407250052167021468498507122600458449425644714425837067046486252069, 63836783636231174819436856287447405315485601165006633045784159711131160841940, 70258990397609778179541951845873100801088777776492559330459553904482368224101, 34506822658058561139959090985148151069094324239279440006614539139691288638182, 8690627410137444574115954720859020811778456605172262330388428611488132546254, 110745131791085632238161121300190180558011267422765962513364949589435172064671, 34921450005413882802082777132802066857537957873178566215640908858646867867830, 7913319585419318867863426255076117462390823639454727579453452728871042345408, 75250000819429007678086249242924802261922929276255314375125005092751028781124, 18117114658711617148068551641837183082041269038614474227143284967375775406484, 7325110850342589358429534772518183652066817309901947498346248131815943428354, 94291341778339008336528505442581600927455272210187936728389968798441235261383, 40284371306332307662858383537613087092802678910852755919680629233990950535735, 78988032551225760068383216654391475951716612535901896957409957051750445682393, 87178712528418030211645767971099475855159656600535347074969041320043605165212, 107353774884691572423778832903899525394532161710403369926802202903961398291755, 11182272458002723511174604665145464742206339146126609372677476541790767941189, 1081536978772835414022359500156731525597245559630740754426623123859249126357, 4086029727900330137014576429297346617370345144332905058840680047841733534086, 109259648663819066349924981488010837359057723021633419345495811565322236329932, 24446641108420121732594978040967747062573948179374293447442299189917458834592, 19283571037022407844380360096752021179560553717430125355255543316128781638624, 23123077072008818588049282422918878408563619443716195951099387408336161422509, 23445739951239547518599812963847534467245180371135752324243994772052974800849, 107518727900103697039567233363072715044514038134623110795593079592419182820538, 97418736045227874196027240578902601223884946694922900255381793316840346404256, 39439735236638996117922625891638207976704349512380568654653467154524292782609, 38747339521778469900851975931182591830316254933395459712688585799779521377963, 24607969106377624823079464186733784540373977905470296220705289189997241307340, 11795000642330484935687079472932785035779878368811407607367669955201320559912, 49745840903636907263169635089296148756503192643739572116361435872900245727085, 2778750400594710938921]

lemma coprime : support.Coprime (excluded table) := by
  apply ResidualSupport.coprime_of_inverse (u := inverse)
  decide +kernel

lemma coverage : (List.range 2333).all (smallOK table 1365) = true := by decide +kernel

private def validPage (bs : List (ℕ × Row)) := bs.all (fun x => rowOK table known 1365 18000 1144 support x.1)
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

lemma checked_rows : (keys table).all (rowOK table known 1365 18000 1144 support) = true :=
  ResidualBound.all_keys (t := table) checkedPages

lemma budget : ((keys table).map (weight table)).sum = 98296 := by decide +kernel

theorem divisor {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500) : ¬n.Coprime 1365 :=
  certify (by decide : Nat.Coprime 2 1365) coverage checked_rows coprime budget (by decide +kernel) ho hn hs

end Cover1365

namespace Cover1785

private def bucket0 : List (ℕ × Row) := []

private def bucket1 : List (ℕ × Row) := [(193, ⟨1, 18, [(4, ⟨[1394714501], 1, 0⟩), (6, ⟨[1208179545301], 1, 0⟩), (10, ⟨[27259], 1715997346787197, 354⟩), (12, ⟨[], 20496159531710402967268271, 588⟩), (16, ⟨[], 1313213303729485733777638349539, 700⟩)], []⟩),
  (257, ⟨1, 13, [(2, ⟨[1087], 1, 0⟩), (4, ⟨[398137391], 1, 0⟩), (6, ⟨[160174771], 62273, 111⟩), (8, ⟨[1087], 1, 0⟩), (10, ⟨[54865148032607481054509], 1, 0⟩), (12, ⟨[], 62808687065057200355608963, 599⟩)], []⟩),
  (449, ⟨1, 7, [(2, ⟨[2083], 1, 0⟩), (4, ⟨[3703062191], 1, 0⟩)], []⟩),
  (577, ⟨0, 5, [(4, ⟨[77053541], 1, 0⟩)], []⟩),
  (641, ⟨0, 5, [], []⟩),
  (769, ⟨0, 4, [], []⟩),
  (1153, ⟨0, 3, [], []⟩),
  (1217, ⟨0, 3, [(2, ⟨[1482307], 1, 0⟩)], []⟩),
  (1409, ⟨0, 2, [], []⟩),
  (1601, ⟨1, 6, [(2, ⟨[673], 1, 0⟩)], [(163, 344)]⟩),
  (2113, ⟨0, 2, [], []⟩),
  (6529, ⟨0, 4, [], [(491, 281)]⟩),
  (26881, ⟨0, 12, [(10, ⟨[], 2940326529998008443733812021851055130676633, 987⟩)], [(67, 1308)]⟩),
  (37057, ⟨0, 2, [], [(1394714501, 122)]⟩),
  (40897, ⟨0, 1, [], [(881, 79)]⟩),
  (147073, ⟨0, 3, [], [(383, 406)]⟩),
  (9170881, ⟨0, 7, [(6, ⟨[], 489297707644466946169672351971881801, 829⟩)], [(139, 1272)]⟩),
  (262209281, ⟨0, 5, [(2, ⟨[1231, 4296301150081], 1, 0⟩)], [(127, 1034)]⟩),
  (16912503169, ⟨0, 2, [], [(89, 448)]⟩),
  (52753304641, ⟨0, 1, [], [(479, 149)]⟩),
  (4296301150081, ⟨0, 1, [], [(262209281, 50)]⟩),
  (11681692691969, ⟨0, 3, [(2, ⟨[], 3688160652692260097561863, 571⟩)], [(53, 857)]⟩),
  (1651113709150307137, ⟨0, 1, [], [(1087, 389)]⟩),
  (751670559138758105956097, ⟨0, 2, [], [(31, 793)]⟩)]

private def bucket2 : List (ℕ × Row) := []

private def bucket3 : List (ℕ × Row) := [(67, ⟨1475, 34, [(4, ⟨[26881, 761], 1, 0⟩), (6, ⟨[522061], 1, 0⟩), (10, ⟨[1890149702927663], 1, 0⟩), (12, ⟨[126867415853933], 1, 0⟩), (16, ⟨[443], 2443553221327662287419, 497⟩), (18, ⟨[751410597400064602523400427092397], 1, 0⟩), (22, ⟨[], 15141765868890987213265947337790570432357, 934⟩), (24, ⟨[26881], 1, 0⟩), (28, ⟨[], 163044360967198550222223840302868050243276539, 1028⟩), (30, ⟨[], 9002315813304505767134633721874848374856778467448319, 1208⟩)], []⟩),
  (131, ⟨226, 25, [(2, ⟨[17293], 1, 0⟩), (6, ⟨[211093], 189967, 122⟩), (8, ⟨[17293], 1, 0⟩), (10, ⟨[123210869, 1453], 1, 0⟩), (12, ⟨[25061845458479893445539], 1, 0⟩), (16, ⟨[], 7579990718342723909594243943849697, 787⟩), (18, ⟨[], 227811244689105928218120525955174519, 822⟩), (20, ⟨[17293], 1, 0⟩), (22, ⟨[], 21169179259842295601898786882680246643293, 937⟩)], []⟩),
  (643, ⟨0, 5, [(4, ⟨[], 4216801, 154⟩)], []⟩),
  (1091, ⟨1, 3, [(2, ⟨[1191373], 1, 0⟩)], []⟩),
  (1283, ⟨0, 2, [], []⟩),
  (1667, ⟨0, 2, [], []⟩),
  (1987, ⟨0, 7, [(4, ⟨[], 15595887414521, 306⟩), (6, ⟨[], 5369774066233711, 365⟩)], [(647, 498)]⟩),
  (2179, ⟨0, 2, [], []⟩),
  (2243, ⟨0, 2, [], []⟩),
  (10243, ⟨0, 3, [], [(563, 223)]⟩),
  (10627, ⟨0, 3, [], [(191, 229)]⟩),
  (14083, ⟨0, 4, [], [(30941, 426)]⟩),
  (78787, ⟨0, 1, [], [(1223, 6)]⟩),
  (1482307, ⟨0, 1, [], [(1217, 7)]⟩),
  (3482179, ⟨0, 3, [], [(2053, 411)]⟩),
  (45869891, ⟨0, 2, [], [(379, 275)]⟩),
  (745603139, ⟨2, 4, [(2, ⟨[], 17933033601040531, 377⟩)], [(137, 850)]⟩),
  (17615988547, ⟨0, 3, [], [(41, 654)]⟩),
  (802198966531, ⟨0, 2, [], [(113, 336)]⟩),
  (1812169199976451, ⟨0, 1, [], [(349, 191)]⟩),
  (13627953404099290499, ⟨0, 2, [], [(139, 930)]⟩),
  (2346320474383711003267, ⟨0, 2, [], [(137, 710)]⟩)]

private def bucket4 : List (ℕ × Row) := []

private def bucket5 : List (ℕ × Row) := [(197, ⟨1, 21, [(2, ⟨[2053], 1, 0⟩), (4, ⟨[2311], 1, 0⟩), (8, ⟨[2053], 1, 0⟩), (10, ⟨[17117], 24674378796673, 311⟩), (12, ⟨[], 3434036198152417405310170981, 640⟩), (14, ⟨[2053], 1, 0⟩), (16, ⟨[9685006281551157807362016979], 1, 0⟩), (18, ⟨[], 1050918067319996757153479109431053593137, 907⟩)], [(262321, 178)]⟩),
  (389, ⟨1, 8, [(4, ⟨[126631], 1, 0⟩), (6, ⟨[148933], 1, 0⟩)], []⟩),
  (709, ⟨1, 15, [(4, ⟨[103231], 222841, 124⟩), (6, ⟨[351837221], 8407757, 161⟩), (10, ⟨[32142180034067960734115528951], 1, 0⟩), (12, ⟨[], 16157263201705316569785928208618341, 795⟩)], [(227, 792)]⟩),
  (773, ⟨1, 4, [(2, ⟨[598303], 1, 0⟩)], []⟩),
  (1093, ⟨0, 3, [], []⟩),
  (1669, ⟨0, 2, [], []⟩),
  (1733, ⟨0, 2, [], []⟩),
  (1861, ⟨0, 2, [], []⟩),
  (2053, ⟨1, 14, [(4, ⟨[2398471], 1, 0⟩), (6, ⟨[3482179], 741816004973, 276⟩), (10, ⟨[], 18508517525380638151201411, 587⟩), (12, ⟨[], 5608916637762804392160121986403692383461, 924⟩)], [(197, 1114)]⟩),
  (2309, ⟨0, 2, [], []⟩),
  (7621, ⟨0, 2, [], [(383, 143)]⟩),
  (12421, ⟨0, 5, [], [(28057, 422)]⟩),
  (148933, ⟨0, 1, [], [(389, 122)]⟩),
  (1353733, ⟨0, 1, [], [(1163, 16)]⟩),
  (43435141, ⟨0, 1, [], [(269, 129)]⟩),
  (1394714501, ⟨0, 4, [(2, ⟨[37057], 6562429921, 228⟩)], [(193, 836)]⟩),
  (15798461357509, ⟨0, 2, [], [(13, 533)]⟩),
  (120547934639675608922684101, ⟨0, 2, [], [(149, 706)]⟩)]

private def bucket6 : List (ℕ × Row) := []

private def bucket7 : List (ℕ × Row) := [(71, ⟨1841, 23, [(2, ⟨[5113], 1, 0⟩), (8, ⟨[5113], 1, 0⟩), (10, ⟨[143554218709131407], 1, 0⟩), (12, ⟨[], 16644106779792822721873, 516⟩), (16, ⟨[], 1769685071205156724258530383, 633⟩), (18, ⟨[], 2132114804102901616229953146908089, 775⟩), (22, ⟨[], 24527216503956734742426433686815072137, 869⟩)], []⟩),
  (199, ⟨1, 19, [(4, ⟨[22199431], 1, 0⟩), (6, ⟨[11552213, 883], 1, 0⟩), (10, ⟨[], 8898687692644312818091, 510⟩), (12, ⟨[], 3876366244480481751001438801, 641⟩), (16, ⟨[], 6079069502027441361285577335138558401, 855⟩), (18, ⟨[], 574551864796631755007804649281198212979, 901⟩)], [(313, 75)]⟩),
  (263, ⟨1, 13, [(4, ⟨[4802611441], 1, 0⟩), (6, ⟨[192750517], 1, 0⟩), (10, ⟨[], 3124914562747294549, 430⟩), (12, ⟨[], 162380835016318135643005373, 609⟩)], []⟩),
  (647, ⟨1, 9, [(2, ⟨[1987], 1, 0⟩), (4, ⟨[15954977651], 1, 0⟩), (6, ⟨[73467869634582697], 1, 0⟩), (8, ⟨[1987], 1, 0⟩)], [(43, 326)]⟩),
  (839, ⟨1, 4, [(2, ⟨[704761], 1, 0⟩)], []⟩),
  (967, ⟨0, 4, [], [(97, 29), (1109, 26)]⟩),
  (1031, ⟨0, 3, [], []⟩),
  (1223, ⟨0, 3, [(2, ⟨[78787], 1, 0⟩)], []⟩),
  (1543, ⟨0, 2, [], []⟩),
  (1607, ⟨0, 2, [], []⟩),
  (2311, ⟨0, 13, [(10, ⟨[], 395179798291065175284761540803051, 757⟩), (12, ⟨[], 177221339867155838428489132446956677403, 889⟩)], [(197, 992)]⟩),
  (4231, ⟨0, 2, [], [(262321, 128)]⟩),
  (45319, ⟨0, 7, [(4, ⟨[27935336611728311], 1, 0⟩)], [(11, 830)]⟩),
  (492103, ⟨1, 8, [(4, ⟨[], 58644182018092057118321, 529⟩), (6, ⟨[], 142911953984678538540659380141, 677⟩)], [(701, 1134)]⟩),
  (2398471, ⟨0, 6, [], [(2053, 863)]⟩),
  (22199431, ⟨0, 5, [], [(199, 877)]⟩),
  (123518407, ⟨0, 2, [], [(73, 363)]⟩),
  (251101831, ⟨0, 4, [], [(229, 724)]⟩),
  (713406215047, ⟨0, 1, [], [(419, 78)]⟩),
  (178250690949465223, ⟨0, 3, [], [(53, 1100)]⟩),
  (228025037356421836807, ⟨0, 1, [], [(15100497917, 377)]⟩)]

private def bucket8 : List (ℕ × Row) := []

private def bucket9 : List (ℕ × Row) := [(73, ⟨1752, 23, [(4, ⟨[28792661], 1, 0⟩), (6, ⟨[153436090543], 1, 0⟩), (10, ⟨[123518407, 3323], 461561, 131⟩), (12, ⟨[], 23220132047135956749181, 520⟩), (16, ⟨[], 4813218291433505544005977993, 643⟩), (18, ⟨[], 3514000717681733693029076371283563, 780⟩), (22, ⟨[], 99791439254898834712459730799116101807103, 953⟩)], []⟩),
  (137, ⟨245, 23, [(4, ⟨[319411], 1, 0⟩), (6, ⟨[745603139, 8933], 1, 0⟩), (10, ⟨[2346320474383711003267], 1, 0⟩), (12, ⟨[], 44038088983707871820318461, 596⟩), (18, ⟨[], 291173513911804236660449587340421782827, 894⟩), (22, ⟨[], 74274623263518725293909712384249177000468947, 1020⟩)], []⟩),
  (457, ⟨1, 7, [(4, ⟨[43713558101], 1, 0⟩), (6, ⟨[], 1590233913227, 283⟩)], []⟩),
  (521, ⟨0, 6, [(2, ⟨[283], 1, 0⟩)], []⟩),
  (1033, ⟨0, 3, [], []⟩),
  (1097, ⟨0, 3, [(2, ⟨[1204507], 1, 0⟩)], []⟩),
  (1289, ⟨0, 2, [], [(79, 4)]⟩),
  (1481, ⟨0, 2, [], []⟩),
  (1609, ⟨0, 2, [], []⟩),
  (1801, ⟨0, 2, [], []⟩),
  (1993, ⟨0, 2, [], []⟩),
  (14281, ⟨0, 4, [], [(727, 423)]⟩),
  (219721, ⟨0, 4, [], [(443, 564)]⟩),
  (1793161, ⟨0, 5, [], [(157, 757)]⟩),
  (606819449156338057, ⟨0, 2, [], [(778986167, 810)]⟩),
  (1050148826719336195721, ⟨0, 2, [], [(173, 610)]⟩)]

private def bucket10 : List (ℕ × Row) := []

private def bucket11 : List (ℕ × Row) := [(11, ⟨18805, 36, [(6, ⟨[45319], 1, 0⟩), (10, ⟨[15797, 1806113], 1, 0⟩), (12, ⟨[3158528101], 1, 0⟩), (16, ⟨[50544702849929377], 1, 0⟩), (18, ⟨[6115909044841454629], 1, 0⟩), (22, ⟨[], 108013298342006920657, 465⟩), (28, ⟨[303309617049998388989376043, 523], 1, 0⟩), (30, ⟨[], 19194342495775048050414684129181, 727⟩)], []⟩),
  (139, ⟨1, 27, [(4, ⟨[9170881], 1, 0⟩), (6, ⟨[87683177, 2857], 1, 0⟩), (10, ⟨[13627953404099290499], 1, 0⟩), (12, ⟨[6449], 8124954544332435409289, 509⟩), (16, ⟨[], 19560165178137036206087495923461281, 797⟩), (18, ⟨[], 901961697868223571689299543525526039, 836⟩), (22, ⟨[], 6133854690300195978932877329503506178292181307, 1064⟩), (24, ⟨[9170881], 1, 0⟩)], []⟩),
  (331, ⟨1, 22, [(6, ⟨[604842197, 2180921], 1, 0⟩), (10, ⟨[703207451121161180833], 1, 0⟩), (12, ⟨[], 32732118109864405795854003701, 663⟩), (16, ⟨[], 67830275161005444367425472761751089371, 879⟩), (18, ⟨[], 2281486702512879669534227181923814808490872549, 1054⟩)], [(4271, 838)]⟩),
  (523, ⟨1, 7, [(4, ⟨[], 21472771, 170⟩), (6, ⟨[], 20504128695797293, 379⟩)], [(11, 62)]⟩),
  (587, ⟨1, 5, [(2, ⟨[631], 1, 0⟩), (4, ⟨[], 10811854811, 233⟩)], []⟩),
  (907, ⟨0, 3, [], []⟩),
  (971, ⟨1, 3, [(2, ⟨[919], 1, 0⟩)], []⟩),
  (1163, ⟨0, 3, [(2, ⟨[1353733], 1, 0⟩)], []⟩),
  (1291, ⟨0, 2, [], []⟩),
  (1483, ⟨0, 2, [], []⟩),
  (1867, ⟨0, 2, [], []⟩),
  (1931, ⟨0, 2, [], []⟩),
  (2251, ⟨0, 2, [], []⟩),
  (2699, ⟨0, 5, [(4, ⟨[], 155674721861, 260⟩)], [(43, 316)]⟩),
  (3019, ⟨1, 10, [(4, ⟨[2551], 855641, 137⟩), (6, ⟨[11257], 947635978222403, 348⟩)], [(239, 852)]⟩),
  (8011, ⟨1, 10, [(6, ⟨[], 709205509254418541, 415⟩)], [(89, 1012)]⟩),
  (8971, ⟨0, 2, [], [(409, 123)]⟩),
  (735307, ⟨0, 1, [], [(857, 87)]⟩),
  (7908811, ⟨0, 4, [], [(31, 695)]⟩),
  (95483851, ⟨0, 4, [], [(233, 642)]⟩),
  (215227848907, ⟨0, 2, [], [(229, 599)]⟩),
  (99995282631947, ⟨0, 2, [], [(19, 461)]⟩)]

private def bucket12 : List (ℕ × Row) := []

private def bucket13 : List (ℕ × Row) := [(13, ⟨15623, 34, [(4, ⟨[30941], 1, 0⟩), (6, ⟨[5229043], 1, 0⟩), (10, ⟨[18041, 859], 1, 0⟩), (12, ⟨[264031], 1803647, 145⟩), (16, ⟨[15798461357509], 1, 0⟩), (18, ⟨[9468940004449], 12865927, 165⟩), (22, ⟨[], 2519545342349331183143, 497⟩), (24, ⟨[30941], 1, 0⟩), (28, ⟨[], 846041103974872866961, 486⟩), (30, ⟨[], 8170509011431363408568150369, 649⟩)], []⟩),
  (269, ⟨387, 6, [(2, ⟨[151], 1, 0⟩), (4, ⟨[43435141], 1, 0⟩)], []⟩),
  (397, ⟨0, 8, [(4, ⟨[24903325661], 1, 0⟩), (6, ⟨[], 1065704114609, 279⟩)], []⟩),
  (461, ⟨1, 7, [(2, ⟨[571], 1, 0⟩), (6, ⟨[9619414659135667], 1, 0⟩)], []⟩),
  (653, ⟨1, 5, [(4, ⟨[534027881], 1, 0⟩)], []⟩),
  (1229, ⟨0, 3, [], []⟩),
  (1549, ⟨0, 2, [], []⟩),
  (1613, ⟨0, 2, [], []⟩),
  (1741, ⟨0, 2, [], []⟩),
  (1933, ⟨0, 2, [], []⟩),
  (1997, ⟨0, 2, [], []⟩),
  (5581, ⟨0, 15, [(1, ⟨[2791], 1, 0⟩), (6, ⟨[30223862073379814571187], 1, 0⟩), (10, ⟨[], 29322301079715516700458494403797892911, 871⟩), (12, ⟨[], 6023215009534896223606007151546520223941, 925⟩)], [(53, 1375)]⟩),
  (17293, ⟨1, 12, [(4, ⟨[384481], 232611722621, 264⟩), (6, ⟨[], 26745280894946221262915443, 591⟩), (10, ⟨[], 217438200001868983714525970991485987709613, 961⟩)], [(131, 1255)]⟩),
  (19853, ⟨0, 1, [], [(311, 77)]⟩),
  (522061, ⟨0, 9, [(1, ⟨[], 261031, 125⟩)], [(67, 1359)]⟩),
  (1191373, ⟨0, 1, [], [(1091, 29)]⟩),
  (5336717, ⟨0, 6, [(2, ⟨[70671349069], 1, 0⟩), (4, ⟨[811141785630879065603160541], 1, 0⟩)], [(23, 1013)]⟩),
  (43355341, ⟨0, 2, [], [(271, 218)]⟩),
  (70671349069, ⟨0, 3, [], [(5336717, 656)]⟩),
  (81042426245204504653, ⟨0, 2, [], [(149, 821)]⟩)]

private def bucket14 : List (ℕ × Row) := []

private def bucket15 : List (ℕ × Row) := [(79, ⟨1539, 22, [(4, ⟨[39449441], 1, 0⟩), (6, ⟨[337, 2017, 1289], 1, 0⟩), (10, ⟨[1750258119644519], 1, 0⟩), (12, ⟨[], 4603776500495323586917, 503⟩), (16, ⟨[], 22632301735946234172923888087, 659⟩), (18, ⟨[], 14548564098806166089741452511749681, 794⟩)], []⟩),
  (271, ⟨2, 12, [(6, ⟨[43355341], 9170197, 161⟩), (10, ⟨[], 1047564066355114845263, 488⟩)], []⟩),
  (463, ⟨0, 7, [(4, ⟨[52274161], 1, 0⟩)], []⟩),
  (719, ⟨1, 4, [(2, ⟨[1063], 1, 0⟩)], []⟩),
  (911, ⟨1, 16, [(2, ⟨[830833], 1, 0⟩), (8, ⟨[830833], 1, 0⟩), (10, ⟨[], 5882825302415039208094793083, 645⟩), (12, ⟨[], 506685755999483649233531029001, 690⟩)], [(19, 1020)]⟩),
  (1039, ⟨0, 3, [], []⟩),
  (1103, ⟨0, 3, [], []⟩),
  (1231, ⟨1, 9, [(6, ⟨[], 1487682491, 213⟩)], [(262209281, 537)]⟩),
  (1423, ⟨0, 2, [], []⟩),
  (1487, ⟨0, 2, [], []⟩),
  (1871, ⟨0, 2, [], []⟩),
  (1999, ⟨0, 2, [], []⟩),
  (2063, ⟨0, 2, [], []⟩),
  (4751, ⟨0, 2, [], [(5113, 117)]⟩),
  (510031, ⟨0, 3, [], [(349, 326)]⟩),
  (3144079, ⟨0, 4, [], [(173, 686)]⟩),
  (55918991, ⟨0, 1, [], [(499, 130)]⟩),
  (947963087, ⟨0, 3, [(2, ⟨[], 898634015262532657, 417⟩)], [(227, 542)]⟩),
  (4338835663, ⟨0, 4, [], [(181, 990)]⟩),
  (143554218709131407, ⟨0, 2, [], [(71, 615)]⟩)]

private def bucket16 : List (ℕ × Row) := []

private def bucket17 : List (ℕ × Row) := [(337, ⟨0, 16, [(4, ⟨[12936304421], 1, 0⟩), (10, ⟨[], 16213140929946203, 376⟩), (12, ⟨[], 27240955869185977999717065859, 661⟩)], [(79, 419)]⟩),
  (401, ⟨0, 8, [(6, ⟨[], 426503616659, 270⟩)], []⟩),
  (593, ⟨1, 5, [(2, ⟨[2161], 1, 0⟩), (4, ⟨[56277101], 1, 0⟩)], []⟩),
  (977, ⟨0, 3, [], []⟩),
  (1297, ⟨0, 2, [], []⟩),
  (1361, ⟨0, 2, [], []⟩),
  (1489, ⟨0, 2, [], []⟩),
  (1553, ⟨0, 2, [], []⟩),
  (1873, ⟨0, 2, [], []⟩),
  (2129, ⟨0, 3, [(2, ⟨[4534771], 1, 0⟩)], [(23, 86)]⟩),
  (183569, ⟨2, 4, [(2, ⟨[], 2592135487, 218⟩)], [(191, 498)]⟩),
  (292561, ⟨0, 8, [(6, ⟨[], 688306226466406670842286517497, 693⟩)], [(23, 1086)]⟩),
  (628561, ⟨0, 3, [], [(93853931, 428)]⟩),
  (13080080081, ⟨1, 2, [], [(5113, 538)]⟩),
  (37226181521, ⟨0, 1, [], [(439, 230)]⟩),
  (64141071121, ⟨0, 1, [], [(503, 126)]⟩),
  (1855860368209, ⟨0, 3, [], [(37, 823)]⟩),
  (8224356155341457, ⟨0, 3, [(2, ⟨[], 54122137740931733949577, 528⟩)], [(97, 1048)]⟩),
  (52198426022458982993, ⟨0, 2, [], [(181, 750)]⟩),
  (62065212901958868055012327674641, ⟨0, 1, [], [(97, 837)]⟩)]

private def bucket18 : List (ℕ × Row) := []

private def bucket19 : List (ℕ × Row) := [(19, ⟨10078, 34, [(4, ⟨[911], 1, 0⟩), (6, ⟨[70841], 1, 0⟩), (10, ⟨[62060021], 104281, 116⟩), (12, ⟨[133338869], 1, 0⟩), (16, ⟨[99995282631947], 3044803, 150⟩), (18, ⟨[109912203092239643840221], 1, 0⟩), (22, ⟨[], 22032686660724825185699, 519⟩), (24, ⟨[911], 1, 0⟩), (28, ⟨[], 49020077085866095408697255245043, 736⟩), (30, ⟨[], 243270318891483838103593381595151809701, 892⟩)], []⟩),
  (83, ⟨888, 32, [(2, ⟨[367], 1, 0⟩), (4, ⟨[48037081], 1, 0⟩), (6, ⟨[11411291417], 1, 0⟩), (8, ⟨[367], 1, 0⟩), (10, ⟨[15991874273], 75527, 113⟩), (12, ⟨[43580447, 1249], 1987683486647, 285⟩), (14, ⟨[367], 1, 0⟩), (16, ⟨[8161], 1221859590609954454331, 490⟩), (18, ⟨[11933], 443158482123528695131558369, 619⟩), (20, ⟨[367], 1, 0⟩), (22, ⟨[], 35717776412461579780294661897628959210459, 942⟩), (24, ⟨[48037081], 1, 0⟩), (26, ⟨[367], 1, 0⟩), (28, ⟨[], 548846408341430561173644534233476209064433838750797161, 1249⟩), (30, ⟨[], 12157565617569502044775682303326101621366188794708172483, 1280⟩)], []⟩),
  (211, ⟨1, 16, [(10, ⟨[3693170746409441903], 1, 0⟩), (12, ⟨[], 59728461534428847978185603, 599⟩)], []⟩),
  (467, ⟨1, 7, [(2, ⟨[11503], 1, 0⟩), (4, ⟨[3409261], 1, 0⟩), (6, ⟨[], 23151860995733, 310⟩)], []⟩),
  (659, ⟨0, 5, [(2, ⟨[33457], 1, 0⟩), (4, ⟨[], 993821, 139⟩)], []⟩),
  (787, ⟨0, 4, [], []⟩),
  (1171, ⟨0, 3, [], []⟩),
  (1427, ⟨0, 2, [], []⟩),
  (1619, ⟨0, 2, [], []⟩),
  (1747, ⟨0, 2, [], []⟩),
  (1811, ⟨0, 2, [], []⟩),
  (2003, ⟨0, 2, [], []⟩),
  (2131, ⟨0, 2, [], []⟩),
  (4051, ⟨0, 2, [], [(797, 107)]⟩),
  (4691, ⟨0, 2, [], [(59, 61)]⟩),
  (6163, ⟨0, 5, [(4, ⟨[], 1847515585661, 285⟩)], [(39449441, 384)]⟩),
  (627091, ⟨0, 7, [(6, ⟨[], 2096940470909067558575566985954393, 774⟩)], [(107, 949)]⟩),
  (130298323, ⟨0, 2, [], [(277, 335)]⟩),
  (1214826131, ⟨2, 4, [(2, ⟨[5881], 32508283, 174⟩)], [(107, 841)]⟩),
  (2157039208787, ⟨0, 2, [], [(283, 599)]⟩),
  (9685006281551157807362016979, ⟨0, 1, [], [(197, 260)]⟩)]

private def bucket20 : List (ℕ × Row) := []

private def bucket21 : List (ℕ × Row) := [(149, ⟨1, 25, [(4, ⟨[691, 2861], 1, 0⟩), (6, ⟨[11016462577051], 1, 0⟩), (10, ⟨[81042426245204504653], 1, 0⟩), (12, ⟨[120547934639675608922684101], 1, 0⟩), (16, ⟨[59416196556663663338167408436938801], 1, 0⟩), (18, ⟨[], 642522639919381388100659831811241267, 832⟩), (22, ⟨[], 13833261925446870758906494404386428658340416933, 1072⟩), (24, ⟨[691], 1, 0⟩)], []⟩),
  (277, ⟨0, 13, [(4, ⟨[5908670381], 1, 0⟩), (6, ⟨[130298323], 119981, 118⟩), (10, ⟨[], 39837637452925553691341, 525⟩), (12, ⟨[654310030787252914425733357], 1, 0⟩)], [(4271, 91)]⟩),
  (661, ⟨0, 5, [], []⟩),
  (853, ⟨0, 4, [], []⟩),
  (1109, ⟨0, 3, [(2, ⟨[967], 1, 0⟩)], []⟩),
  (1237, ⟨0, 3, [], []⟩),
  (1301, ⟨1, 11, [(2, ⟨[1699, 997], 1, 0⟩), (6, ⟨[], 3891627558182981, 362⟩), (8, ⟨[1699], 1, 0⟩), (10, ⟨[], 93125252803846423904024227, 603⟩)], [(163, 699)]⟩),
  (1429, ⟨0, 2, [], []⟩),
  (1493, ⟨0, 2, [], []⟩),
  (1621, ⟨0, 7, [(6, ⟨[], 86036678157556057, 393⟩)], [(307, 413)]⟩),
  (1877, ⟨0, 2, [], []⟩),
  (2069, ⟨0, 2, [], []⟩),
  (3541, ⟨0, 5, [], [(59, 392)]⟩),
  (6037, ⟨0, 3, [], [(509, 265)]⟩),
  (128341, ⟨0, 5, [], [(70841, 590)]⟩),
  (211093, ⟨0, 7, [(4, ⟨[], 180511427344192836391, 471⟩)], [(131, 907)]⟩),
  (684757, ⟨0, 1, [], [(827, 96)]⟩),
  (1768661, ⟨0, 3, [(2, ⟨[], 13660102627, 235⟩)], [(433, 430)]⟩),
  (11552213, ⟨1, 4, [(2, ⟨[], 219857721169, 263⟩)], [(199, 639)]⟩),
  (28792661, ⟨0, 5, [], [(73, 916)]⟩),
  (85581973, ⟨0, 6, [(4, ⟨[], 4876817432403944598537222406951, 713⟩)], [(991, 1135)]⟩),
  (604842197, ⟨1, 4, [(2, ⟨[], 365834083876629007, 408⟩)], [(331, 875)]⟩),
  (2229158741, ⟨0, 1, [], [(607, 47)]⟩),
  (43713558101, ⟨0, 1, [], [(457, 172)]⟩),
  (145159381141, ⟨0, 1, [], [(617, 40)]⟩),
  (1208179545301, ⟨0, 3, [], [(193, 715)]⟩),
  (63371133947133537493, ⟨0, 2, [], [(7960598843, 833)]⟩)]

private def bucket22 : List (ℕ × Row) := []

private def bucket23 : List (ℕ × Row) := [(23, ⟨8005, 34, [(4, ⟨[292561], 1, 0⟩), (6, ⟨[5336717], 1, 0⟩), (10, ⟨[3937230404603], 1, 0⟩), (12, ⟨[480393499], 47691619, 178⟩), (16, ⟨[62246266355102810647], 1, 0⟩), (18, ⟨[2129], 1593054163875287385497, 493⟩), (22, ⟨[], 1597216194112486480522357, 562⟩), (24, ⟨[292561], 1, 0⟩), (28, ⟨[], 346361707161442899450733625059757, 756⟩), (30, ⟨[], 74325910099840061343679988572167405743833, 950⟩)], []⟩),
  (151, ⟨1, 30, [(6, ⟨[7960598843, 1499], 1, 0⟩), (10, ⟨[14864609], 18145704541823, 308⟩), (12, ⟨[141451988078598368963321713], 1, 0⟩), (16, ⟨[], 73538851834886948286116255722820417, 810⟩), (18, ⟨[], 551384202790942883219906855223948809, 831⟩), (22, ⟨[], 159764764739136995908858213297392839887603, 958⟩), (28, ⟨[], 10333327940128053377465393536117755205850522803739374960650929, 1418⟩)], [(59, 99), (269, 258)]⟩),
  (599, ⟨0, 5, [(4, ⟨[], 5278271, 156⟩)], []⟩),
  (727, ⟨0, 12, [(4, ⟨[14281], 19587401, 169⟩), (6, ⟨[19481464031], 1, 0⟩), (10, ⟨[], 3754474972017656226859415227, 641⟩)], [(281, 610)]⟩),
  (919, ⟨0, 4, [], [(971, 55)]⟩),
  (983, ⟨1, 3, [(2, ⟨[9391], 1, 0⟩)], []⟩),
  (1303, ⟨0, 5, [(4, ⟨[], 15326501, 167⟩)], [(359, 172)]⟩),
  (1367, ⟨0, 2, [], []⟩),
  (1559, ⟨0, 2, [], []⟩),
  (1879, ⟨0, 2, [], []⟩),
  (9431, ⟨0, 9, [(6, ⟨[], 175169362072364437, 400⟩)], [(173, 851)]⟩),
  (30103, ⟨0, 10, [(4, ⟨[5695679040941], 1, 0⟩), (6, ⟨[], 242624280173460781009, 474⟩)], [(173, 1085)]⟩),
  (208097431, ⟨0, 1, [], [(547, 27)]⟩),
  (3664405207, ⟨0, 4, [], [(43, 971)]⟩),
  (6114099671, ⟨0, 1, [], [(509, 121)]⟩),
  (1274564409623, ⟨0, 1, [], [(307, 281)]⟩),
  (62246266355102810647, ⟨0, 2, [], [(23, 651)]⟩),
  (26550464126812634441687, ⟨0, 1, [], [(239, 346)]⟩),
  (398341412240537151131351, ⟨0, 1, [], [(229, 348)]⟩)]

private def bucket24 : List (ℕ × Row) := []

private def bucket25 : List (ℕ × Row) := [(89, ⟨1234, 22, [(2, ⟨[8011], 1, 0⟩), (4, ⟨[701, 691], 1, 0⟩), (6, ⟨[502628805631], 1, 0⟩), (8, ⟨[8011], 1, 0⟩), (10, ⟨[16912503169], 2530067, 148⟩), (12, ⟨[29785404613009501], 1, 0⟩), (14, ⟨[8011], 1, 0⟩), (16, ⟨[], 38319879329876787695150038009, 664⟩), (18, ⟨[], 124144491546329200451312931487339291, 816⟩), (20, ⟨[8011], 1, 0⟩)], []⟩),
  (281, ⟨1, 12, [(2, ⟨[727], 1, 0⟩), (8, ⟨[727], 1, 0⟩), (10, ⟨[], 3080431016586387089431411, 569⟩)], []⟩),
  (409, ⟨1, 8, [(4, ⟨[8971], 44041, 107⟩), (6, ⟨[], 48063373, 178⟩)], []⟩),
  (601, ⟨0, 5, [], []⟩),
  (857, ⟨0, 4, [(2, ⟨[735307], 1, 0⟩)], []⟩),
  (1049, ⟨0, 3, [(2, ⟨[439], 1, 0⟩)], []⟩),
  (1433, ⟨0, 2, [], []⟩),
  (1753, ⟨0, 2, [], []⟩),
  (2137, ⟨0, 2, [], []⟩),
  (2393, ⟨0, 2, [], [(48037081, 25)]⟩),
  (3673, ⟨0, 1, [], [(1151, 18)]⟩),
  (5209, ⟨0, 2, [], [(433, 75)]⟩),
  (28057, ⟨1, 10, [(4, ⟨[12421], 26383494491, 242⟩)], [(167, 1130)]⟩),
  (552793, ⟨0, 1, [], [(743, 127)]⟩),
  (48037081, ⟨0, 7, [(1, ⟨[2393], 1, 0⟩)], [(83, 1428)]⟩),
  (11411291417, ⟨1, 5, [(2, ⟨[156841], 86123299, 184⟩), (4, ⟨[], 37597818199417207659191916514063308391, 873⟩)], [(83, 1326)]⟩),
  (100648118041, ⟨0, 1, [], [(563, 77)]⟩),
  (32147832919817717593, ⟨0, 1, [], [(1783, 493)]⟩),
  (62779574892815645663533519513, ⟨0, 1, [], [(251, 270)]⟩)]

private def bucket26 : List (ℕ × Row) := []

private def bucket27 : List (ℕ × Row) := [(283, ⟨1, 16, [(4, ⟨[5064511], 1, 0⟩), (6, ⟨[2157039208787], 1, 0⟩), (10, ⟨[], 554545101166212048751, 482⟩), (12, ⟨[], 128034808568577646348913, 537⟩)], [(521, 255)]⟩),
  (347, ⟨1, 9, [(4, ⟨[46753151], 1, 0⟩), (6, ⟨[44236319], 39577763, 176⟩)], []⟩),
  (859, ⟨1, 6, [(4, ⟨[], 4772771, 155⟩)], [(13, 225)]⟩),
  (1051, ⟨0, 3, [], []⟩),
  (1307, ⟨0, 2, [], []⟩),
  (1499, ⟨0, 2, [], [(151, 30)]⟩),
  (1627, ⟨0, 2, [], []⟩),
  (2011, ⟨0, 2, [], []⟩),
  (2203, ⟨0, 2, [], []⟩),
  (2267, ⟨0, 2, [], []⟩),
  (3931, ⟨0, 3, [], [(617, 189)]⟩),
  (1204507, ⟨0, 1, [], [(1097, 28)]⟩),
  (5076443, ⟨0, 3, [(2, ⟨[], 25770278608693, 311⟩)], [(223, 359)]⟩),
  (480393499, ⟨0, 3, [], [(23, 618)]⟩),
  (11016462577051, ⟨0, 4, [], [(149, 1052)]⟩)]

private def bucket28 : List (ℕ × Row) := []

private def bucket29 : List (ℕ × Row) := [(29, ⟨7213, 2, [], []⟩),
  (157, ⟨338, 17, [(4, ⟨[1793161], 1, 0⟩), (6, ⟨[1205476469], 1, 0⟩), (10, ⟨[], 321910472390668481, 407⟩), (12, ⟨[], 17363110560953191417787977, 586⟩), (16, ⟨[], 137141688616858069571325203831551601, 817⟩)], []⟩),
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
  (11933, ⟨0, 2, [], [(83, 94)]⟩),
  (17117, ⟨0, 3, [], [(197, 314)]⟩),
  (30941, ⟨1, 8, [(2, ⟨[14083, 433], 1, 0⟩)], [(13, 888)]⟩),
  (233437, ⟨1, 7, [(4, ⟨[4113721], 3421080901991, 291⟩)], [(367, 920)]⟩),
  (24903325661, ⟨0, 1, [], [(397, 248)]⟩),
  (96427561501, ⟨0, 1, [], [(557, 81)]⟩),
  (251059142817757, ⟨0, 2, [], [(251, 653)]⟩),
  (29785404613009501, ⟨0, 2, [], [(89, 494)]⟩),
  (109912203092239643840221, ⟨0, 1, [], [(19, 544)]⟩),
  (811141785630879065603160541, ⟨0, 1, [], [(5336717, 298)]⟩)]

private def bucket30 : List (ℕ × Row) := []

private def bucket31 : List (ℕ × Row) := [(31, ⟨5386, 36, [(6, ⟨[917087137], 1, 0⟩), (10, ⟨[150332843], 1, 0⟩), (12, ⟨[7908811], 102912841123, 256⟩), (16, ⟨[751670559138758105956097], 1, 0⟩), (18, ⟨[571], 88770666332610762169, 463⟩), (22, ⟨[], 667110388134976008804624141476513, 763⟩), (28, ⟨[], 157239352376340524231485994405813969, 818⟩), (30, ⟨[], 568972471024107865287021434301977158534824481, 1040⟩)], []⟩),
  (223, ⟨1, 15, [(4, ⟨[30431], 1, 0⟩), (6, ⟨[5076443, 1709], 1, 0⟩), (10, ⟨[1676483623], 379721, 129⟩), (12, ⟨[], 192301713437249830660141039, 611⟩)], []⟩),
  (479, ⟨1, 7, [(2, ⟨[5347], 1, 0⟩), (4, ⟨[52753304641], 1, 0⟩), (6, ⟨[], 814027235869, 276⟩)], []⟩),
  (607, ⟨0, 5, [(4, ⟨[2229158741], 1, 0⟩)], []⟩),
  (863, ⟨0, 4, [], []⟩),
  (991, ⟨2, 24, [(6, ⟨[85581973], 11078936989, 233⟩), (10, ⟨[3614552054510785497940517237], 1, 0⟩), (12, ⟨[76245442970561142995885817173227], 1, 0⟩), (16, ⟨[], 447252277644063885250270822477529928428173, 968⟩), (18, ⟨[], 4453801665849590448512230498737182143291673202554399, 1201⟩), (22, ⟨[], 4463475802162202365730165345008683689093228430965524623320729, 1410⟩)], [(113, 1637)]⟩),
  (1439, ⟨0, 2, [], []⟩),
  (1567, ⟨0, 2, [], []⟩),
  (1759, ⟨0, 2, [], []⟩),
  (1823, ⟨0, 2, [], []⟩),
  (1951, ⟨0, 9, [(6, ⟨[], 4765137847, 225⟩)], [(113, 643)]⟩),
  (2143, ⟨0, 2, [], []⟩),
  (2207, ⟨0, 2, [], []⟩),
  (4831, ⟨0, 6, [], [(37140797, 478)]⟩),
  (5023, ⟨0, 2, [], [(953, 60)]⟩),
  (30431, ⟨0, 6, [], [(223, 684)]⟩),
  (264031, ⟨0, 4, [], [(13, 506)]⟩),
  (598303, ⟨0, 1, [], [(773, 115)]⟩),
  (43580447, ⟨1, 4, [(2, ⟨[], 28347095586571, 312⟩)], [(83, 719)]⟩),
  (44236319, ⟨0, 1, [], [(347, 18)]⟩),
  (19481464031, ⟨0, 2, [], [(727, 440)]⟩),
  (13625956967612438879, ⟨0, 1, [], [(241, 231)]⟩),
  (434995922491317607327, ⟨0, 1, [], [(465900166691, 112)]⟩)]

private def bucket32 : List (ℕ × Row) := []

private def bucket33 : List (ℕ × Row) := [(97, ⟨473, 32, [(4, ⟨[262321], 1, 0⟩), (6, ⟨[20241187, 967], 1, 0⟩), (10, ⟨[837197335075000483], 1, 0⟩), (12, ⟨[8224356155341457], 1, 0⟩), (16, ⟨[62065212901958868055012327674641], 1, 0⟩), (18, ⟨[], 27246376531261652103280501613899, 730⟩), (22, ⟨[], 1099969889942338651814361473424613507172281, 977⟩), (24, ⟨[262321], 1, 0⟩), (28, ⟨[], 43063473855579661053230277441618438645892773629932925021, 1293⟩), (30, ⟨[], 405184225507149030849843680448187889219205107084038891522687, 1386⟩)], []⟩),
  (353, ⟨1, 9, [(2, ⟨[6577], 1, 0⟩), (4, ⟨[3706621], 1, 0⟩), (6, ⟨[1940350890330343], 1, 0⟩), (8, ⟨[6577], 1, 0⟩)], []⟩),
  (673, ⟨1, 9, [(4, ⟨[421], 192811, 122⟩)], [(1601, 303)]⟩),
  (929, ⟨0, 3, [(2, ⟨[5503], 1, 0⟩)], []⟩),
  (1249, ⟨0, 3, [], [(83, 15)]⟩),
  (1697, ⟨0, 2, [], []⟩),
  (1889, ⟨0, 2, [], []⟩),
  (2017, ⟨1, 6, [(4, ⟨[], 617341, 134⟩)], [(79, 383)]⟩),
  (2081, ⟨0, 2, [], []⟩),
  (2273, ⟨0, 2, [], []⟩),
  (8161, ⟨0, 4, [], [(83, 326)]⟩),
  (13537, ⟨0, 4, [], [(419, 357)]⟩),
  (30241, ⟨0, 4, [], [(10303, 455)]⟩),
  (384481, ⟨0, 4, [], [(17293, 552)]⟩),
  (1806113, ⟨0, 2, [], [(11, 314)]⟩),
  (2961121, ⟨0, 3, [], [(317, 391)]⟩),
  (14864609, ⟨0, 5, [(4, ⟨[], 38412134293819317956818211, 594⟩)], [(151, 850)]⟩),
  (39449441, ⟨1, 5, [(2, ⟨[6163], 140521, 119⟩)], [(79, 907)]⟩),
  (917087137, ⟨0, 5, [(4, ⟨[], 707363113097541065394066657400343621, 833⟩)], [(31, 1189)]⟩),
  (3276517921, ⟨0, 3, [], [(239, 726)]⟩),
  (15991874273, ⟨0, 4, [], [(83, 1009)]⟩),
  (9468940004449, ⟨0, 1, [], [(13, 308)]⟩),
  (50544702849929377, ⟨0, 2, [], [(11, 554)]⟩),
  (703207451121161180833, ⟨0, 2, [], [(331, 797)]⟩),
  (298001434996696772340986314384801, ⟨0, 1, [], [(107, 301)]⟩)]

private def bucket34 : List (ℕ × Row) := []

private def bucket35 : List (ℕ × Row) := [(163, ⟨1, 22, [(4, ⟨[1301, 1601], 1, 0⟩), (6, ⟨[18871143464293], 1, 0⟩), (10, ⟨[579189657172292026411], 1, 0⟩), (12, ⟨[], 353935270032444417543418921, 617⟩), (16, ⟨[], 1045385229073696091726753742628399, 767⟩), (18, ⟨[], 6638186796150908519200060724906649994573, 926⟩)], []⟩),
  (227, ⟨0, 15, [(2, ⟨[709], 1, 0⟩), (4, ⟨[2666986681], 1, 0⟩), (6, ⟨[947963087], 1, 0⟩), (8, ⟨[709], 1, 0⟩), (10, ⟨[], 61879224489115597301, 460⟩), (12, ⟨[], 63305062436853931201, 460⟩), (14, ⟨[709], 1, 0⟩)], []⟩),
  (419, ⟨1, 8, [(2, ⟨[13537], 1, 0⟩), (4, ⟨[996625831], 1, 0⟩), (6, ⟨[713406215047], 1, 0⟩)], []⟩),
  (547, ⟨0, 6, [(4, ⟨[431, 208097431], 1, 0⟩)], []⟩),
  (739, ⟨0, 4, [], []⟩),
  (1123, ⟨0, 3, [], []⟩),
  (1187, ⟨0, 3, [], []⟩),
  (1571, ⟨0, 2, [], []⟩),
  (1699, ⟨0, 6, [(4, ⟨[], 18486413651, 238⟩)], [(1301, 382)]⟩),
  (2083, ⟨0, 5, [(4, ⟨[28070044711], 1, 0⟩)], [(449, 322)]⟩),
  (2531, ⟨0, 4, [], [(107, 275)]⟩),
  (5347, ⟨0, 4, [], [(479, 292)]⟩),
  (20241187, ⟨1, 7, [(4, ⟨[], 1120844070837654791899961, 559⟩)], [(97, 1336)]⟩),
  (52379047267, ⟨0, 3, [], [(61, 783)]⟩),
  (465900166691, ⟨0, 3, [(2, ⟨[434995922491317607327], 1, 0⟩)], [(179, 732)]⟩),
  (555085255645420259, ⟨0, 3, [], [(113, 1200)]⟩),
  (837197335075000483, ⟨0, 3, [], [(97, 1153)]⟩),
  (25061845458479893445539, ⟨0, 2, [], [(131, 692)]⟩)]

private def bucket36 : List (ℕ × Row) := []

private def bucket37 : List (ℕ × Row) := [(37, ⟨4454, 30, [(4, ⟨[4271], 1, 0⟩), (6, ⟨[37140797], 1, 0⟩), (10, ⟨[1855860368209], 1, 0⟩), (12, ⟨[6765811783780036261], 1, 0⟩), (16, ⟨[613], 20685514809952653407837, 518⟩), (18, ⟨[], 17359221971967836881896586927, 656⟩), (22, ⟨[], 692212272557557726349195515994581, 763⟩), (24, ⟨[4271], 1, 0⟩), (28, ⟨[], 358254435586854489522308696526647569025677, 966⟩)], []⟩),
  (101, ⟨831, 24, [(2, ⟨[10303], 1, 0⟩), (6, ⟨[15100497917], 1, 0⟩), (8, ⟨[10303], 1, 0⟩), (10, ⟨[2585122674619], 1876403, 145⟩), (12, ⟨[2891083442729], 60919, 111⟩), (16, ⟨[], 495524866683236613273561451103, 690⟩), (18, ⟨[], 170902383709652215219813338051451, 749⟩), (20, ⟨[10303], 1, 0⟩), (22, ⟨[], 2674814932656234398364682705905741356866709, 986⟩)], []⟩),
  (229, ⟨1, 16, [(4, ⟨[251101831], 1, 0⟩), (6, ⟨[215227848907], 1, 0⟩), (10, ⟨[398341412240537151131351], 1, 0⟩), (12, ⟨[], 20889421999306008742479178021, 658⟩)], [(53, 66)]⟩),
  (293, ⟨2, 11, [(2, ⟨[86143], 1, 0⟩), (4, ⟨[17911], 412891, 130⟩), (6, ⟨[2197609], 6718489, 158⟩), (8, ⟨[86143], 1, 0⟩), (10, ⟨[210988204328838971959], 1, 0⟩)], []⟩),
  (421, ⟨0, 10, [], [(673, 189)]⟩),
  (613, ⟨0, 6, [(4, ⟨[53551], 1, 0⟩)], [(37, 54)]⟩),
  (677, ⟨0, 5, [(2, ⟨[459007], 1, 0⟩), (4, ⟨[], 193811, 122⟩)], []⟩),
  (997, ⟨1, 7, [(4, ⟨[], 461955121, 201⟩), (6, ⟨[], 983120539989861547, 418⟩)], [(1301, 312)]⟩),
  (1061, ⟨0, 3, [], []⟩),
  (1381, ⟨0, 2, [], []⟩),
  (1637, ⟨0, 2, [], []⟩),
  (2213, ⟨0, 2, [], []⟩),
  (8933, ⟨0, 2, [], [(137, 87)]⟩),
  (19301, ⟨0, 9, [(6, ⟨[], 1782803049176515245950183, 563⟩)], [(167, 1011)]⟩),
  (77053541, ⟨0, 1, [], [(577, 67)]⟩),
  (351837221, ⟨0, 3, [(2, ⟨[], 1135682848007707, 350⟩)], [(709, 470)]⟩),
  (1445413861, ⟨0, 5, [], [(1723, 977)]⟩),
  (3158528101, ⟨0, 3, [], [(11, 664)]⟩),
  (11488911589, ⟨0, 2, [], [(233, 516)]⟩),
  (12936304421, ⟨0, 3, [(2, ⟨[], 167347972085720449663, 470⟩)], [(337, 768)]⟩),
  (18871143464293, ⟨0, 3, [], [(163, 926)]⟩),
  (6115909044841454629, ⟨0, 1, [], [(11, 498)]⟩),
  (6765811783780036261, ⟨0, 2, [], [(37, 740)]⟩)]

private def bucket38 : List (ℕ × Row) := []

private def bucket39 : List (ℕ × Row) := [(103, ⟨282, 33, [(4, ⟨[10332211], 1, 0⟩), (6, ⟨[585604027], 1, 0⟩), (10, ⟨[24837228904511], 1, 0⟩), (12, ⟨[313], 4599804903375193615897, 503⟩), (18, ⟨[], 1719123581448138027562643544243028633, 842⟩), (22, ⟨[], 382096079363662483730835826588152283, 827⟩), (24, ⟨[10332211], 1, 0⟩), (28, ⟨[], 1493658648664006489393998788649990081056477, 980⟩), (30, ⟨[], 2451059162083676616472308112358774921203735525684331027359273, 1404⟩)], []⟩),
  (167, ⟨1, 22, [(2, ⟨[28057], 1, 0⟩), (4, ⟨[19301], 1, 0⟩), (6, ⟨[31130721917, 701], 1, 0⟩), (8, ⟨[28057], 1, 0⟩), (10, ⟨[1940599], 1, 0⟩), (12, ⟨[], 473375783427855652553947921, 620⟩), (14, ⟨[28057], 1, 0⟩), (16, ⟨[], 67575223230561311592283823, 600⟩), (18, ⟨[], 10268449314768133715916636356439123166297, 930⟩), (20, ⟨[28057], 1, 0⟩)], []⟩),
  (359, ⟨1, 9, [(4, ⟨[16656709681], 1, 0⟩), (6, ⟨[1303], 1, 0⟩)], []⟩),
  (487, ⟨1, 6, [(4, ⟨[2573621], 1, 0⟩)], []⟩),
  (743, ⟨1, 4, [(2, ⟨[552793], 1, 0⟩)], []⟩),
  (1063, ⟨0, 5, [(4, ⟨[], 989955251, 209⟩)], [(719, 137)]⟩),
  (1319, ⟨0, 2, [], []⟩),
  (1447, ⟨0, 2, [], []⟩),
  (1511, ⟨0, 2, [], []⟩),
  (1831, ⟨0, 2, [], []⟩),
  (2087, ⟨0, 2, [], []⟩),
  (2791, ⟨0, 3, [], [(5581, 114)]⟩),
  (126631, ⟨0, 2, [], [(389, 259)]⟩),
  (1395943, ⟨0, 1, [], [(1181, 13)]⟩),
  (996625831, ⟨0, 1, [], [(419, 218)]⟩),
  (1676483623, ⟨0, 1, [], [(223, 180)]⟩),
  (28070044711, ⟨0, 1, [], [(2083, 69)]⟩),
  (1750258119644519, ⟨0, 2, [], [(79, 605)]⟩),
  (1940350890330343, ⟨0, 1, [], [(353, 183)]⟩),
  (47834644354838156839, ⟨0, 2, [], [(127, 699)]⟩),
  (362759437743508955104646759, ⟨0, 1, [], [(61, 309)]⟩)]

private def bucket40 : List (ℕ × Row) := []

private def bucket41 : List (ℕ × Row) := [(41, ⟨3845, 30, [(2, ⟨[1723], 1, 0⟩), (6, ⟨[113229229], 1, 0⟩), (8, ⟨[1723], 1, 0⟩), (10, ⟨[4499415031], 132947, 119⟩), (12, ⟨[17615988547], 110969, 117⟩), (16, ⟨[], 65353006687519380705093457, 600⟩), (18, ⟨[], 8759939737000245511941799, 580⟩), (20, ⟨[1723], 1, 0⟩), (22, ⟨[], 10919610054116823386575609431067, 721⟩), (26, ⟨[1723], 1, 0⟩), (28, ⟨[], 71613420061852753096102806653829320929859, 950⟩)], []⟩),
  (233, ⟨1, 15, [(4, ⟨[95483851], 1, 0⟩), (6, ⟨[11488911589], 1, 0⟩), (10, ⟨[], 20592037022359530080981, 518⟩), (12, ⟨[], 8906195099362022915492443, 580⟩)], []⟩),
  (617, ⟨1, 5, [(2, ⟨[3931], 1, 0⟩), (4, ⟨[145159381141], 1, 0⟩)], []⟩),
  (809, ⟨0, 4, [], []⟩),
  (937, ⟨0, 6, [(4, ⟨[], 91525691, 185⟩)], [(1259, 181)]⟩),
  (1129, ⟨0, 3, [], []⟩),
  (1193, ⟨0, 3, [(2, ⟨[1424443], 1, 0⟩)], []⟩),
  (1321, ⟨0, 2, [], []⟩),
  (2089, ⟨0, 2, [], []⟩),
  (2153, ⟨0, 2, [], []⟩),
  (2281, ⟨0, 2, [], []⟩),
  (2857, ⟨0, 7, [(4, ⟨[], 66648901959701, 321⟩)], [(139, 539)]⟩),
  (156841, ⟨0, 5, [], [(11411291417, 607)]⟩),
  (2197609, ⟨0, 1, [], [(293, 158)]⟩),
  (3500201, ⟨0, 8, [(2, ⟨[28411, 238639], 1, 0⟩), (6, ⟨[], 1838899655129319885229541111772954904207, 913⟩)], [(43, 1389)]⟩),
  (87683177, ⟨1, 3, [(2, ⟨[], 309804289, 197⟩)], [(139, 620)]⟩),
  (201261481, ⟨0, 4, [], [(691, 847)]⟩),
  (534027881, ⟨0, 1, [], [(653, 19)]⟩),
  (2891083442729, ⟨0, 2, [], [(101, 487)]⟩),
  (73467869634582697, ⟨0, 1, [], [(647, 199)]⟩)]

private def bucket42 : List (ℕ × Row) := []

private def bucket43 : List (ℕ × Row) := [(43, ⟨3328, 36, [(4, ⟨[3500201], 1, 0⟩), (10, ⟨[3664405207], 6038099, 157⟩), (12, ⟨[40911050578149780601], 1, 0⟩), (16, ⟨[647], 216177342546567307679383, 542⟩), (18, ⟨[2699], 99175288689375807257, 464⟩), (22, ⟨[], 884148445987561332939645066201750893, 835⟩), (24, ⟨[3500201], 1, 0⟩), (28, ⟨[], 1017855896372638698662525606765955653113, 907⟩), (30, ⟨[], 1461890523671284075011765886003354761707899297, 1050⟩)], []⟩),
  (107, ⟨787, 22, [(4, ⟨[627091], 1, 0⟩), (6, ⟨[1214826131], 1, 0⟩), (10, ⟨[2531], 1170978015274541, 350⟩), (12, ⟨[], 17354493736051281660371, 517⟩), (16, ⟨[298001434996696772340986314384801], 1, 0⟩), (18, ⟨[], 1458367844971174212254357, 561⟩)], []⟩),
  (491, ⟨0, 6, [(2, ⟨[6529], 1, 0⟩)], []⟩),
  (619, ⟨0, 5, [(4, ⟨[], 212561, 123⟩)], []⟩),
  (683, ⟨0, 5, [(4, ⟨[], 189340631, 192⟩)], []⟩),
  (811, ⟨0, 5, [], [(941, 63)]⟩),
  (1259, ⟨1, 5, [(2, ⟨[937], 1, 0⟩), (4, ⟨[], 64012601, 181⟩)], [(113, 181)]⟩),
  (1451, ⟨0, 2, [], []⟩),
  (1579, ⟨0, 2, [], []⟩),
  (2027, ⟨0, 2, [], []⟩),
  (579883, ⟨0, 2, [], [(761, 267)]⟩),
  (93853931, ⟨0, 5, [(2, ⟨[628561], 1, 0⟩)], [(179, 851)]⟩),
  (150332843, ⟨1, 5, [(2, ⟨[840241], 127473943, 188⟩), (4, ⟨[], 510758361936547368035080662373801, 760⟩)], [(31, 1030)]⟩),
  (13739597803, ⟨0, 1, [], [(317, 258)]⟩),
  (4242586390571, ⟨0, 2, [], [(61, 593)]⟩),
  (32528030679467, ⟨0, 3, [(2, ⟨[], 1058072779884378909726083557, 628⟩)], [(313, 867)]⟩),
  (61852291453291, ⟨0, 1, [], [(5107, 183)]⟩),
  (579189657172292026411, ⟨0, 2, [], [(163, 691)]⟩),
  (303309617049998388989376043, ⟨0, 1, [], [(11, 160)]⟩),
  (607127818287731321660577427051, ⟨0, 1, [], [(61, 214)]⟩),
  (76245442970561142995885817173227, ⟨0, 2, [], [(991, 891)]⟩)]

private def bucket44 : List (ℕ × Row) := []

private def bucket45 : List (ℕ × Row) := [(109, ⟨698, 23, [(4, ⟨[24061], 1, 0⟩), (6, ⟨[53306107], 1, 0⟩), (10, ⟨[9967], 23971944503021153, 380⟩), (12, ⟨[], 2838707974206810175409941, 568⟩), (16, ⟨[400706797255068758036954693985521], 1, 0⟩), (18, ⟨[1787], 1, 0⟩), (22, ⟨[], 17292468164115937822775139251397028589, 865⟩)], []⟩),
  (173, ⟨1, 21, [(2, ⟨[30103], 1, 0⟩), (4, ⟨[9431], 95531, 115⟩), (6, ⟨[3144079], 8576317, 161⟩), (8, ⟨[30103], 1, 0⟩), (10, ⟨[1050148826719336195721], 1, 0⟩), (12, ⟨[], 4604380875173944579871833, 573⟩), (14, ⟨[30103], 1, 0⟩), (16, ⟨[], 576601210794774030777521445754267, 761⟩), (18, ⟨[], 12135078677104344006949726606153368979, 862⟩), (20, ⟨[30103], 1, 0⟩)], []⟩),
  (557, ⟨1, 6, [(4, ⟨[96427561501], 1, 0⟩)], []⟩),
  (877, ⟨0, 4, [], []⟩),
  (941, ⟨0, 3, [(2, ⟨[811], 1, 0⟩)], []⟩),
  (1069, ⟨0, 3, [], []⟩),
  (1453, ⟨0, 3, [], [(131, 63)]⟩),
  (1709, ⟨1, 4, [(2, ⟨[], 2922391, 150⟩)], [(223, 201)]⟩),
  (1901, ⟨0, 2, [], []⟩),
  (2029, ⟨0, 2, [], []⟩),
  (2221, ⟨0, 2, [], []⟩),
  (2861, ⟨0, 4, [(2, ⟨[], 430957, 131⟩)], [(149, 242)]⟩),
  (4013, ⟨1, 5, [(4, ⟨[23582627392631], 1, 0⟩)], [(53, 428)]⟩),
  (19501, ⟨0, 3, [], [(503, 270)]⟩),
  (60589, ⟨0, 1, [], [(887, 78)]⟩),
  (3409261, ⟨0, 1, [], [(467, 162)]⟩),
  (56277101, ⟨0, 1, [], [(593, 56)]⟩),
  (113229229, ⟨0, 5, [(4, ⟨[], 14943128090790341631100983283831, 724⟩)], [(41, 1029)]⟩),
  (217869037, ⟨0, 2, [], [(443, 248)]⟩),
  (5908670381, ⟨0, 3, [(2, ⟨[], 456651611803531, 340⟩)], [(277, 583)]⟩),
  (19408913261, ⟨0, 2, [], [(373, 284)]⟩),
  (5695679040941, ⟨0, 2, [], [(30103, 616)]⟩),
  (126867415853933, ⟨0, 3, [(2, ⟨[], 98744424573342927503113021, 604⟩)], [(67, 1068)]⟩),
  (54865148032607481054509, ⟨0, 1, [], [(257, 169)]⟩),
  (654310030787252914425733357, ⟨0, 1, [], [(277, 64)]⟩),
  (751410597400064602523400427092397, ⟨0, 1, [], [(67, 776)]⟩)]

private def bucket46 : List (ℕ × Row) := []

private def bucket47 : List (ℕ × Row) := [(47, ⟨4379, 2, [], []⟩),
  (239, ⟨0, 16, [(2, ⟨[3019], 1, 0⟩), (4, ⟨[3276517921], 1, 0⟩), (8, ⟨[3019], 1, 0⟩), (10, ⟨[26550464126812634441687], 1, 0⟩), (12, ⟨[], 1505656684590852648797983, 562⟩), (14, ⟨[3019], 1, 0⟩)], [(367, 107)]⟩),
  (367, ⟨2, 31, [(4, ⟨[5885051], 1, 0⟩), (6, ⟨[233437, 92882357], 1, 0⟩), (10, ⟨[1783], 24928392738061853664119, 520⟩), (12, ⟨[112954068984392784784168156157], 1, 0⟩), (16, ⟨[239], 454406051013462760838522105594576896399, 898⟩), (18, ⟨[], 14627635688583596304904549227422284256181294097, 1073⟩), (22, ⟨[], 265361792655217113569180781344050306870668083763495831857, 1312⟩), (24, ⟨[5885051], 1, 0⟩), (28, ⟨[], 131492134527525779887434804052965417280162531909825653333340702499851, 1584⟩), (30, ⟨[], 127863386520469286050296750921165585890430098572539918150756136031275240019, 1723⟩)], [(83, 1530)]⟩),
  (431, ⟨1, 8, [(6, ⟨[], 238267, 125⟩)], [(547, 63)]⟩),
  (751, ⟨0, 5, [], [(569, 73)]⟩),
  (1327, ⟨0, 2, [], []⟩),
  (1583, ⟨0, 2, [], []⟩),
  (2287, ⟨0, 2, [], []⟩),
  (4271, ⟨0, 12, [(2, ⟨[331, 277], 1, 0⟩), (8, ⟨[331], 1, 0⟩), (10, ⟨[], 1580041359719490877472554303, 632⟩)], [(37, 1073)]⟩),
  (9391, ⟨0, 1, [], [(983, 52)]⟩),
  (9967, ⟨0, 3, [], [(109, 296)]⟩),
  (11503, ⟨0, 3, [], [(467, 303)]⟩),
  (53551, ⟨0, 1, [], [(613, 97)]⟩),
  (238639, ⟨0, 3, [], [(3500201, 339)]⟩),
  (398137391, ⟨0, 3, [(2, ⟨[], 601479790507, 273⟩)], [(257, 554)]⟩),
  (3703062191, ⟨0, 1, [], [(449, 181)]⟩),
  (153436090543, ⟨0, 3, [], [(73, 817)]⟩),
  (1890149702927663, ⟨0, 3, [], [(67, 1165)]⟩),
  (1990436931425263, ⟨0, 1, [], [(31130721917, 67)]⟩),
  (3693170746409441903, ⟨0, 1, [], [(211, 369)]⟩)]

private def bucket48 : List (ℕ × Row) := []

private def bucket49 : List (ℕ × Row) := [(113, ⟨102, 32, [(2, ⟨[991], 1, 0⟩), (4, ⟨[59581, 251], 1, 0⟩), (8, ⟨[991], 1, 0⟩), (10, ⟨[555085255645420259], 1, 0⟩), (12, ⟨[1951, 802198966531], 68147, 112⟩), (14, ⟨[991], 1, 0⟩), (16, ⟨[1259], 566356365970842946503877118579, 691⟩), (18, ⟨[], 9104841786285852222140180721263281123, 859⟩), (22, ⟨[], 1484520425576434196455942238665054573307722183, 1050⟩), (24, ⟨[59581], 1, 0⟩), (26, ⟨[991], 1, 0⟩), (28, ⟨[], 3090699901812715724400209560241181333420642869189106280381, 1336⟩), (30, ⟨[], 126897578926837836285743652330288245808515076516642116058473, 1374⟩)], []⟩),
  (241, ⟨1, 14, [(6, ⟨[3117376319], 63113, 111⟩), (10, ⟨[13625956967612438879], 1, 0⟩), (12, ⟨[], 1698257678577380445298567, 563⟩)], []⟩),
  (433, ⟨1, 11, [(4, ⟨[1768661], 1, 0⟩), (6, ⟨[5209], 1706822489, 214⟩), (10, ⟨[], 245207152504994694307129, 543⟩)], [(30941, 230)]⟩),
  (881, ⟨1, 4, [(2, ⟨[40897], 1, 0⟩)], []⟩),
  (1009, ⟨0, 3, [], []⟩),
  (1201, ⟨0, 3, [], []⟩),
  (1777, ⟨0, 2, [], []⟩),
  (2161, ⟨0, 4, [], [(593, 203)]⟩),
  (6449, ⟨0, 4, [], [(139, 307)]⟩),
  (6577, ⟨0, 5, [(4, ⟨[], 2491939348331, 288⟩)], [(353, 454)]⟩),
  (33457, ⟨0, 2, [], [(659, 166)]⟩),
  (262321, ⟨1, 11, [(1, ⟨[4231], 1, 0⟩), (6, ⟨[197], 2676575366958813839, 428⟩), (10, ⟨[], 920352797740949236348338921720525914292584563211, 1115⟩)], [(97, 1470)]⟩),
  (830833, ⟨0, 7, [(4, ⟨[], 1397336797170807890641, 491⟩), (6, ⟨[], 328914448003502041859441764822572343, 825⟩)], [(911, 1090)]⟩),
  (840241, ⟨0, 3, [], [(150332843, 407)]⟩),
  (52274161, ⟨0, 1, [], [(463, 166)]⟩),
  (4802611441, ⟨0, 3, [], [(263, 534)]⟩),
  (16656709681, ⟨0, 2, [], [(359, 308)]⟩),
  (141451988078598368963321713, ⟨0, 2, [], [(151, 1042)]⟩),
  (400706797255068758036954693985521, ⟨0, 1, [], [(109, 352)]⟩),
  (59416196556663663338167408436938801, ⟨0, 1, [], [(149, 475)]⟩)]

private def bucket50 : List (ℕ × Row) := []

private def bucket51 : List (ℕ × Row) := [(179, ⟨74, 19, [(4, ⟨[93853931], 1, 0⟩), (6, ⟨[465900166691], 1, 0⟩), (10, ⟨[], 1476506973452541937787, 492⟩), (12, ⟨[], 13773436437177678648842599, 584⟩), (16, ⟨[], 8614271778343053099690062630693, 719⟩), (18, ⟨[], 35792133474583554973841412894654212574781, 943⟩)], []⟩),
  (307, ⟨1, 11, [(4, ⟨[1621], 1, 0⟩), (6, ⟨[1274564409623], 1, 0⟩), (10, ⟨[], 12135499643725165489, 443⟩)], []⟩),
  (499, ⟨0, 6, [(4, ⟨[55918991], 1, 0⟩)], []⟩),
  (563, ⟨1, 6, [(2, ⟨[10243], 1, 0⟩), (4, ⟨[100648118041], 1, 0⟩)], []⟩),
  (691, ⟨1, 19, [(6, ⟨[201261481], 88523, 115⟩), (10, ⟨[], 24854751785966517721989384461, 660⟩), (12, ⟨[], 11867671737515078848413213281823433, 792⟩), (16, ⟨[], 6107647843075281563923824418421953565086099, 994⟩), (18, ⟨[], 1291914609293426832775792841959712034923417907022909, 1188⟩)], [(89, 188), (149, 926)]⟩),
  (883, ⟨0, 5, [(4, ⟨[], 55327652971, 249⟩)], [(199, 116)]⟩),
  (947, ⟨0, 3, [], []⟩),
  (1459, ⟨0, 2, [], []⟩),
  (1523, ⟨0, 2, [], []⟩),
  (1907, ⟨0, 2, [], []⟩),
  (2099, ⟨0, 2, [], []⟩),
  (5107, ⟨1, 6, [(4, ⟨[61852291453291], 1, 0⟩)], [(311, 537)]⟩),
  (319411, ⟨0, 8, [], [(137, 1051)]⟩),
  (4534771, ⟨0, 1, [], [(2129, 7)]⟩),
  (5229043, ⟨0, 5, [(4, ⟨[], 4951217315114730776265551, 574⟩)], [(13, 829)]⟩),
  (10332211, ⟨0, 9, [], [(103, 1532)]⟩),
  (160174771, ⟨0, 2, [], [(257, 314)]⟩),
  (15954977651, ⟨0, 2, [], [(647, 348)]⟩),
  (9619414659135667, ⟨0, 1, [], [(461, 26)]⟩),
  (30223862073379814571187, ⟨0, 2, [], [(5581, 815)]⟩)]

private def bucket52 : List (ℕ × Row) := []

private def bucket53 : List (ℕ × Row) := [(53, ⟨2400, 34, [(4, ⟨[5581], 1, 0⟩), (6, ⟨[778986167], 1, 0⟩), (10, ⟨[178250690949465223], 1, 0⟩), (12, ⟨[11681692691969], 3297113, 151⟩), (16, ⟨[4013], 121936356626073149, 397⟩), (18, ⟨[229], 48462152114082501880441639027, 667⟩), (22, ⟨[], 370555349068349587926562507, 617⟩), (24, ⟨[5581], 1, 0⟩), (28, ⟨[], 557561594627818128454615555736113703293876861, 1040⟩), (30, ⟨[], 5451909197716512648567801549394409749475252856973123, 1203⟩)], []⟩),
  (181, ⟨0, 23, [(6, ⟨[4338835663], 1, 0⟩), (10, ⟨[52198426022458982993], 1, 0⟩), (12, ⟨[], 1243222805588133145313080453, 630⟩), (16, ⟨[], 1334330052880007782765169510725896497, 840⟩), (18, ⟨[], 43713986862401934971169718340891095138399, 945⟩), (22, ⟨[], 101773284709396412846629241478530447963663365783, 1093⟩)], [(59, 199)]⟩),
  (373, ⟨1, 9, [(4, ⟨[19408913261], 1, 0⟩), (6, ⟨[93115265278967], 1, 0⟩)], []⟩),
  (757, ⟨1, 6, [(4, ⟨[], 62081, 111⟩)], [(59, 143)]⟩),
  (821, ⟨0, 4, [], []⟩),
  (1013, ⟨1, 3, [(2, ⟨[14071], 1, 0⟩)], []⟩),
  (1973, ⟨0, 2, [], []⟩),
  (2293, ⟨0, 2, [], []⟩),
  (15797, ⟨0, 4, [(2, ⟨[], 249561007, 195⟩)], [(11, 405)]⟩),
  (2573621, ⟨0, 1, [], [(487, 141)]⟩),
  (62060021, ⟨0, 4, [], [(19, 699)]⟩),
  (92882357, ⟨1, 4, [(2, ⟨[], 663625564212139, 344⟩)], [(367, 768)]⟩),
  (123210869, ⟨1, 4, [(2, ⟨[], 25774054945579, 311⟩)], [(131, 742)]⟩),
  (133338869, ⟨0, 4, [(2, ⟨[], 17779254119538031, 377⟩)], [(19, 748)]⟩),
  (192750517, ⟨0, 2, [], [(263, 406)]⟩),
  (1205476469, ⟨0, 3, [(2, ⟨[], 1453173518518184431, 422⟩)], [(157, 641)]⟩),
  (41284013010997, ⟨0, 2, [], [(571, 484)]⟩),
  (3614552054510785497940517237, ⟨0, 2, [], [(991, 1050)]⟩)]

private def bucket54 : List (ℕ × Row) := []

private def bucket55 : List (ℕ × Row) := [(311, ⟨1, 11, [(2, ⟨[5107], 1, 0⟩), (6, ⟨[19853], 232096537, 194⟩), (8, ⟨[5107], 1, 0⟩), (10, ⟨[369211100186859029135807], 1, 0⟩)], []⟩),
  (439, ⟨1, 8, [(4, ⟨[37226181521], 1, 0⟩), (6, ⟨[], 910093483307, 278⟩)], [(1049, 38)]⟩),
  (503, ⟨1, 6, [(2, ⟨[19501], 1, 0⟩), (4, ⟨[64141071121], 1, 0⟩)], []⟩),
  (631, ⟨0, 8, [], [(587, 207)]⟩),
  (823, ⟨0, 4, [], []⟩),
  (887, ⟨0, 3, [(2, ⟨[60589], 1, 0⟩)], []⟩),
  (1399, ⟨0, 2, [], []⟩),
  (1783, ⟨0, 12, [(4, ⟨[4849081], 67271, 112⟩), (6, ⟨[32147832919817717593], 1, 0⟩), (10, ⟨[], 1766453229963965970785097323, 633⟩)], [(367, 894)]⟩),
  (1847, ⟨0, 2, [], []⟩),
  (2039, ⟨0, 2, [], []⟩),
  (2551, ⟨0, 6, [], [(3019, 413)]⟩),
  (14071, ⟨0, 1, [], [(1013, 45)]⟩),
  (17911, ⟨0, 3, [], [(293, 317)]⟩),
  (1940599, ⟨0, 4, [], [(167, 657)]⟩),
  (778986167, ⟨1, 6, [(2, ⟨[606819449156338057], 1, 0⟩), (4, ⟨[], 33475440309245235533746923537320531, 802⟩)], [(53, 1283)]⟩),
  (4499415031, ⟨0, 3, [], [(41, 738)]⟩),
  (23582627392631, ⟨0, 1, [], [(4013, 96)]⟩),
  (93115265278967, ⟨0, 1, [], [(373, 148)]⟩),
  (27935336611728311, ⟨0, 1, [], [(45319, 340)]⟩),
  (210988204328838971959, ⟨0, 1, [], [(293, 55)]⟩),
  (32142180034067960734115528951, ⟨0, 1, [], [(709, 328)]⟩)]

private def bucket56 : List (ℕ × Row) := []

private def bucket57 : List (ℕ × Row) := [(313, ⟨1, 20, [(4, ⟨[875335231], 1, 0⟩), (6, ⟨[32528030679467], 1, 0⟩), (10, ⟨[199], 45496715226775242238997, 526⟩), (12, ⟨[], 68230482393564369051965163217, 670⟩), (16, ⟨[], 8513323650861412285292940499857514436561, 928⟩), (18, ⟨[], 834041804751241700177864087830540831835444923, 1044⟩)], [(103, 600)]⟩),
  (569, ⟨0, 5, [(4, ⟨[751], 1, 0⟩)], []⟩),
  (761, ⟨1, 6, [(2, ⟨[579883], 1, 0⟩)], [(67, 147)]⟩),
  (953, ⟨0, 3, [(2, ⟨[5023], 1, 0⟩)], []⟩),
  (1657, ⟨0, 2, [], []⟩),
  (1721, ⟨0, 2, [], []⟩),
  (1913, ⟨0, 2, [], []⟩),
  (2297, ⟨0, 2, [], []⟩),
  (5113, ⟨1, 11, [(4, ⟨[13080080081, 4751], 1, 0⟩), (6, ⟨[14686393], 10768274427527, 303⟩), (10, ⟨[], 3016442826067111579027810742400547, 778⟩)], [(71, 1009)]⟩),
  (5881, ⟨0, 3, [], [(1214826131, 183)]⟩),
  (11257, ⟨0, 1, [], [(3019, 18)]⟩),
  (18041, ⟨0, 5, [], [(13, 485)]⟩),
  (70841, ⟨2, 8, [(2, ⟨[128341], 39103, 106⟩)], [(19, 952)]⟩),
  (704761, ⟨0, 1, [], [(839, 92)]⟩),
  (2180921, ⟨0, 2, [], [(331, 190)]⟩),
  (4113721, ⟨0, 1, [], [(233437, 59)]⟩),
  (4849081, ⟨0, 4, [], [(1783, 553)]⟩),
  (14686393, ⟨0, 1, [], [(5113, 155)]⟩),
  (2666986681, ⟨0, 3, [], [(227, 667)]⟩),
  (40911050578149780601, ⟨0, 2, [], [(43, 1042)]⟩)]

private def bucket58 : List (ℕ × Row) := []

private def bucket59 : List (ℕ × Row) := [(59, ⟨3066, 11, [(2, ⟨[3541], 1, 0⟩), (4, ⟨[181, 151], 1, 0⟩), (6, ⟨[757, 4691], 1, 0⟩), (8, ⟨[3541], 1, 0⟩), (10, ⟨[], 805243954219, 276⟩)], []⟩),
  (251, ⟨1, 17, [(2, ⟨[1471], 1, 0⟩), (6, ⟨[251059142817757], 1, 0⟩), (8, ⟨[1471], 1, 0⟩), (10, ⟨[], 996485371546731729076261, 558⟩), (12, ⟨[62779574892815645663533519513], 1, 0⟩), (16, ⟨[], 249180043038801367302733789834105034017, 892⟩)], [(113, 206)]⟩),
  (379, ⟨0, 9, [(4, ⟨[45869891], 1, 0⟩)], []⟩),
  (443, ⟨1, 13, [(4, ⟨[219721], 1, 0⟩), (6, ⟨[217869037], 34770289, 175⟩), (10, ⟨[], 4648227196802681694379, 503⟩), (12, ⟨[], 4404360096179607343163757878077, 712⟩)], [(67, 376)]⟩),
  (571, ⟨1, 13, [(6, ⟨[41284013010997], 1, 0⟩), (10, ⟨[], 8808628862455349608700119, 580⟩), (12, ⟨[], 3309226438105732213448334229, 639⟩)], [(31, 250), (461, 310)]⟩),
  (827, ⟨1, 4, [(2, ⟨[684757], 1, 0⟩)], []⟩),
  (1019, ⟨0, 3, [], []⟩),
  (1531, ⟨0, 2, [], []⟩),
  (1723, ⟨0, 16, [(4, ⟨[1445413861], 1, 0⟩), (10, ⟨[], 1767667399325495343379133, 563⟩), (12, ⟨[], 55226652022619479793648525108175427, 807⟩)], [(41, 1200)]⟩),
  (1787, ⟨0, 5, [(4, ⟨[], 927574119611, 278⟩)], [(109, 244)]⟩),
  (1979, ⟨0, 2, [], []⟩),
  (3323, ⟨1, 2, [], [(73, 125)]⟩),
  (27259, ⟨0, 2, [], [(193, 118)]⟩),
  (28411, ⟨1, 6, [], [(3500201, 703)]⟩),
  (1424443, ⟨0, 1, [], [(1193, 11)]⟩),
  (5885051, ⟨0, 11, [(6, ⟨[], 1703364002236503286219207021380083513, 842⟩), (10, ⟨[], 2166579082116958155313646687912286804292154256965297713469662188707, 1542⟩)], [(367, 1824)]⟩),
  (53306107, ⟨0, 5, [(4, ⟨[], 8074355653340698936673238920201, 718⟩)], [(109, 893)]⟩),
  (585604027, ⟨0, 7, [(4, ⟨[], 44869290061550428223518235328061, 736⟩)], [(103, 1425)]⟩),
  (7960598843, ⟨1, 6, [(2, ⟨[63371133947133537493], 1, 0⟩), (4, ⟨[], 3159638565885970470399839957774658431, 848⟩)], [(151, 1360)]⟩),
  (2585122674619, ⟨0, 2, [], [(101, 559)]⟩),
  (3937230404603, ⟨1, 3, [(2, ⟨[9536078993286905341], 1, 0⟩)], [(23, 869)]⟩)]

private def bucket60 : List (ℕ × Row) := []

private def bucket61 : List (ℕ × Row) := [(61, ⟨2367, 23, [(6, ⟨[52379047267], 1, 0⟩), (10, ⟨[4242586390571], 1, 0⟩), (12, ⟨[], 2698588123869212594293, 498⟩), (16, ⟨[362759437743508955104646759], 1, 0⟩), (18, ⟨[607127818287731321660577427051], 1, 0⟩), (22, ⟨[], 40957844886377442763169709027626155549, 874⟩)], []⟩),
  (317, ⟨0, 10, [(4, ⟨[2961121], 1, 0⟩), (6, ⟨[13739597803], 1, 0⟩)], []⟩),
  (509, ⟨0, 6, [(2, ⟨[6037], 1, 0⟩), (4, ⟨[6114099671], 1, 0⟩)], []⟩),
  (701, ⟨1, 17, [(2, ⟨[492103], 1, 0⟩), (8, ⟨[492103], 1, 0⟩), (10, ⟨[], 322411222976532914376077399, 616⟩), (12, ⟨[], 14100554566988321308501374085194613, 794⟩), (16, ⟨[], 24853508084130541684710794031038488142140841, 1009⟩)], [(89, 720), (167, 269)]⟩),
  (829, ⟨0, 4, [], []⟩),
  (1021, ⟨0, 3, [], []⟩),
  (1213, ⟨0, 3, [], []⟩),
  (1277, ⟨0, 2, [], []⟩),
  (1597, ⟨0, 2, [], []⟩),
  (1789, ⟨0, 2, [], []⟩),
  (2237, ⟨0, 2, [], []⟩),
  (24061, ⟨0, 9, [(6, ⟨[], 1750240756974145601201, 493⟩)], [(109, 1002)]⟩),
  (59581, ⟨0, 11, [(6, ⟨[], 395890950235806084732638099, 618⟩), (10, ⟨[], 1420020660872365743337308830210159373429280763, 1049⟩)], [(113, 1322)]⟩),
  (3706621, ⟨0, 2, [], [(353, 319)]⟩),
  (37140797, ⟨1, 5, [(2, ⟨[4831], 51157, 109⟩), (4, ⟨[], 1902851459131659791479107331261, 704⟩)], [(37, 990)]⟩),
  (4097920381, ⟨0, 3, [], [(1087, 550)]⟩),
  (15100497917, ⟨0, 4, [(2, ⟨[228025037356421836807], 1, 0⟩)], [(101, 918)]⟩),
  (31130721917, ⟨0, 3, [(2, ⟨[1990436931425263], 1, 0⟩)], [(167, 624)]⟩),
  (9536078993286905341, ⟨0, 1, [], [(3937230404603, 199)]⟩),
  (112954068984392784784168156157, ⟨0, 2, [], [(367, 1279)]⟩)]

private def bucket62 : List (ℕ × Row) := []

private def bucket63 : List (ℕ × Row) := [(127, ⟨385, 23, [(4, ⟨[262209281], 1, 0⟩), (10, ⟨[47834644354838156839], 1, 0⟩), (12, ⟨[], 17745074512381246528093441, 587⟩), (16, ⟨[], 4616286038541669433183364625464321, 782⟩), (18, ⟨[], 74456077515638586287814488044114033537, 880⟩), (22, ⟨[], 19369349555573971915591022666834837417546889857, 1076⟩)], []⟩),
  (191, ⟨0, 18, [(6, ⟨[183569, 10627], 1, 0⟩), (10, ⟨[], 64955127378814706256961, 530⟩), (12, ⟨[], 1347929376588283529, 421⟩), (16, ⟨[], 3153651086937051299292748168322873857, 848⟩)], []⟩),
  (383, ⟨1, 8, [(2, ⟨[147073], 1, 0⟩), (4, ⟨[7621], 257351, 125⟩), (6, ⟨[24918639887359], 1, 0⟩)], []⟩),
  (1087, ⟨1, 11, [(4, ⟨[4097920381], 1, 0⟩), (6, ⟨[1651113709150307137], 1, 0⟩), (10, ⟨[], 381890583129299203178561, 548⟩)], [(257, 682)]⟩),
  (1151, ⟨0, 3, [(2, ⟨[3673], 1, 0⟩)], []⟩),
  (1279, ⟨0, 2, [], []⟩),
  (1471, ⟨0, 13, [(10, ⟨[], 4532707776990342372167053, 573⟩), (12, ⟨[], 102718202448455962998021356542005747073, 883⟩)], [(251, 908)]⟩),
  (1663, ⟨0, 2, [], []⟩),
  (2111, ⟨0, 2, [], []⟩),
  (2239, ⟨0, 2, [], []⟩),
  (5503, ⟨0, 2, [], [(929, 66)]⟩),
  (10303, ⟨2, 11, [(4, ⟨[30241], 372649725281, 269⟩), (6, ⟨[], 9419343444813078071359, 510⟩), (10, ⟨[], 13479666657447977494975605754806702753473, 933⟩)], [(101, 1131)]⟩),
  (86143, ⟨0, 5, [(4, ⟨[], 117916834261, 257⟩)], [(293, 579)]⟩),
  (103231, ⟨0, 5, [], [(709, 658)]⟩),
  (459007, ⟨0, 2, [], [(677, 157)]⟩),
  (5064511, ⟨0, 5, [], [(283, 729)]⟩),
  (46753151, ⟨0, 2, [], [(347, 330)]⟩),
  (875335231, ⟨0, 5, [], [(313, 1000)]⟩),
  (3117376319, ⟨0, 2, [], [(241, 372)]⟩),
  (502628805631, ⟨0, 3, [], [(89, 804)]⟩),
  (24837228904511, ⟨0, 4, [], [(103, 1211)]⟩),
  (24918639887359, ⟨0, 1, [], [(383, 131)]⟩),
  (369211100186859029135807, ⟨0, 1, [], [(311, 7)]⟩)]

def table : Table := #[bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9, bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19, bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29, bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39, bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49, bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59, bucket60, bucket61, bucket62, bucket63]

def support : ℕ := fromLimbs [410696267802324741344407349237106567278424318905963539929110936472345025359, 112578325844944873132439417721100329419080007073404951607287436083535759471723, 9758687808612895948614670282223978091558900876634716982859753416481108223637, 98422459812628093922552494803184664086604024661999121968379950373956354656592, 78716325267815023022677528700076620310581158004589916014242231488586675162480, 115428346133329919948302831944986163439406224239789923215016991676871739894641, 73672250118884760322662768084344908353397220995825620905545245911135363773182, 88021415270018376377480614007641234497448016748151591788082907574268888241222, 115399419104910507541350843931540256484167410279098174805999706949987104592308, 28867108561580577601655983893106385247851168445391789906927443257865248868397, 92723724389325994872343265294283715771363236652215636360694072961003052250862, 53487317026970166294109089470322279366405013039660924712593777274697003259712, 81864319563259892698057096199288698082682052903708849621620692170840329469344, 54438313382051507459011675774551566219817030512975870808339966450864219588253, 36299792230704783942153627471157038963027926790177085523060788549414519351754, 24748688439903030287626015540871062999436152274288213507645710533198606272772, 103754612773694610732537477428348561492273052138406443416741546424212574046949, 100264073636922345226450417922841879594849475804992546042241999914425623031612, 7894214871118929666497112857570849767031983027722997205677358523252847550543, 59442348940216483639927208265821625128274849022520274181271088317455262478835, 21597575722101177098870357748056589703108337903330193537408405429826166619700, 108608500363411385687663803820321727508370211450317959413303668195600090804248, 90396203357554983491210239097209672744528713396885232570920910874634509491320, 68681847670338881221245968823426762470810977702186745305624403542112603794116, 68345875489626167868096809221532872181720740865798963135522129296977007201591, 107609682934125105677489286330982639553618247340069910881829236670679759911404, 8782936464584849861274981945437777002388066509073642023183467530060645876751, 88097645842445891258583185150777591119306746907250098683063354949827958200138, 26992369614885732413491413162712695277849650022096215717470030837379508538904, 37494649581077975444859087563932765065928368133716581764018709917574030761043, 82903391887982561134936134723754394987067184235975774085911224828460613438526, 59588159108967738903127619091151627041349834936751713882722280029347182768136, 41372421783822063996895253096397239909918354642443601510228348664845795927377, 2573010384991377109206892989041446310468753793399539225481847649064206810016, 114849706607001541208309633859893458230058570150721623177734782772700771878464, 65259874584621749920096374459648148356043417308294962200277409402472709838079, 36444465339967672650148154342776320370998095900127323166458844752744863751248, 108484908795088365763568268710762876736075695320906620615086361915068195539056, 44576216327267989437449247402741323305349800710879914061674173500879659612375, 73526299894876934472454822687369281983736652027152097005142049431947461189229, 88099484736910874646769546426341749776861805059923711338105274172816022713544, 28152413086220227275371185836866614316138422166439587873893384611560193001114, 108411538280454467211968255688142495740551991117344677682632852283280650577769, 90891116046806509344547208959800081039462054322925027772672508410628277811990, 106721582894974779529045987293023246827745660029991128952092105346202317616600, 70788989108828808621660924624354953706508253037621909496250930456481588263399, 103656425001949864578764994223774807311715398742316005319247144693762719701770, 50480135777305104653707396652549250663658417512495388138868618784449414146543, 58825552141234263925446249559295208951233441400759052291293132353936814655655, 4738570440339138762597627783721348814460316533475348004925523918956041115015, 35991931216268212163297651841308668159031842055347435315709744243182462067330, 20268408734518239737820568973313902109442153453439975707330482727960580558123, 64292834186841125216142882388616821932117457965600300888095675367759015563461, 111258423264534130902915910238518796178033010313463051319910174760671013458609, 115640616475202536712286358517180420725906612862503163566195645310735962846480, 38334360321512338416086933106336296436500915321302933396494192244653606295844, 38313613312263222320799921887749182200785311978389938131060476372184391780673, 40064687194041292933839085542915571067793765008321055983581336805538197154685, 86341269527214023375699739315288903051665226497835926349612841899275162279931, 93694099760470324897669439966457711971037043587632578675481122410850486162555, 109423438273703003935966549970238380558404515092387950371438467463356815610657, 95202891761606365141154605323117493932800208108830421320862764292159682471845, 16172777531438042196141463503217987611687819787564941549417870757224205078374, 46302054723269328284003192490650500593329334616369068110816970945387421791900, 8659866265967196945683042741642003656632941226531368719837009895740463690857, 76334425022722441190064513702452767447424244798556545055610624422150132773449, 70597585476661480796505702612342190920984744956442560785488312790890137643588, 114571883918418937174769160781823517397555417436391386831787253783080843044056, 92984587240250530161077066585805697330001160867515033515232996360690823711241, 47403027614533721060054522022002972246316224961478502522478397157703012020332, 76702482628936271101391777219108216977354829435274197014988825905206353759441, 19992005840946874525469464680644470275415716947822207610510352835001720068740, 111106792507142088526160053231396853205516126311686099285576618608761809070624, 34824893248824391074565840847253653039901634064746654672506734080089727440915, 28473518731936407793892977195729373824661502683916546937509060524783853156761, 19023669148423770186464664120524142903245257957249051809832340625599558365641, 107333680937335884589991779249568367136022262563859241102619567551419763218729, 75585182308554195157094444706916449254013232915828127477682383545498132567116, 41984795617309546924175177213346788345920761305623527655016481190234654015724, 77628619591657636859041317088439391359280831855085083594542941147854666554436, 87657587780182015295552827581956290507863823826111896575954695416602115084549, 37799442927283945124376971996224605290726062239994685508856712557010851367659, 11846509756820043524798305977915324066280009923743443470968044574877945338623, 47819940470529372134647327587160586166807072173456202088048720632374444076958, 49903139756732982362265941972502666529701643428351459435121958130634504178318, 54310334387786795604820265659487779737829110549445945990990948612702606713878, 109024348376925296072949671772081862086416916941041817808229611737640866168923, 86866268552626419197688646060769779143084978050813536692215789887934617281231, 63765728796760157390787007778853784343019386322715005321353175183456516069476, 89123705605328001063538131917387126357968661404322403515014587407092651131910, 111946302311591464400038858760626037126926904391694336959817876888732305338168, 23110417669483482803334972248654814711977846800431827748291087645833501025866, 70826907667731854405641071708323654851238297848194411562949766977385152848744, 95151755278142184923494483096133791435698932741641143385210117049699808819448, 81591246092085755341747830903555357769989113301984695559171691699896404754179, 101588250605986584773632642767707036316746959768693094496648886648420647022768, 16911801382825586335261418629810361386916827812433225339108729403984429811975, 10624694469927016275996542652345140465690373311038513801425024181490032062170, 18867897841158377998443114525994647895703707001865461761635586062602659997113, 5870038703198092081444718271024379528606322078057784118707170005179159514339, 51194788663286525341564207230590049529925136939493586744653558773542838578205, 37089513789119113265851723168225871187218741397842838229823232769293521401352, 99520729823913920283001707557016860876407091167927417215101461856963377571715, 3442656059150575750219072446207268018962292833013246187412829061365693369907, 65004141110554306250097462245234601693432296485963227181741369861608848729927, 71506523050092170119823555696283987854784768543008887017504640086884169804104, 57517769627174720922951887511645337999751839883665882441127030671212034588595, 39562792108391101668386775029212039836503372789919108472516570033391255893637, 3505602657916343063322426943248730390052910636919370489344344057352314322357, 95462073804572583746160009002886553620244282182270407896945462170878432878395, 40677775437104439587214837945126520871798849983558065610156848762432633218020, 106689680959493396223280476173907115454136341496492912333922766857146395671224, 22300054371715408338554856099321361988102436762465533528727934772227768553134, 45085100165639187315827443074914043369736586384013360481136635912647345992532, 46490623637175628226247516147769129783331492595608598389367400279101863301271, 86534547513259845838415357213787144169195473824694320860765879433820770141987, 67731015262807133448408325387134539686719778654368962653303118330203485683263, 353193739253268338639154]

private def inverse : ℕ := fromLimbs [25586096817061461492893303092011074049382546541960638733694426492696587856148, 22944691362161032060316088804172138582659423461442810276906554298582045765575, 78947298096633863630486618278160130296171073016283088596960971483454443819168, 922754616994779663877543491019039187335226061403425836585819941852277627124, 50007415095252215914474430271233870045079764732536967571529842021299385588439, 109349458927731051953938751659698663301792790708745450133927729031337706137928, 112707179647517512069936160034717422403515153141531093616227085231183092390662, 3679033318957649583938999794628172330106862519184534475418686279956914564128, 88821492353225575035059108242079013985030308612895336634226368032704322026746, 113707894098069924744880779443265956109865603496750561793584389962523225597427, 79536432982819909799326378097029629029512996214326494924236661522595507959494, 76465819460905051330975453599859687178668193251640933075040692427333762244543, 74857559575915474950342048805359981533317470256440609545045681686345191100367, 81392943613949072335270218876768041413611269582604563525005219153282657566356, 31298988374679060394399168456179541226636843790859823790206584839728357834131, 88794285833780025828162602500090758155470095897290993074826646590871982283604, 73023694983824040908884335750884744480701690191032844333957200601557074334802, 8792037048902404400801635903946073703608981318743222933391715234332471196454, 113578605443820217040012114248690354247897619339590470504137039713017615559814, 72731975811826350660783500258582032692727630810369613651211283413541333894834, 21169671468694173063960454036048299440462586522284426793584780196866678176700, 104617175614336703171100911686454491451899834858435927758895955435543425593211, 67984591629210187722313464288870728784503026751958872447103869051121626553059, 96221809053987637625397254401657962418415877606409611877115140659748251174703, 59453359845992703487810422872703982692386404625544631048999928689842197264421, 14665379458763983101955164259947702390862024410597666071379042725311954887708, 29577772948150410525998050292802517903520172022036046230508566526334833402038, 113804617309962342865540356174900176015558438015955492765710885975860451972816, 44268208474631843211074833936087053382982716187531960200344695297310270364196, 49548738613364899261388235759102552037853593995647548412724125379226748792655, 16411870932578854821037193557054098825465024331107344363627271694183898428608, 74869858399839504023843394165540558214890707756712989762480255744577628612605, 30448388344110158771519829334994203304344747653757303067498178487630649541274, 74843621151710698696355118853873067218530042036265754995242324697839601679285, 110203520697317669703038728923091162972058053971357468452753026016826065752573, 102043881843205718808152276209771428747499492728631370985551007662011079580423, 56461917331470883165049514814237165583116474075766542028610245459857800778676, 89955108023907475600960560309523928369015971427260363575842695301141983825667, 100051434322081031593270817397200518529079889679736167400927451332535766320362, 75503890374046510024334090525179964200182063195160919798797527465121191162523, 62792502106350731607028184718456453095773284261093546339486216668004117414051, 88915894333055581856436203631444738204569500626359957562222001010330424626364, 17084489167416153169539366593370224073845624838527871523620922859289337406846, 110366199978901187677864938583143288769225762763072814271794626634321906329479, 16125064974430197463631833081886270948612545601199112917361282388257622857724, 67363795120944988708267684500427766712427952241303486860425618279294160999775, 95990638989584635554170846303481063057505778687569101428444698337664770582709, 46915070148734156447484949039466000101965529505077513536625718885986624825509, 108499006962772848406201292770455242742623059317523682536230023320834761568339, 57597704785423334994944449386104289122017010691941826825282957588269536345245, 55765964818918715388851716550197458740924149074538322795955594876573984202096, 11453663137768088017498530121546141754896196883247162345070517097000430746750, 23530883486951952682527745746241328996844134829959378110116508395979893535301, 104445731366168728052405262263938465457539297630320658149926674730654137773652, 77114126454995661336996161106843854328344944477378742382237999251375582369247, 4366880873754774588395486988488850643419440160808584841307775068285700630232, 92860888539503778698256116997065194260285965025831818059282742141156946087125, 99987058259751428911394693242566113940618076903550854006111845476355478577334, 38209497974522809069584059919664514885090903538119428028672114230714244866841, 68685024133690772977708197101293971750367072628302434681450230168266813782861, 67670614832714189416709322832604358113889122979102265001957444890474375171247, 24080998932449635352410973072890034425569734401915957474380473202991513513960, 18356461835092512585775649553444402226140255678001670888767450129784201311839, 4634946485428553449634172881378295608758684058202363158731017099772190218509, 112546433430541992395655104047390533365108589415697883597451415762517326176794, 7703274983968764711760607893644482642421597263793209971568079437927373839667, 98066246652037874702496791552736184814921064373586859626223508103432140079077, 4173053671297195447475987595888838316708301713849802678449820624134514995978, 103353484950798725307582504524741428937022612200020728320114754524999617915383, 3473646972319096097657164450694346224448996298564533571144988265859843057685, 84706914170622125373863153948796475851245014475630836335774325758990837098569, 18799998515770587296186544615626406933796849522062887956529203205947916939251, 89408691211864626264419305952831243203666623695361460196298405221637135095955, 112724712210762772006517563242957676372004739574267629265549900116112736285040, 42027546773890472329134188618942979851474753761967897778242214602383371922462, 49166018870304855683019011204783788203787417452788890618363544897998408612441, 108389718340307547725930135863297175088877963475591197383529437288166965331393, 21776395181922463944249334961996633107332337808591675909730003786109383061607, 79124190789058813585385692354410303311907712746977500925412762464697756809633, 20085352718376932024653602758563731847888148460742308632784255665221441182396, 6212534673114572736928241073045029118288348323459791877339931505168923751010, 90186393311018913008717852246976671490744778338572408150011703274696050074480, 91793082210285438898289347387563474536078382279462702422630071922212250709325, 57828341211550816373532401027550841652846616294704166291114800684523435701585, 52469160032544341748094529176303728807576732352506551205345305953608823022307, 84018184662004038476312371165467581350920746264868470331640605595225979934028, 40776706153577270989245495891218348729983657145983520020824866614371419586723, 76129952944274626165199779138743306779747353022171652658919461107335360986545, 110139992793977402788102400185177639028966410509023387904117472268153742222742, 27133760452366377673524327545633411332178968536543888296909028526476770763910, 17206914760954428243202460059035554138870650811494813221316742117430291180640, 11747201791698589883890750779735800154145954582130552673938188971565641129488, 51323671480522137951829306946485159213873934734660574018398118868612788369230, 30481979533447924369694549678084228553540787453643957334142073141587907185065, 13867537794535967047170474423703699831794196460230812115936349083270715501315, 89892005886088405483007126390698046782880035505624015494235859551622322657101, 33955508288837515869866278599587569131761973677037939620858076101903680549644, 27565691843274761224781080483677191790336870300284729813634745690431492355358, 41642790423351960329067840977288299770660174275675519202395175060636153357361, 19640282223117097360889205609834350766717547144553298750711867306383814878382, 40599659979845549505705322171537769087933033318710596401509311679389112050346, 107667634840146406110736733894378229638654107692308529938455619831529449300711, 101152751165653643410225142241951489618621284662707368400470812508722848643224, 11272612142382486762029386054717680817899046588338909979434588130615308295567, 79330508210589310852781561966354579008117514486367372772570222219081293878874, 44188599251778389823635974146690360796228671821514442248756778513027396376928, 69857602470679193167504539461205363805098952837051921230331248290890849621947, 38027985575093620168508138496702382662433781027930983051294369395260575878212, 49861391922621661833086341236836262568900185730801076674568125337938386397832, 39868875686350364288365674169934590534896365743081700407491032401164807074931, 1247906616689618569792149391085003045806957759016329301634076010782179311420, 54583907594804614834765934704297626848563924660183617560552930292573319056073, 66016809306596754186737781231828816134358269945742029506359469821298814801785, 4154435814348093258054824781046748856103993620750387324573676871822795009451, 92978415573629875312366346858033168391356754960484526909779266536983161377270, 49148707501844043107501952637715408657723929797514837646307374832563305200386, 26717021402084075884661984253527839561442402434865633487570127314988630768651, 99139249133533944415819]

lemma coprime : support.Coprime (excluded table) := by
  apply ResidualSupport.coprime_of_inverse (u := inverse)
  decide +kernel

lemma coverage : (List.range 2333).all (smallOK table 1785) = true := by decide +kernel

private def validPage (bs : List (ℕ × Row)) := bs.all (fun x => rowOK table known 1785 18000 1199 support x.1)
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

lemma checked_rows : (keys table).all (rowOK table known 1785 18000 1199 support) = true :=
  ResidualBound.all_keys (t := table) checkedPages

lemma budget : ((keys table).map (weight table)).sum = 102630 := by decide +kernel

theorem divisor {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500) : ¬n.Coprime 1785 :=
  certify (by decide : Nat.Coprime 2 1785) coverage checked_rows coprime budget (by decide +kernel) ho hn hs

end Cover1785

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
    (hc : n.Coprime 105) : 11^6 * 13^4 * 17^2 ∣ n := by
  have h11 : 11 ∣ n := forced (F := 105) (by decide) hc (OddPerfectCertificates.Cover1155.divisor ho hn hs)
  have h13 : 13 ∣ n := forced (F := 105) (by decide) hc (OddPerfectCertificates.Cover1365.divisor ho hn hs)
  have h17 : 17 ∣ n := forced (F := 105) (by decide) hc (OddPerfectCertificates.Cover1785.divisor ho hn hs)
  apply (by decide : Nat.Coprime (11^6 * 13^4) (17^2)).mul_dvd_of_dvd_of_dvd
  · exact (by decide : Nat.Coprime (11^6) (13^4)).mul_dvd_of_dvd_of_dvd
      (valuation_lower hn (by decide) h11 hc (by decide) (by decide))
      (valuation_lower hn (by decide) h13 hc (by decide) (by decide))
  · exact valuation_lower hn (by decide) h17 hc (by decide) (by decide)

end OddPerfectForcedPrimes

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1.H3 :=
  fun _ => OddPerfectForcedPrimes.forced_prime_powers
