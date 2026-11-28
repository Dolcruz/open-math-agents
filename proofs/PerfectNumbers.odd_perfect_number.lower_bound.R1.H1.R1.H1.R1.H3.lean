import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! An odd perfect number at most 10^1500 avoiding 3, 5, and 7 is divisible by 11^6 * 13^4.
The estimates use named prime divisors of component sums and divisors coprime to
all table primes and all primes up to 32768. The product of the latter divisors
divides the part of the candidate supported outside that set. -/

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
      (c p).Coprime E ∧ 2^(8*gain p) ≤ (c p)^7) :
    2^(8*∑ p ∈ n.primeFactors, gain p) ≤ (∏ p ∈ n.primeFactors, outside n E p)^7 := by
  have hd := residual_divides hn htwo hs c (fun p hp => ⟨(h p hp).1, (h p hp).2.1⟩)
  have hpos : 0 < ∏ p ∈ n.primeFactors, outside n E p := by
    apply Finset.prod_pos
    intro p hp
    have hpp := (Nat.prime_of_mem_primeFactors hp).pos
    unfold outside
    split_ifs <;> positivity
  calc
    _ = ∏ p ∈ n.primeFactors, 2^(8*gain p) := by rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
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
    (paid : 2^(8*∑ p ∈ n.primeFactors, gain p) ≤ (∏ p ∈ n.primeFactors, outside n E p)^7)
    (localBound : ∀ p ∈ n.primeFactors,
      (2^(8*refund p)*(outside n E p)^7)*p^(8*k) ≤
        (2^(8*(w p+charge p+gain p))*(p^n.factorization p)^8)*(p-1)^(8*k)) :
    (sigma 1 n)^(8*k) ≤ 2^(8*∑ p ∈ n.primeFactors, w p)*n^8*n^(8*k) := by
  have hsize : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := prod_factorization_pow_eq_self hn
  have hsig : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p) :=
    isMultiplicative_sigma.multiplicative_factorization _ hn
  have hm := Finset.prod_le_prod' (s := n.primeFactors)
    (fun p hp => weighted_component (e := n.factorization p) (prime_of_mem_primeFactors hp) (localBound p hp))
  simp only [Nat.mul_add, pow_add, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← Finset.mul_sum, Finset.prod_pow, hsize, ← hsig] at hm
  have compare := Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 8 balanced)) paid
  let scale : ℕ := (2^(8*∑ p ∈ n.primeFactors, charge p))*(2^(8*∑ p ∈ n.primeFactors, gain p))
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

def rhs (k p w e : ℕ) := npowBinRec w 2 * p^e * npowBinRec k (p-1)

def selected (r : Row) (e : ℕ) : ExponentCase :=
  if e < r.threshold then ((r.cases.find? (fun a => a.1 == e)).map Prod.snd).getD trivialCase
  else trivialCase

def valid (d : ExponentCase) (s E : ℕ) : Prop :=
  d.part ∣ s ∧ d.part.Coprime E ∧ 2^(8*d.gain) ≤ d.part^7

lemma valid_trivial (s E : ℕ) : valid trivialCase s E := by simp [valid, trivialCase]

def caseOK (t : Table) (known : List ℕ) (F k A E p e : ℕ) : Bool :=
  let s := geometric p e
  if e = 0 ∨ ¬ s.Coprime F ∨ 4 ∣ s then true else
    let d := selected (row t p) e
    d.witnesses.all (fun q => decide (q ∈ known ∧ 2 < q ∧ q ∣ s)) &&
      (decide (d.part ∣ s ∧ d.part.Coprime E ∧ npowBinRec (8*d.gain) 2 ≤ d.part^7) &&
       decide (npowBinRec (refund t p) 2 * npowBinRec k p ≤
        rhs k p (((weight t p + (if 2 ∣ s then A else 0)) +
          ∑ q ∈ d.witnesses.toFinset, PrimeFlow.share p (incoming t q)) + d.gain) e))

def rowOK (t : Table) (known : List ℕ) (F k A E p : ℕ) : Bool :=
  decide (npowBinRec (refund t p) 2 * npowBinRec k p ≤ rhs k p (weight t p) (row t p).threshold) &&
    (List.range (row t p).threshold).all (caseOK t known F k A E p)

lemma upgrade {p e a k w v h : ℕ} (hp : p.Prime) (bound : h ≤ 2^w * p^a * (p-1)^k)
    (hw : w ≤ v) (he : a ≤ e) : h ≤ 2^v * p^e * (p-1)^k :=
  bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hw)
      (Nat.pow_le_pow_right hp.pos he)))

theorem local_bound {t : Table} {known : List ℕ} {F k A T E n p : ℕ}
    (primes : ∀ q ∈ known, Nat.Prime q) (hT : 2 ≤ T) (htail : T^k ≤ T*(T-1)^k)
    (cover : (List.range T).all (smallOK t F) = true)
    (rows : (keys t).all (rowOK t known F k A E) = true)
    (hn : n.Perfect) (hp : p.Prime) (h2 : p ≠ 2) (hc : p.Coprime F) (he : 0 < n.factorization p)
    (hs : sigma 1 n = 2*n) (hcσ : (sigma 1 n).Coprime F) (h4 : ¬ 4 ∣ sigma 1 n) :
    2^(refund t p)*p^k ≤
      2^(((weight t p + (if 2 ∣ sigma 1 (p^n.factorization p) then A else 0)) +
           PrimeFlow.charge n.primeFactors (incoming t) p) + (selected (row t p) (n.factorization p)).gain) *
        p^n.factorization p * (p-1)^k ∧
      valid (selected (row t p) (n.factorization p)) (sigma 1 (p^n.factorization p)) E := by
  by_cases hkey : p ∈ keys t
  · have hr := List.all_eq_true.mp rows p hkey
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, rhs, binpow] at hr
    by_cases hth : (row t p).threshold ≤ n.factorization p
    · exact ⟨upgrade hp hr.1 (by omega) hth, by
        simpa only [selected, if_neg (not_lt.mpr hth)] using valid_trivial _ _⟩
    have hh := List.all_eq_true.mp hr.2 _ (List.mem_range.mpr (not_le.mp hth))
    have hgeom : geometric p (n.factorization p) = sigma 1 (p^n.factorization p) :=
      (sigma_one_apply_prime_pow hp).symm
    have hdiv := factor_divisor_sum hn.2.ne' hp
    have good : ¬ (n.factorization p = 0 ∨ ¬ (sigma 1 (p^n.factorization p)).Coprime F ∨
        4 ∣ sigma 1 (p^n.factorization p)) :=
      not_or.mpr ⟨he.ne', not_or.mpr ⟨not_not_intro (hcσ.coprime_dvd_left hdiv),
        fun hd => h4 (hd.trans hdiv)⟩⟩
    simp only [caseOK, hgeom, if_neg good, Bool.and_eq_true, decide_eq_true_eq, rhs, binpow] at hh
    have hsub : (selected (row t p) (n.factorization p)).witnesses.toFinset ⊆ n.primeFactors := by
      intro q hq
      obtain ⟨hknown, hbig, hf⟩ := of_decide_eq_true (List.all_eq_true.mp hh.1 q (List.mem_toFinset.mp hq))
      have hqp := primes q hknown
      have hq2 : q ∣ 2*n := hs ▸ (hf.trans hdiv)
      have hqn := (hqp.dvd_mul.mp hq2).resolve_left
        (fun h => not_le_of_gt hbig (Nat.le_of_dvd (by decide : 0 < 2) h))
      exact (Nat.mem_primeFactors_of_ne_zero hn.2.ne').mpr ⟨hqp,hqn⟩
    exact ⟨upgrade hp hh.2.2 (Nat.add_le_add_right (Nat.add_le_add_left
      (Finset.sum_le_sum_of_subset hsub) _) _) le_rfl, hh.2.1⟩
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
      have hlow : p^k ≤ 2^0*p^1*(p-1)^k := by simpa using tail_bound hT ht htail
      exact upgrade hp hlow (by omega) he
    · have ht' : ¬ n.factorization p < 1 := by omega
      simpa [missing hkey, selected, emptyRow, ht'] using valid_trivial (sigma 1 (p^n.factorization p)) E

lemma lift_component {r k v p x : ℕ} (h : 2^r*p^k ≤ 2^v*x*(p-1)^k) :
    2^(8*r)*p^(8*k) ≤ 2^(8*v)*x^8*(p-1)^(8*k) := by
  simpa only [mul_pow, ← pow_mul, Nat.mul_comm r 8, Nat.mul_comm k 8, Nat.mul_comm v 8]
    using Nat.pow_le_pow_left h 8

lemma outside_component {p e k v B : ℕ} (hp : p.Prime) (he : 0 < e) (hB : 2 ≤ B)
    (hlarge : B ≤ p) (tail : B^(8*k) ≤ B*(B-1)^(8*k)) :
    (p^e)^7 * p^(8*k) ≤ 2^v * (p^e)^8 * (p-1)^(8*k) := by
  have hpe : p ≤ p^e := by simpa using Nat.pow_le_pow_right hp.pos he
  calc
    _ ≤ (p^e)^7 * (p^e * (p-1)^(8*k)) :=
      Nat.mul_le_mul_left _ ((tail_bound hB hlarge tail).trans (Nat.mul_le_mul_right _ hpe))
    _ = (p^e)^8 * (p-1)^(8*k) := by rw [show (p^e)^8 = (p^e)^7 * p^e from pow_succ _ 7]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))

theorem cover_bound {t : Table} {known : List ℕ} {F k A T W B E n : ℕ}
    (primes : ∀ q ∈ known, Nat.Prime q) (hodd : Nat.Coprime 2 F)
    (hT : 2 ≤ T) (htail : T^k ≤ T*(T-1)^k)
    (cover : (List.range T).all (smallOK t F) = true)
    (rows : (keys t).all (rowOK t known F k A E) = true)
    (hB : 2 ≤ B) (bigTail : B^(8*k) ≤ B*(B-1)^(8*k))
    (smallDiv : ∀ p, 0 < p → p ≤ B → p ∣ E) (keyDiv : ∀ p ∈ keys t, p ∣ E)
    (budget : ((keys t).map (weight t)).sum = W)
    (limit : 2^(W+A)*10^1500 < 2^k) (ho : Odd n) (hn : n.Perfect) (hsize : n ≤ 10^1500) :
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
    exact local_bound primes hT htail cover rows hn hp hp2 (hc.coprime_dvd_left hd)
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
          lift_component (hcomp p hm).1
      · have hp := Nat.prime_of_mem_primeFactors hm
        have hkey : p ∉ keys t := fun h => hd (keyDiv p h)
        have hz : refund t p = 0 := by simp [refund, incoming, missing hkey, emptyRow]
        have hlarge : B ≤ p := by
          by_contra! h
          exact hd (smallDiv p hp.pos h.le)
        simp only [OddPerfectResidual.outside, if_neg hd, hz, Nat.mul_zero, pow_zero, one_mul]
        exact outside_component hp (hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hm))
          hB hlarge bigTail)
  rw [hs, mul_pow] at hall
  have hle := Nat.le_of_mul_le_mul_right hall (pow_pos hn.2 _)
  have smaller : 2^(∑ p ∈ n.primeFactors, (weight t p + bonus p))*n < 2^k :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hweights) hsize) limit
  have strict := Nat.pow_lt_pow_left smaller (by decide : 8 ≠ 0)
  simp only [mul_pow, ← pow_mul, Nat.mul_comm _ 8] at strict
  exact (not_le_of_gt strict) hle

end ResidualBound

namespace OddPerfectFour

open SmallPrimeLedger ResidualBound

def lucasRows : List LucasRow := [
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨149, 2, [2, 2, 37]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨167, 5, [2, 83]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨227, 2, [2, 113]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨239, 7, [2, 7, 17]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨263, 5, [2, 131]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨277, 5, [2, 2, 3, 23]⟩,
  ⟨281, 3, [2, 2, 2, 5, 7]⟩,
  ⟨283, 3, [2, 3, 47]⟩,
  ⟨293, 2, [2, 2, 73]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨311, 17, [2, 5, 31]⟩,
  ⟨313, 10, [2, 2, 2, 3, 13]⟩,
  ⟨317, 2, [2, 2, 79]⟩,
  ⟨331, 3, [2, 3, 5, 11]⟩,
  ⟨337, 10, [2, 2, 2, 2, 3, 7]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨349, 2, [2, 2, 3, 29]⟩,
  ⟨353, 3, [2, 2, 2, 2, 2, 11]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨367, 6, [2, 3, 61]⟩,
  ⟨373, 2, [2, 2, 3, 31]⟩,
  ⟨379, 2, [2, 3, 3, 3, 7]⟩,
  ⟨383, 5, [2, 191]⟩,
  ⟨389, 2, [2, 2, 97]⟩,
  ⟨397, 5, [2, 2, 3, 3, 11]⟩,
  ⟨401, 3, [2, 2, 2, 2, 5, 5]⟩,
  ⟨409, 21, [2, 2, 2, 3, 17]⟩,
  ⟨419, 2, [2, 11, 19]⟩,
  ⟨421, 2, [2, 2, 3, 5, 7]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨439, 15, [2, 3, 73]⟩,
  ⟨443, 2, [2, 13, 17]⟩,
  ⟨449, 3, [2, 2, 2, 2, 2, 2, 7]⟩,
  ⟨457, 13, [2, 2, 2, 3, 19]⟩,
  ⟨461, 2, [2, 2, 5, 23]⟩,
  ⟨467, 2, [2, 233]⟩,
  ⟨479, 13, [2, 239]⟩,
  ⟨487, 3, [2, 3, 3, 3, 3, 3]⟩,
  ⟨491, 2, [2, 5, 7, 7]⟩,
  ⟨499, 7, [2, 3, 83]⟩,
  ⟨503, 5, [2, 251]⟩,
  ⟨509, 2, [2, 2, 127]⟩,
  ⟨523, 2, [2, 3, 3, 29]⟩,
  ⟨541, 2, [2, 2, 3, 3, 3, 5]⟩,
  ⟨557, 2, [2, 2, 139]⟩,
  ⟨563, 2, [2, 281]⟩,
  ⟨569, 3, [2, 2, 2, 71]⟩,
  ⟨571, 3, [2, 3, 5, 19]⟩,
  ⟨577, 5, [2, 2, 2, 2, 2, 2, 3, 3]⟩,
  ⟨587, 2, [2, 293]⟩,
  ⟨593, 3, [2, 2, 2, 2, 37]⟩,
  ⟨599, 7, [2, 13, 23]⟩,
  ⟨607, 3, [2, 3, 101]⟩,
  ⟨617, 3, [2, 2, 2, 7, 11]⟩,
  ⟨631, 3, [2, 3, 3, 5, 7]⟩,
  ⟨641, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩,
  ⟨643, 11, [2, 3, 107]⟩,
  ⟨653, 2, [2, 2, 163]⟩,
  ⟨661, 2, [2, 2, 3, 5, 11]⟩,
  ⟨677, 2, [2, 2, 13, 13]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨691, 3, [2, 3, 5, 23]⟩,
  ⟨701, 2, [2, 2, 5, 5, 7]⟩,
  ⟨709, 2, [2, 2, 3, 59]⟩,
  ⟨727, 5, [2, 3, 11, 11]⟩,
  ⟨739, 3, [2, 3, 3, 41]⟩,
  ⟨743, 5, [2, 7, 53]⟩,
  ⟨751, 3, [2, 3, 5, 5, 5]⟩,
  ⟨757, 2, [2, 2, 3, 3, 3, 7]⟩,
  ⟨761, 6, [2, 2, 2, 5, 19]⟩,
  ⟨773, 2, [2, 2, 193]⟩,
  ⟨811, 3, [2, 3, 3, 3, 3, 5]⟩,
  ⟨823, 3, [2, 3, 137]⟩,
  ⟨827, 2, [2, 7, 59]⟩,
  ⟨839, 11, [2, 419]⟩,
  ⟨853, 2, [2, 2, 3, 71]⟩,
  ⟨857, 3, [2, 2, 2, 107]⟩,
  ⟨859, 2, [2, 3, 11, 13]⟩,
  ⟨863, 5, [2, 431]⟩,
  ⟨883, 2, [2, 3, 3, 7, 7]⟩,
  ⟨911, 17, [2, 5, 7, 13]⟩,
  ⟨919, 7, [2, 3, 3, 3, 17]⟩,
  ⟨947, 2, [2, 11, 43]⟩,
  ⟨967, 5, [2, 3, 7, 23]⟩,
  ⟨977, 3, [2, 2, 2, 2, 61]⟩,
  ⟨983, 5, [2, 491]⟩,
  ⟨991, 6, [2, 3, 3, 5, 11]⟩,
  ⟨1009, 11, [2, 2, 2, 2, 3, 3, 7]⟩,
  ⟨1031, 14, [2, 5, 103]⟩,
  ⟨1049, 3, [2, 2, 2, 131]⟩,
  ⟨1051, 7, [2, 3, 5, 5, 7]⟩,
  ⟨1063, 3, [2, 3, 3, 59]⟩,
  ⟨1087, 3, [2, 3, 181]⟩,
  ⟨1091, 2, [2, 5, 109]⟩,
  ⟨1093, 5, [2, 2, 3, 7, 13]⟩,
  ⟨1097, 3, [2, 2, 2, 137]⟩,
  ⟨1109, 2, [2, 2, 277]⟩,
  ⟨1123, 2, [2, 3, 11, 17]⟩,
  ⟨1163, 5, [2, 7, 83]⟩,
  ⟨1171, 2, [2, 3, 3, 5, 13]⟩,
  ⟨1181, 7, [2, 2, 5, 59]⟩,
  ⟨1187, 2, [2, 593]⟩,
  ⟨1193, 3, [2, 2, 2, 149]⟩,
  ⟨1201, 11, [2, 2, 2, 2, 3, 5, 5]⟩,
  ⟨1217, 3, [2, 2, 2, 2, 2, 2, 19]⟩,
  ⟨1259, 2, [2, 17, 37]⟩,
  ⟨1289, 6, [2, 2, 2, 7, 23]⟩,
  ⟨1291, 2, [2, 3, 5, 43]⟩,
  ⟨1303, 6, [2, 3, 7, 31]⟩,
  ⟨1307, 2, [2, 653]⟩,
  ⟨1453, 2, [2, 2, 3, 11, 11]⟩,
  ⟨1459, 3, [2, 3, 3, 3, 3, 3, 3]⟩,
  ⟨1471, 6, [2, 3, 5, 7, 7]⟩,
  ⟨1493, 2, [2, 2, 373]⟩,
  ⟨1499, 2, [2, 7, 107]⟩,
  ⟨1531, 2, [2, 3, 3, 5, 17]⟩,
  ⟨1567, 3, [2, 3, 3, 3, 29]⟩,
  ⟨1583, 5, [2, 7, 113]⟩,
  ⟨1609, 7, [2, 2, 2, 3, 67]⟩,
  ⟨1613, 3, [2, 2, 13, 31]⟩,
  ⟨1621, 2, [2, 2, 3, 3, 3, 3, 5]⟩,
  ⟨1693, 2, [2, 2, 3, 3, 47]⟩,
  ⟨1709, 3, [2, 2, 7, 61]⟩,
  ⟨1723, 3, [2, 3, 7, 41]⟩,
  ⟨1783, 10, [2, 3, 3, 3, 3, 11]⟩,
  ⟨1789, 6, [2, 2, 3, 149]⟩,
  ⟨1801, 11, [2, 2, 2, 3, 3, 5, 5]⟩,
  ⟨1811, 6, [2, 5, 181]⟩,
  ⟨1889, 3, [2, 2, 2, 2, 2, 59]⟩,
  ⟨1901, 2, [2, 2, 5, 5, 19]⟩,
  ⟨1949, 2, [2, 2, 487]⟩,
  ⟨1951, 3, [2, 3, 5, 5, 13]⟩,
  ⟨1987, 2, [2, 3, 331]⟩,
  ⟨2003, 5, [2, 7, 11, 13]⟩,
  ⟨2017, 5, [2, 2, 2, 2, 2, 3, 3, 7]⟩,
  ⟨2029, 2, [2, 2, 3, 13, 13]⟩,
  ⟨2053, 2, [2, 2, 3, 3, 3, 19]⟩,
  ⟨2069, 2, [2, 2, 11, 47]⟩,
  ⟨2083, 2, [2, 3, 347]⟩,
  ⟨2161, 23, [2, 2, 2, 2, 3, 3, 3, 5]⟩,
  ⟨2221, 2, [2, 2, 3, 5, 37]⟩,
  ⟨2311, 3, [2, 3, 5, 7, 11]⟩,
  ⟨2347, 3, [2, 3, 17, 23]⟩,
  ⟨2531, 2, [2, 5, 11, 23]⟩,
  ⟨2621, 2, [2, 2, 5, 131]⟩,
  ⟨2663, 5, [2, 11, 11, 11]⟩,
  ⟨2689, 19, [2, 2, 2, 2, 2, 2, 2, 3, 7]⟩,
  ⟨2741, 2, [2, 2, 5, 137]⟩,
  ⟨2833, 5, [2, 2, 2, 2, 3, 59]⟩,
  ⟨2857, 11, [2, 2, 2, 3, 7, 17]⟩,
  ⟨2861, 2, [2, 2, 5, 11, 13]⟩,
  ⟨2897, 3, [2, 2, 2, 2, 181]⟩,
  ⟨2957, 2, [2, 2, 739]⟩,
  ⟨3019, 2, [2, 3, 503]⟩,
  ⟨3121, 7, [2, 2, 2, 2, 3, 5, 13]⟩,
  ⟨3167, 5, [2, 1583]⟩,
  ⟨3323, 2, [2, 11, 151]⟩,
  ⟨3433, 5, [2, 2, 2, 3, 11, 13]⟩,
  ⟨3461, 2, [2, 2, 5, 173]⟩,
  ⟨3491, 2, [2, 5, 349]⟩,
  ⟨3541, 7, [2, 2, 3, 5, 59]⟩,
  ⟨3583, 3, [2, 3, 3, 199]⟩,
  ⟨3671, 13, [2, 5, 367]⟩,
  ⟨3673, 5, [2, 2, 2, 3, 3, 3, 17]⟩,
  ⟨3767, 5, [2, 7, 269]⟩,
  ⟨3931, 2, [2, 3, 5, 131]⟩,
  ⟨3967, 6, [2, 3, 661]⟩,
  ⟨4019, 2, [2, 7, 7, 41]⟩,
  ⟨4051, 10, [2, 3, 3, 3, 3, 5, 5]⟩,
  ⟨4091, 2, [2, 5, 409]⟩,
  ⟨4111, 12, [2, 3, 5, 137]⟩,
  ⟨4139, 2, [2, 2069]⟩,
  ⟨4177, 5, [2, 2, 2, 2, 3, 3, 29]⟩,
  ⟨4201, 11, [2, 2, 2, 3, 5, 5, 7]⟩,
  ⟨4463, 5, [2, 23, 97]⟩,
  ⟨4651, 3, [2, 3, 5, 5, 31]⟩,
  ⟨4691, 2, [2, 5, 7, 67]⟩,
  ⟨4877, 2, [2, 2, 23, 53]⟩,
  ⟨4957, 2, [2, 2, 3, 7, 59]⟩,
  ⟨4999, 3, [2, 3, 7, 7, 17]⟩,
  ⟨5023, 3, [2, 3, 3, 3, 3, 31]⟩,
  ⟨5107, 2, [2, 3, 23, 37]⟩,
  ⟨5113, 19, [2, 2, 2, 3, 3, 71]⟩,
  ⟨5153, 5, [2, 2, 2, 2, 2, 7, 23]⟩,
  ⟨5171, 2, [2, 5, 11, 47]⟩,
  ⟨5209, 17, [2, 2, 2, 3, 7, 31]⟩,
  ⟨5347, 3, [2, 3, 3, 3, 3, 3, 11]⟩,
  ⟨5351, 11, [2, 5, 5, 107]⟩,
  ⟨5479, 3, [2, 3, 11, 83]⟩,
  ⟨5503, 3, [2, 3, 7, 131]⟩,
  ⟨5881, 31, [2, 2, 2, 3, 5, 7, 7]⟩,
  ⟨6037, 5, [2, 2, 3, 503]⟩,
  ⟨6263, 5, [2, 31, 101]⟩,
  ⟨6287, 7, [2, 7, 449]⟩,
  ⟨6427, 3, [2, 3, 3, 3, 7, 17]⟩,
  ⟨6449, 3, [2, 2, 2, 2, 13, 31]⟩,
  ⟨6529, 7, [2, 2, 2, 2, 2, 2, 2, 3, 17]⟩,
  ⟨6577, 5, [2, 2, 2, 2, 3, 137]⟩,
  ⟨6679, 7, [2, 3, 3, 7, 53]⟩,
  ⟨6917, 2, [2, 2, 7, 13, 19]⟩,
  ⟨7351, 6, [2, 3, 5, 5, 7, 7]⟩,
  ⟨7603, 2, [2, 3, 7, 181]⟩,
  ⟨7673, 3, [2, 2, 2, 7, 137]⟩,
  ⟨7789, 2, [2, 2, 3, 11, 59]⟩,
  ⟨7937, 3, [2, 2, 2, 2, 2, 2, 2, 2, 31]⟩,
  ⟨8011, 14, [2, 3, 3, 5, 89]⟩,
  ⟨8087, 5, [2, 13, 311]⟩,
  ⟨8111, 11, [2, 5, 811]⟩,
  ⟨8353, 5, [2, 2, 2, 2, 2, 3, 3, 29]⟩,
  ⟨8663, 5, [2, 61, 71]⟩,
  ⟨8971, 2, [2, 3, 5, 13, 23]⟩,
  ⟨9391, 3, [2, 3, 5, 313]⟩,
  ⟨9403, 3, [2, 3, 1567]⟩,
  ⟨9511, 3, [2, 3, 5, 317]⟩,
  ⟨9967, 3, [2, 3, 11, 151]⟩,
  ⟨10111, 12, [2, 3, 5, 337]⟩,
  ⟨10243, 7, [2, 3, 3, 569]⟩,
  ⟨10303, 3, [2, 3, 17, 101]⟩,
  ⟨10627, 5, [2, 3, 7, 11, 23]⟩,
  ⟨11503, 3, [2, 3, 3, 3, 3, 71]⟩,
  ⟨11779, 2, [2, 3, 13, 151]⟩,
  ⟨11831, 7, [2, 5, 7, 13, 13]⟩,
  ⟨11933, 2, [2, 2, 19, 157]⟩,
  ⟨11971, 10, [2, 3, 3, 5, 7, 19]⟩,
  ⟨12073, 7, [2, 2, 2, 3, 503]⟩,
  ⟨12373, 2, [2, 2, 3, 1031]⟩,
  ⟨12959, 7, [2, 11, 19, 31]⟩,
  ⟨13309, 6, [2, 2, 3, 1109]⟩,
  ⟨13441, 11, [2, 2, 2, 2, 2, 2, 2, 3, 5, 7]⟩,
  ⟨13537, 7, [2, 2, 2, 2, 2, 3, 3, 47]⟩,
  ⟨13763, 2, [2, 7, 983]⟩,
  ⟨13913, 3, [2, 2, 2, 37, 47]⟩,
  ⟨14071, 7, [2, 3, 5, 7, 67]⟩,
  ⟨14083, 3, [2, 3, 2347]⟩,
  ⟨14281, 19, [2, 2, 2, 3, 5, 7, 17]⟩,
  ⟨14561, 6, [2, 2, 2, 2, 2, 5, 7, 13]⟩,
  ⟨15073, 5, [2, 2, 2, 2, 2, 3, 157]⟩,
  ⟨15401, 6, [2, 2, 2, 5, 5, 7, 11]⟩,
  ⟨15493, 5, [2, 2, 3, 1291]⟩,
  ⟨15601, 23, [2, 2, 2, 2, 3, 5, 5, 13]⟩,
  ⟨15607, 3, [2, 3, 3, 3, 17, 17]⟩,
  ⟨15761, 3, [2, 2, 2, 2, 5, 197]⟩,
  ⟨15919, 6, [2, 3, 7, 379]⟩,
  ⟨17293, 7, [2, 2, 3, 11, 131]⟩,
  ⟨17327, 5, [2, 8663]⟩,
  ⟨17393, 3, [2, 2, 2, 2, 1087]⟩,
  ⟨18041, 3, [2, 2, 2, 5, 11, 41]⟩,
  ⟨19301, 2, [2, 2, 5, 5, 193]⟩,
  ⟨19433, 3, [2, 2, 2, 7, 347]⟩,
  ⟨19501, 2, [2, 2, 3, 5, 5, 5, 13]⟩,
  ⟨20161, 13, [2, 2, 2, 2, 2, 2, 3, 3, 5, 7]⟩,
  ⟨20903, 5, [2, 7, 1493]⟩,
  ⟨21617, 3, [2, 2, 2, 2, 7, 193]⟩,
  ⟨21929, 3, [2, 2, 2, 2741]⟩,
  ⟨22027, 3, [2, 3, 3671]⟩,
  ⟨22133, 2, [2, 2, 11, 503]⟩,
  ⟨24061, 10, [2, 2, 3, 5, 401]⟩,
  ⟨25301, 3, [2, 2, 5, 5, 11, 23]⟩,
  ⟨26371, 3, [2, 3, 3, 5, 293]⟩,
  ⟨26407, 5, [2, 3, 3, 3, 3, 163]⟩,
  ⟨26497, 5, [2, 2, 2, 2, 2, 2, 2, 3, 3, 23]⟩,
  ⟨26881, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7]⟩,
  ⟨26987, 2, [2, 103, 131]⟩,
  ⟨27457, 7, [2, 2, 2, 2, 2, 2, 3, 11, 13]⟩,
  ⟨28057, 5, [2, 2, 2, 3, 7, 167]⟩,
  ⟨28349, 2, [2, 2, 19, 373]⟩,
  ⟨28411, 2, [2, 3, 5, 947]⟩,
  ⟨29251, 2, [2, 3, 3, 5, 5, 5, 13]⟩,
  ⟨29851, 2, [2, 3, 5, 5, 199]⟩,
  ⟨30103, 3, [2, 3, 29, 173]⟩,
  ⟨30241, 11, [2, 2, 2, 2, 2, 3, 3, 3, 5, 7]⟩,
  ⟨30941, 2, [2, 2, 5, 7, 13, 17]⟩,
  ⟨32099, 2, [2, 11, 1459]⟩,
  ⟨32561, 6, [2, 2, 2, 2, 5, 11, 37]⟩,
  ⟨33457, 10, [2, 2, 2, 2, 3, 17, 41]⟩,
  ⟨34033, 7, [2, 2, 2, 2, 3, 709]⟩,
  ⟨36097, 5, [2, 2, 2, 2, 2, 2, 2, 2, 3, 47]⟩,
  ⟨36457, 5, [2, 2, 2, 3, 7, 7, 31]⟩,
  ⟨37057, 5, [2, 2, 2, 2, 2, 2, 3, 193]⟩,
  ⟨37339, 3, [2, 3, 7, 7, 127]⟩,
  ⟨38069, 2, [2, 2, 31, 307]⟩,
  ⟨38867, 2, [2, 19433]⟩,
  ⟨38971, 2, [2, 3, 3, 5, 433]⟩,
  ⟨40897, 5, [2, 2, 2, 2, 2, 2, 3, 3, 71]⟩,
  ⟨42937, 5, [2, 2, 2, 3, 1789]⟩,
  ⟨44267, 2, [2, 22133]⟩,
  ⟨51157, 5, [2, 2, 3, 3, 7, 7, 29]⟩,
  ⟨52883, 2, [2, 137, 193]⟩,
  ⟨52951, 3, [2, 3, 5, 5, 353]⟩,
  ⟨60293, 2, [2, 2, 15073]⟩,
  ⟨60589, 2, [2, 2, 3, 3, 3, 3, 11, 17]⟩,
  ⟨62273, 3, [2, 2, 2, 2, 2, 2, 7, 139]⟩,
  ⟨62327, 5, [2, 11, 2833]⟩,
  ⟨63113, 3, [2, 2, 2, 7, 7, 7, 23]⟩,
  ⟨63473, 3, [2, 2, 2, 2, 3967]⟩,
  ⟨67271, 14, [2, 5, 7, 31, 31]⟩,
  ⟨68147, 2, [2, 13, 2621]⟩,
  ⟨70841, 3, [2, 2, 2, 5, 7, 11, 23]⟩,
  ⟨74887, 3, [2, 3, 7, 1783]⟩,
  ⟨75527, 5, [2, 11, 3433]⟩,
  ⟨78787, 2, [2, 3, 3, 3, 1459]⟩,
  ⟨86143, 3, [2, 3, 7, 7, 293]⟩,
  ⟨88741, 2, [2, 2, 3, 3, 5, 17, 29]⟩,
  ⟨92041, 7, [2, 2, 2, 3, 5, 13, 59]⟩,
  ⟨92569, 31, [2, 2, 2, 3, 7, 19, 29]⟩,
  ⟨93607, 3, [2, 3, 15601]⟩,
  ⟨95531, 2, [2, 5, 41, 233]⟩,
  ⟨102451, 3, [2, 3, 5, 5, 683]⟩,
  ⟨104707, 2, [2, 3, 3, 3, 7, 277]⟩,
  ⟨110969, 6, [2, 2, 2, 11, 13, 97]⟩,
  ⟨112859, 2, [2, 73, 773]⟩,
  ⟨120587, 2, [2, 60293]⟩,
  ⟨128341, 2, [2, 2, 3, 3, 5, 23, 31]⟩,
  ⟨140521, 7, [2, 2, 2, 3, 5, 1171]⟩,
  ⟨145829, 2, [2, 2, 36457]⟩,
  ⟨147073, 5, [2, 2, 2, 2, 2, 2, 2, 3, 383]⟩,
  ⟨148933, 6, [2, 2, 3, 3, 3, 7, 197]⟩,
  ⟨151169, 3, [2, 2, 2, 2, 2, 2, 2, 1181]⟩,
  ⟨155921, 3, [2, 2, 2, 2, 5, 1949]⟩,
  ⟨156841, 14, [2, 2, 2, 3, 5, 1307]⟩,
  ⟨170293, 2, [2, 2, 3, 23, 617]⟩,
  ⟨175897, 10, [2, 2, 2, 3, 3, 7, 349]⟩,
  ⟨183569, 3, [2, 2, 2, 2, 7, 11, 149]⟩,
  ⟨192811, 2, [2, 3, 5, 6427]⟩,
  ⟨195131, 6, [2, 5, 13, 19, 79]⟩,
  ⟨206603, 2, [2, 11, 9391]⟩,
  ⟨211093, 14, [2, 2, 3, 7, 7, 359]⟩,
  ⟨223037, 2, [2, 2, 11, 37, 137]⟩,
  ⟨233437, 5, [2, 2, 3, 7, 7, 397]⟩,
  ⟨235789, 2, [2, 2, 3, 7, 7, 401]⟩,
  ⟨239597, 3, [2, 2, 7, 43, 199]⟩,
  ⟨246947, 2, [2, 7, 31, 569]⟩,
  ⟨263047, 3, [2, 3, 7, 6263]⟩,
  ⟨264031, 12, [2, 3, 5, 13, 677]⟩,
  ⟨282091, 3, [2, 3, 5, 9403]⟩,
  ⟨292561, 7, [2, 2, 2, 2, 3, 5, 23, 53]⟩,
  ⟨347579, 2, [2, 7, 11, 37, 61]⟩,
  ⟨379721, 3, [2, 2, 2, 5, 11, 863]⟩,
  ⟨384481, 7, [2, 2, 2, 2, 2, 3, 3, 3, 5, 89]⟩,
  ⟨412891, 3, [2, 3, 5, 13763]⟩,
  ⟨430957, 2, [2, 2, 3, 3, 11971]⟩,
  ⟨459007, 3, [2, 3, 113, 677]⟩,
  ⟨461561, 3, [2, 2, 2, 5, 11, 1049]⟩,
  ⟨467531, 6, [2, 5, 7, 6679]⟩,
  ⟨492103, 23, [2, 3, 3, 3, 13, 701]⟩,
  ⟨510031, 7, [2, 3, 3, 3, 5, 1889]⟩,
  ⟨517243, 2, [2, 3, 11, 17, 461]⟩,
  ⟨522061, 6, [2, 2, 3, 5, 7, 11, 113]⟩,
  ⟨531823, 3, [2, 3, 151, 587]⟩,
  ⟨552787, 5, [2, 3, 13, 19, 373]⟩,
  ⟨552793, 5, [2, 2, 2, 3, 31, 743]⟩,
  ⟨579883, 3, [2, 3, 127, 761]⟩,
  ⟨598303, 5, [2, 3, 3, 43, 773]⟩,
  ⟨627091, 2, [2, 3, 5, 20903]⟩,
  ⟨644557, 6, [2, 2, 3, 11, 19, 257]⟩,
  ⟨684757, 5, [2, 2, 3, 3, 23, 827]⟩,
  ⟨704761, 19, [2, 2, 2, 3, 5, 7, 839]⟩,
  ⟨735307, 5, [2, 3, 11, 13, 857]⟩,
  ⟨762737, 3, [2, 2, 2, 2, 13, 19, 193]⟩,
  ⟨768437, 2, [2, 2, 19, 10111]⟩,
  ⟨788173, 2, [2, 2, 3, 7, 11, 853]⟩,
  ⟨830833, 15, [2, 2, 2, 2, 3, 19, 911]⟩,
  ⟨840241, 14, [2, 2, 2, 2, 3, 3, 3, 5, 389]⟩,
  ⟨866329, 11, [2, 2, 2, 3, 36097]⟩,
  ⟨877531, 2, [2, 3, 5, 29251]⟩,
  ⟨888623, 5, [2, 7, 63473]⟩,
  ⟨927137, 3, [2, 2, 2, 2, 2, 7, 4139]⟩,
  ⟨935063, 5, [2, 467531]⟩,
  ⟨993821, 2, [2, 2, 5, 17, 37, 79]⟩,
  ⟨1080851, 2, [2, 5, 5, 21617]⟩,
  ⟨1084451, 2, [2, 5, 5, 23, 23, 41]⟩,
  ⟨1191373, 6, [2, 2, 3, 7, 13, 1091]⟩,
  ⟨1204507, 5, [2, 3, 3, 61, 1097]⟩,
  ⟨1269193, 10, [2, 2, 2, 3, 52883]⟩,
  ⟨1347967, 6, [2, 3, 3, 74887]⟩,
  ⟨1353733, 5, [2, 2, 3, 97, 1163]⟩,
  ⟨1366861, 6, [2, 2, 3, 5, 11, 19, 109]⟩,
  ⟨1391323, 2, [2, 3, 67, 3461]⟩,
  ⟨1395943, 3, [2, 3, 197, 1181]⟩,
  ⟨1396513, 11, [2, 2, 2, 2, 2, 3, 3, 13, 373]⟩,
  ⟨1424443, 3, [2, 3, 199, 1193]⟩,
  ⟨1482307, 3, [2, 3, 7, 29, 1217]⟩,
  ⟨1535837, 2, [2, 2, 599, 641]⟩,
  ⟨1567117, 6, [2, 2, 3, 3, 101, 431]⟩,
  ⟨1886513, 3, [2, 2, 2, 2, 157, 751]⟩,
  ⟨1940599, 3, [2, 3, 3, 3, 3, 3, 3, 11, 11, 11]⟩,
  ⟨2180921, 3, [2, 2, 2, 5, 7, 7789]⟩,
  ⟨2426789, 2, [2, 2, 7, 13, 59, 113]⟩,
  ⟨2479237, 2, [2, 2, 3, 206603]⟩,
  ⟨2513123, 2, [2, 661, 1901]⟩,
  ⟨2800247, 5, [2, 43, 32561]⟩,
  ⟨2922391, 17, [2, 3, 3, 5, 19, 1709]⟩,
  ⟨2993311, 15, [2, 3, 3, 5, 79, 421]⟩,
  ⟨3044803, 5, [2, 3, 17, 29851]⟩,
  ⟨3264829, 2, [2, 2, 3, 7, 38867]⟩,
  ⟨3482179, 7, [2, 3, 7, 17, 4877]⟩,
  ⟨3500201, 3, [2, 2, 2, 5, 5, 11, 37, 43]⟩,
  ⟨3516001, 14, [2, 2, 2, 2, 2, 3, 5, 5, 5, 293]⟩,
  ⟨3773027, 2, [2, 1886513]⟩,
  ⟨4113721, 7, [2, 2, 2, 3, 3, 3, 5, 13, 293]⟩,
  ⟨5064511, 11, [2, 3, 5, 11, 103, 149]⟩,
  ⟨5076443, 2, [2, 7, 479, 757]⟩,
  ⟨5229043, 26, [2, 3, 7, 13, 61, 157]⟩,
  ⟨5336717, 3, [2, 2, 7, 11, 17327]⟩,
  ⟨5694151, 6, [2, 3, 5, 5, 7, 11, 17, 29]⟩,
  ⟨5926729, 11, [2, 2, 2, 3, 246947]⟩,
  ⟨6038099, 2, [2, 11, 23, 11933]⟩,
  ⟨6718489, 19, [2, 2, 2, 3, 7, 7, 29, 197]⟩,
  ⟨6855971, 2, [2, 5, 11, 62327]⟩,
  ⟨7908811, 2, [2, 3, 5, 7, 13, 2897]⟩,
  ⟨8576317, 5, [2, 2, 3, 3, 7, 34033]⟩,
  ⟨9170881, 19, [2, 2, 2, 2, 2, 2, 3, 5, 41, 233]⟩,
  ⟨11229013, 2, [2, 2, 3, 3, 379, 823]⟩,
  ⟨11552213, 2, [2, 2, 7, 31, 13309]⟩,
  ⟨12865927, 5, [2, 3, 19, 112859]⟩,
  ⟨13718321, 3, [2, 2, 2, 2, 5, 7, 11, 17, 131]⟩,
  ⟨14255627, 5, [2, 7, 11, 92569]⟩,
  ⟨14686393, 10, [2, 2, 2, 3, 7, 19, 43, 107]⟩,
  ⟨14751887, 5, [2, 17, 137, 3167]⟩,
  ⟨14864609, 3, [2, 2, 2, 2, 2, 11, 11, 11, 349]⟩,
  ⟨17396887, 6, [2, 3, 13, 223037]⟩,
  ⟨19587401, 3, [2, 2, 2, 5, 5, 7, 17, 823]⟩,
  ⟨20241187, 2, [2, 3, 7, 17, 28349]⟩,
  ⟨21869777, 3, [2, 2, 2, 2, 1366861]⟩,
  ⟨22199431, 7, [2, 3, 5, 11, 67271]⟩,
  ⟨25646167, 3, [2, 3, 3, 3, 7, 13, 17, 307]⟩,
  ⟨28792661, 2, [2, 2, 5, 13, 37, 41, 73]⟩,
  ⟨35864887, 3, [2, 3, 383, 15607]⟩,
  ⟨37140797, 5, [2, 2, 7, 11, 120587]⟩,
  ⟨39449441, 7, [2, 2, 2, 2, 2, 5, 79, 3121]⟩,
  ⟨43052731, 2, [2, 3, 5, 7, 439, 467]⟩,
  ⟨43355341, 2, [2, 2, 3, 3, 5, 7, 19, 1811]⟩,
  ⟨44236319, 7, [2, 7, 7, 31, 14561]⟩,
  ⟨46753151, 7, [2, 5, 5, 935063]⟩,
  ⟨47691619, 3, [2, 3, 13, 137, 4463]⟩,
  ⟨48037081, 17, [2, 2, 2, 3, 5, 7, 13, 53, 83]⟩,
  ⟨50695283, 2, [2, 11, 67, 163, 211]⟩,
  ⟨52274161, 17, [2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 2689]⟩,
  ⟨53257367, 5, [2, 1531, 17393]⟩,
  ⟨53306107, 3, [2, 3, 7, 1269193]⟩,
  ⟨56277101, 2, [2, 2, 5, 5, 11, 11, 4651]⟩,
  ⟨62060021, 2, [2, 2, 5, 11, 282091]⟩,
  ⟨65946053, 2, [2, 2, 31, 531823]⟩,
  ⟨71732389, 2, [2, 2, 3, 7, 13, 13, 31, 163]⟩,
  ⟨85581973, 5, [2, 2, 3, 3, 7, 479, 709]⟩,
  ⟨87683177, 3, [2, 2, 2, 7, 19, 23, 3583]⟩,
  ⟨92882357, 2, [2, 2, 7, 17, 195131]⟩,
  ⟨95483851, 12, [2, 3, 5, 5, 7, 7, 11, 1181]⟩,
  ⟨111457937, 3, [2, 2, 2, 2, 577, 12073]⟩,
  ⟨113229229, 10, [2, 2, 3, 7, 1347967]⟩,
  ⟨123210869, 2, [2, 2, 11, 2800247]⟩,
  ⟨130298323, 2, [2, 3, 7, 11, 139, 2029]⟩,
  ⟨131892107, 2, [2, 65946053]⟩,
  ⟨136191721, 17, [2, 2, 2, 3, 5, 7, 73, 2221]⟩,
  ⟨141914947, 2, [2, 3, 17, 1391323]⟩,
  ⟨150332843, 2, [2, 11, 73, 93607]⟩,
  ⟨160174771, 3, [2, 3, 5, 7, 762737]⟩,
  ⟨192750517, 2, [2, 2, 3, 3, 3, 3, 3, 3, 7, 7, 19, 71]⟩,
  ⟨201261481, 13, [2, 2, 2, 3, 5, 7, 239597]⟩,
  ⟨203773061, 10, [2, 2, 5, 37, 509, 541]⟩,
  ⟨208097431, 6, [2, 3, 5, 131, 52951]⟩,
  ⟨217869037, 2, [2, 2, 3, 7, 11, 235789]⟩,
  ⟨232096537, 5, [2, 2, 2, 3, 3, 3, 7, 7, 21929]⟩,
  ⟨262209281, 3, [2, 2, 2, 2, 2, 2, 2, 2, 5, 127, 1613]⟩,
  ⟨351837221, 2, [2, 2, 5, 7, 2513123]⟩,
  ⟨363858181, 6, [2, 2, 3, 5, 7, 866329]⟩,
  ⟨568614203, 2, [2, 13, 21869777]⟩,
  ⟨585604027, 2, [2, 3, 3, 3, 7, 61, 109, 233]⟩,
  ⟨745603139, 2, [2, 7, 53257367]⟩,
  ⟨778986167, 5, [2, 7, 31, 607, 2957]⟩,
  ⟨877531001, 3, [2, 2, 2, 5, 5, 5, 877531]⟩,
  ⟨917087137, 5, [2, 2, 2, 2, 2, 3, 7, 7, 19, 31, 331]⟩,
  ⟨934773179, 2, [2, 593, 788173]⟩,
  ⟨947963087, 5, [2, 7, 19, 83, 42937]⟩,
  ⟨996625831, 12, [2, 3, 5, 139, 199, 1201]⟩,
  ⟨1205476469, 2, [2, 2, 7, 43052731]⟩,
  ⟨1214826131, 2, [2, 5, 7, 7, 2479237]⟩,
  ⟨1220002291, 3, [2, 3, 3, 3, 5, 13, 347579]⟩,
  ⟨1361917211, 2, [2, 5, 136191721]⟩,
  ⟨1394714501, 2, [2, 2, 5, 5, 5, 97, 149, 193]⟩,
  ⟨1445413861, 2, [2, 2, 3, 3, 5, 11, 59, 12373]⟩,
  ⟨1676483623, 3, [2, 3, 3, 3, 11, 349, 8087]⟩,
  ⟨1708157531, 2, [2, 5, 109, 1567117]⟩,
  ⟨1723610611, 2, [2, 3, 3, 3, 5, 1193, 5351]⟩,
  ⟨1755062003, 2, [2, 877531001]⟩,
  ⟨2229158741, 3, [2, 2, 5, 111457937]⟩,
  ⟨2666986681, 11, [2, 2, 2, 3, 5, 19, 227, 5153]⟩,
  ⟨2723834423, 5, [2, 1361917211]⟩,
  ⟨2919196853, 3, [2, 2, 11, 13, 643, 7937]⟩,
  ⟨3117376319, 7, [2, 7, 37, 223, 26987]⟩,
  ⟨3276517921, 19, [2, 2, 2, 2, 2, 3, 5, 13, 13, 13, 13, 239]⟩,
  ⟨4338835663, 7, [2, 3, 7, 107, 263, 3671]⟩,
  ⟨4499415031, 3, [2, 3, 5, 11, 41, 41, 8111]⟩,
  ⟨4802611441, 29, [2, 2, 2, 2, 3, 5, 11, 263, 6917]⟩,
  ⟨5908670381, 2, [2, 2, 5, 139, 277, 7673]⟩,
  ⟨7960598843, 2, [2, 7, 568614203]⟩,
  ⟨11078936989, 2, [2, 2, 3, 7, 131892107]⟩,
  ⟨11411291417, 3, [2, 2, 2, 7, 203773061]⟩,
  ⟨11488911589, 2, [2, 2, 3, 3, 3, 7, 11, 37, 37339]⟩,
  ⟨12936304421, 2, [2, 2, 5, 13, 13, 41, 277, 337]⟩,
  ⟨13739597803, 2, [2, 3, 3, 7, 71, 1535837]⟩,
  ⟨15100497917, 2, [2, 2, 7, 31, 17396887]⟩,
  ⟨16656709681, 14, [2, 2, 2, 2, 3, 3, 5, 13, 359, 4957]⟩,
  ⟨17615988547, 5, [2, 3, 13, 137, 401, 4111]⟩,
  ⟨19408913261, 2, [2, 2, 5, 11, 17, 373, 13913]⟩,
  ⟨19481464031, 7, [2, 5, 7, 6287, 44267]⟩,
  ⟨21570026591, 7, [2, 5, 7, 401, 768437]⟩,
  ⟨24903325661, 2, [2, 2, 5, 199, 397, 15761]⟩,
  ⟨26383494491, 2, [2, 5, 15493, 170293]⟩,
  ⟨31130721917, 3, [2, 2, 7, 31, 35864887]⟩,
  ⟨37226181521, 15, [2, 2, 2, 2, 5, 11, 173, 439, 557]⟩,
  ⟨38568967187, 2, [2, 53, 363858181]⟩,
  ⟨39168525373, 11, [2, 2, 3, 23, 141914947]⟩,
  ⟨43713558101, 2, [2, 2, 5, 5, 229, 457, 4177]⟩,
  ⟨52379047267, 2, [2, 3, 7, 13, 31, 61, 97, 523]⟩,
  ⟨52753304641, 19, [2, 2, 2, 2, 2, 2, 3, 5, 89, 479, 1289]⟩,
  ⟨64141071121, 17, [2, 2, 2, 2, 3, 3, 5, 7, 503, 25301]⟩,
  ⟨70671349069, 2, [2, 2, 3, 859, 6855971]⟩,
  ⟨77443438027, 3, [2, 3, 3671, 3516001]⟩,
  ⟨96427561501, 2, [2, 2, 3, 3, 5, 5, 5, 17, 31, 73, 557]⟩,
  ⟨100648118041, 17, [2, 2, 2, 3, 5, 29, 47, 563, 1093]⟩,
  ⟨113588136659, 2, [2, 19, 19, 1009, 155921]⟩,
  ⟨145159381141, 2, [2, 2, 3, 5, 103, 617, 38069]⟩,
  ⟨153436090543, 3, [2, 3, 7, 37, 73, 751, 1801]⟩,
  ⟨197766983233, 10, [2, 2, 2, 2, 2, 2, 3, 3, 7, 13, 3773027]⟩,
  ⟨215227848907, 2, [2, 3, 3, 7, 1708157531]⟩,
  ⟨232611722621, 2, [2, 2, 5, 389, 3767, 7937]⟩,
  ⟨372649725281, 3, [2, 2, 2, 2, 2, 5, 7, 31, 71, 151169]⟩,
  ⟨465900166691, 2, [2, 5, 7, 1123, 5926729]⟩,
  ⟨502628805631, 3, [2, 3, 3, 3, 5, 7, 89, 373, 8011]⟩,
  ⟨802198966531, 2, [2, 3, 5, 13, 61, 61, 552787]⟩,
  ⟨805243954219, 2, [2, 3, 11, 37, 101, 3264829]⟩,
  ⟨1208179545301, 2, [2, 2, 3, 3, 5, 5, 7, 13, 14751887]⟩,
  ⟨1274564409623, 5, [2, 7, 102451, 888623]⟩,
  ⟨1590233913227, 2, [2, 7, 113588136659]⟩,
  ⟨1855860368209, 19, [2, 2, 2, 2, 3, 7, 7, 11, 71732389]⟩,
  ⟨2141993519227, 2, [2, 3, 3, 11, 17, 71, 101, 88741]⟩,
  ⟨2157039208787, 2, [2, 7, 11, 12959, 1080851]⟩,
  ⟨2439757997191, 12, [2, 3, 3, 5, 29, 934773179]⟩,
  ⟨2585122674619, 3, [2, 3, 11, 39168525373]⟩,
  ⟨2891083442729, 3, [2, 2, 2, 13, 37, 251, 2993311]⟩,
  ⟨4242586390571, 6, [2, 5, 11, 38568967187]⟩,
  ⟨4296301150081, 7, [2, 2, 2, 2, 2, 2, 2, 3, 5, 29, 31, 113, 22027]⟩,
  ⟨11016462577051, 2, [2, 3, 3, 5, 5, 7, 31, 103, 149, 7351]⟩,
  ⟨11681692691969, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 1755062003]⟩,
  ⟨15798461357509, 6, [2, 2, 3, 17, 77443438027]⟩,
  ⟨18871143464293, 2, [2, 2, 3, 7, 19, 41, 67, 163, 26407]⟩,
  ⟨24674378796673, 5, [2, 2, 2, 2, 2, 2, 2, 3, 11, 41, 977, 145829]⟩,
  ⟨24837228904511, 11, [2, 5, 11, 131, 1723610611]⟩,
  ⟨24918639887359, 3, [2, 3, 3, 7, 197766983233]⟩,
  ⟨25977783867691, 3, [2, 3, 5, 19, 29, 31, 50695283]⟩,
  ⟨32528030679467, 2, [2, 7, 853, 2723834423]⟩,
  ⟨41284013010997, 15, [2, 2, 3, 7, 17, 211, 5171, 26497]⟩,
  ⟨93115265278967, 5, [2, 7, 499, 1187, 11229013]⟩,
  ⟨126867415853933, 2, [2, 2, 13, 2439757997191]⟩,
  ⟨251059142817757, 14, [2, 2, 3, 3, 3, 7, 13, 43, 251, 1471, 1609]⟩]

def table : Table := #[
  [],
  [(193, ⟨1, 18, [(4, ⟨[1394714501], 1, 0⟩), (6, ⟨[1208179545301], 1, 0⟩), (10, ⟨[644557], 1, 0⟩), (12, ⟨[], 20496159531710402967268271, 73⟩), (16, ⟨[], 1313213303729485733777638349539, 87⟩)], []⟩),
   (257, ⟨1, 13, [(2, ⟨[1087], 1, 0⟩), (6, ⟨[62273, 160174771], 1, 0⟩), (8, ⟨[1087], 1, 0⟩), (10, ⟨[], 54865148032607481054509, 66⟩), (12, ⟨[], 62808687065057200355608963, 74⟩)], []⟩),
   (449, ⟨1, 7, [(2, ⟨[2083], 1, 0⟩)], []⟩),
   (577, ⟨0, 5, [], []⟩),
   (641, ⟨0, 5, [], []⟩),
   (769, ⟨0, 4, [], []⟩),
   (1153, ⟨0, 3, [], []⟩),
   (1217, ⟨0, 3, [(2, ⟨[1482307], 1, 0⟩)], []⟩),
   (1409, ⟨0, 2, [], []⟩),
   (1601, ⟨0, 2, [], []⟩),
   (2113, ⟨0, 2, [], []⟩),
   (6529, ⟨1, 4, [], [(491, 47)]⟩),
   (13441, ⟨0, 1, [], [(26881, 10)]⟩),
   (20161, ⟨0, 1, [], [(613, 5)]⟩),
   (26881, ⟨0, 11, [(1, ⟨[13441], 1, 0⟩), (10, ⟨[], 2940326529998008443733812021851055130676633, 123⟩)], [(67, 157)]⟩),
   (27457, ⟨0, 4, [], [(103, 58)]⟩),
   (37057, ⟨0, 3, [], [(1394714501, 44)]⟩),
   (40897, ⟨0, 1, [], [(881, 10)]⟩),
   (62273, ⟨0, 2, [], [(257, 31)]⟩),
   (147073, ⟨0, 3, [], [(383, 51)]⟩),
   (9170881, ⟨0, 7, [(6, ⟨[], 489297707644466946169672351971881801, 103⟩)], [(139, 139)]⟩),
   (262209281, ⟨1, 4, [(2, ⟨[4296301150081], 1, 0⟩)], [(127, 99)]⟩),
   (52753304641, ⟨0, 1, [], [(479, 19)]⟩),
   (4296301150081, ⟨0, 2, [], [(262209281, 43)]⟩),
   (11681692691969, ⟨0, 1, [], [(53, 39)]⟩),
   (24674378796673, ⟨0, 2, [], [(197, 56)]⟩)],
  [],
  [(67, ⟨187, 34, [(4, ⟨[26881, 761], 1, 0⟩), (6, ⟨[522061, 175897], 1, 0⟩), (12, ⟨[126867415853933], 1, 0⟩), (16, ⟨[443], 2443553221327662287419, 62⟩), (18, ⟨[], 751410597400064602523400427092397, 95⟩), (22, ⟨[], 15141765868890987213265947337790570432357, 116⟩), (24, ⟨[26881], 1, 0⟩), (28, ⟨[], 163044360967198550222223840302868050243276539, 128⟩), (30, ⟨[], 9002315813304505767134633721874848374856778467448319, 151⟩)], []⟩),
   (131, ⟨50, 22, [(2, ⟨[17293], 1, 0⟩), (6, ⟨[211093], 1, 0⟩), (8, ⟨[17293], 1, 0⟩), (10, ⟨[123210869, 1453, 15401], 1, 0⟩), (12, ⟨[], 25061845458479893445539, 65⟩), (16, ⟨[], 7579990718342723909594243943849697, 98⟩), (18, ⟨[], 227811244689105928218120525955174519, 102⟩), (20, ⟨[17293], 1, 0⟩)], []⟩),
   (643, ⟨0, 5, [], []⟩),
   (1091, ⟨0, 3, [(2, ⟨[1191373], 1, 0⟩)], []⟩),
   (1283, ⟨0, 2, [], []⟩),
   (1667, ⟨0, 2, [], []⟩),
   (1987, ⟨0, 3, [], [(647, 14)]⟩),
   (2179, ⟨0, 2, [], []⟩),
   (2243, ⟨0, 2, [], []⟩),
   (10243, ⟨0, 3, [], [(563, 28)]⟩),
   (10627, ⟨0, 5, [(4, ⟨[25977783867691], 1, 0⟩)], [(191, 56)]⟩),
   (11779, ⟨0, 2, [], [(991, 19)]⟩),
   (14083, ⟨1, 6, [], [(30941, 81)]⟩),
   (26371, ⟨0, 6, [], [(2053, 86)]⟩),
   (29251, ⟨0, 3, [], [(19, 32)]⟩),
   (78787, ⟨0, 1, [], [(1223, 1)]⟩),
   (104707, ⟨0, 1, [], [(467, 2)]⟩),
   (1482307, ⟨0, 1, [], [(1217, 1)]⟩),
   (3044803, ⟨0, 4, [], [(19, 75)]⟩),
   (3482179, ⟨0, 3, [], [(2053, 64)]⟩),
   (745603139, ⟨0, 4, [(2, ⟨[], 17933033601040531, 47⟩)], [(137, 91)]⟩),
   (17615988547, ⟨0, 2, [], [(41, 38)]⟩),
   (802198966531, ⟨0, 1, [], [(113, 20)]⟩)],
  [],
  [(197, ⟨0, 18, [(2, ⟨[2053], 1, 0⟩), (4, ⟨[2311], 1, 0⟩), (8, ⟨[2053], 1, 0⟩), (10, ⟨[24674378796673], 1, 0⟩), (12, ⟨[], 3434036198152417405310170981, 80⟩), (14, ⟨[2053], 1, 0⟩), (16, ⟨[], 9685006281551157807362016979, 81⟩)], []⟩),
   (389, ⟨1, 8, [(6, ⟨[148933], 1, 0⟩)], []⟩),
   (709, ⟨0, 15, [(6, ⟨[351837221], 1, 0⟩), (10, ⟨[], 32142180034067960734115528951, 82⟩), (12, ⟨[], 16157263201705316569785928208618341, 99⟩)], [(227, 99)]⟩),
   (773, ⟨1, 4, [(2, ⟨[598303], 1, 0⟩)], []⟩),
   (1093, ⟨0, 3, [], []⟩),
   (1669, ⟨0, 2, [], []⟩),
   (1733, ⟨0, 2, [], []⟩),
   (1861, ⟨0, 2, [], []⟩),
   (2053, ⟨0, 12, [(4, ⟨[26371], 1, 0⟩), (6, ⟨[3482179], 1, 0⟩), (10, ⟨[], 18508517525380638151201411, 73⟩)], [(197, 117)]⟩),
   (2309, ⟨0, 2, [], []⟩),
   (148933, ⟨0, 1, [], [(389, 15)]⟩),
   (1353733, ⟨0, 1, [], [(1163, 2)]⟩),
   (1394714501, ⟨1, 4, [(2, ⟨[37057], 1, 0⟩)], [(193, 105)]⟩),
   (15798461357509, ⟨0, 2, [], [(13, 67)]⟩)],
  [],
  [(71, ⟨258, 18, [(2, ⟨[5113], 1, 0⟩), (8, ⟨[5113], 1, 0⟩), (10, ⟨[], 143554218709131407, 49⟩), (12, ⟨[], 16644106779792822721873, 64⟩), (16, ⟨[], 1769685071205156724258530383, 79⟩)], []⟩),
   (199, ⟨1, 23, [(4, ⟨[22199431], 1, 0⟩), (6, ⟨[883, 11552213], 1, 0⟩), (12, ⟨[], 3876366244480481751001438801, 80⟩), (16, ⟨[], 6079069502027441361285577335138558401, 106⟩), (18, ⟨[], 574551864796631755007804649281198212979, 112⟩), (22, ⟨[], 328004833486485482879405389842082017919181064151, 138⟩)], [(139, 41)]⟩),
   (263, ⟨0, 13, [(4, ⟨[4802611441], 1, 0⟩), (6, ⟨[192750517], 1, 0⟩), (10, ⟨[], 3124914562747294549, 53⟩), (12, ⟨[], 162380835016318135643005373, 76⟩)], []⟩),
   (647, ⟨0, 5, [(2, ⟨[1987, 211], 1, 0⟩)], []⟩),
   (839, ⟨0, 4, [(2, ⟨[704761], 1, 0⟩)], []⟩),
   (967, ⟨1, 4, [], [(97, 10), (1109, 3)]⟩),
   (1031, ⟨0, 3, [], []⟩),
   (1223, ⟨0, 3, [(2, ⟨[78787], 1, 0⟩)], []⟩),
   (1543, ⟨0, 2, [], []⟩),
   (1607, ⟨0, 2, [], []⟩),
   (2311, ⟨0, 11, [], [(197, 102)]⟩),
   (4999, ⟨0, 2, [], [(227, 8)]⟩),
   (67271, ⟨0, 1, [], [(1783, 8)]⟩),
   (75527, ⟨0, 4, [], [(83, 64)]⟩),
   (263047, ⟨0, 1, [], [(401, 13)]⟩),
   (492103, ⟨0, 1, [], [(701, 18)]⟩),
   (5694151, ⟨0, 3, [], [(3931, 57)]⟩),
   (12865927, ⟨0, 3, [], [(13, 59)]⟩),
   (22199431, ⟨0, 6, [], [(199, 141)]⟩)],
  [],
  [(73, ⟨220, 23, [(4, ⟨[28792661], 1, 0⟩), (6, ⟨[153436090543], 1, 0⟩), (10, ⟨[461561, 3323], 1, 0⟩), (12, ⟨[], 23220132047135956749181, 65⟩), (16, ⟨[], 4813218291433505544005977993, 80⟩), (18, ⟨[], 3514000717681733693029076371283563, 97⟩), (22, ⟨[], 99791439254898834712459730799116101807103, 119⟩)], []⟩),
   (137, ⟨58, 19, [(6, ⟨[745603139], 1, 0⟩), (10, ⟨[], 2346320474383711003267, 62⟩), (12, ⟨[], 44038088983707871820318461, 74⟩), (16, ⟨[], 8859813646194068340402291825431, 89⟩), (18, ⟨[], 291173513911804236660449587340421782827, 111⟩)], []⟩),
   (457, ⟨0, 7, [(4, ⟨[43713558101], 1, 0⟩), (6, ⟨[1590233913227], 1, 0⟩)], []⟩),
   (521, ⟨0, 6, [(2, ⟨[283], 1, 0⟩)], []⟩),
   (1033, ⟨0, 3, [], []⟩),
   (1097, ⟨1, 3, [(2, ⟨[1204507], 1, 0⟩)], []⟩),
   (1289, ⟨1, 2, [], [(79, 1)]⟩),
   (1481, ⟨0, 2, [], []⟩),
   (1609, ⟨0, 2, [], []⟩),
   (1801, ⟨0, 2, [], []⟩),
   (1993, ⟨0, 2, [], []⟩),
   (14281, ⟨0, 3, [], [(727, 37)]⟩),
   (63113, ⟨0, 2, [], [(241, 31)]⟩),
   (92041, ⟨0, 3, [], [(191, 45)]⟩),
   (379721, ⟨0, 2, [], [(223, 37)]⟩),
   (19587401, ⟨0, 2, [], [(727, 48)]⟩)],
  [],
  [(139, ⟨21, 24, [(4, ⟨[9170881], 1, 0⟩), (6, ⟨[87683177, 2857], 1, 0⟩), (10, ⟨[199], 13627953404099290499, 55⟩), (12, ⟨[6449], 8124954544332435409289, 63⟩), (16, ⟨[], 19560165178137036206087495923461281, 99⟩), (18, ⟨[], 901961697868223571689299543525526039, 104⟩), (22, ⟨[], 6133854690300195978932877329503506178292181307, 133⟩)], []⟩),
   (331, ⟨1, 10, [(6, ⟨[2180921], 1, 0⟩)], []⟩),
   (523, ⟨0, 6, [(4, ⟨[3491], 1, 0⟩)], []⟩),
   (587, ⟨0, 5, [(2, ⟨[631], 1, 0⟩)], []⟩),
   (907, ⟨0, 3, [], []⟩),
   (971, ⟨0, 3, [(2, ⟨[919], 1, 0⟩)], []⟩),
   (1163, ⟨0, 3, [(2, ⟨[1353733], 1, 0⟩)], []⟩),
   (1291, ⟨0, 3, [], [(1063, 1)]⟩),
   (1483, ⟨0, 2, [], []⟩),
   (1867, ⟨0, 2, [], []⟩),
   (1931, ⟨0, 2, [], []⟩),
   (2251, ⟨0, 2, [], []⟩),
   (3019, ⟨1, 9, [(6, ⟨[21570026591], 1, 0⟩)], [(239, 93)]⟩),
   (8011, ⟨1, 10, [(6, ⟨[], 709205509254418541, 51⟩)], [(89, 126)]⟩),
   (8971, ⟨0, 3, [], [(409, 29)]⟩),
   (735307, ⟨0, 1, [], [(857, 11)]⟩),
   (7908811, ⟨0, 3, [], [(31, 47)]⟩),
   (14255627, ⟨0, 1, [], [(439, 11)]⟩),
   (95483851, ⟨0, 4, [], [(233, 80)]⟩),
   (215227848907, ⟨0, 2, [], [(229, 67)]⟩),
   (1590233913227, ⟨0, 1, [], [(457, 4)]⟩)],
  [],
  [(13, ⟨1954, 34, [(4, ⟨[30941], 1, 0⟩), (6, ⟨[5229043], 1, 0⟩), (10, ⟨[18041, 859], 1, 0⟩), (12, ⟨[264031], 1, 0⟩), (16, ⟨[15798461357509], 1, 0⟩), (18, ⟨[12865927], 1, 0⟩), (22, ⟨[], 2519545342349331183143, 62⟩), (24, ⟨[30941], 1, 0⟩), (28, ⟨[], 846041103974872866961, 60⟩), (30, ⟨[], 8170509011431363408568150369, 81⟩)], []⟩),
   (269, ⟨81, 2, [], []⟩),
   (397, ⟨0, 8, [(4, ⟨[24903325661], 1, 0⟩), (6, ⟨[927137], 1, 0⟩)], []⟩),
   (461, ⟨0, 7, [(2, ⟨[571], 1, 0⟩), (6, ⟨[], 9619414659135667, 46⟩)], []⟩),
   (653, ⟨0, 5, [], []⟩),
   (1229, ⟨0, 3, [], []⟩),
   (1549, ⟨0, 2, [], []⟩),
   (1613, ⟨0, 2, [], []⟩),
   (1741, ⟨0, 2, [], []⟩),
   (1933, ⟨0, 2, [], []⟩),
   (1997, ⟨0, 2, [], []⟩),
   (17293, ⟨0, 10, [(4, ⟨[232611722621, 384481], 1, 0⟩), (6, ⟨[], 26745280894946221262915443, 73⟩)], [(131, 135)]⟩),
   (522061, ⟨0, 9, [], [(67, 152)]⟩),
   (644557, ⟨0, 4, [], [(193, 59)]⟩),
   (1191373, ⟨0, 1, [], [(1091, 4)]⟩),
   (5336717, ⟨1, 5, [(2, ⟨[70671349069], 1, 0⟩), (4, ⟨[], 811141785630879065603160541, 78⟩)], [(23, 103)]⟩),
   (43355341, ⟨0, 2, [], [(271, 48)]⟩),
   (70671349069, ⟨0, 2, [], [(5336717, 58)]⟩)],
  [],
  [(79, ⟨194, 22, [(4, ⟨[39449441], 1, 0⟩), (6, ⟨[2017], 1, 0⟩), (10, ⟨[5479], 1750258119644519, 44⟩), (12, ⟨[], 4603776500495323586917, 62⟩), (16, ⟨[], 22632301735946234172923888087, 82⟩), (18, ⟨[], 14548564098806166089741452511749681, 99⟩)], []⟩),
   (271, ⟨0, 12, [(6, ⟨[43355341], 1, 0⟩), (10, ⟨[], 1047564066355114845263, 61⟩)], []⟩),
   (463, ⟨0, 7, [(4, ⟨[52274161], 1, 0⟩)], []⟩),
   (719, ⟨1, 4, [(2, ⟨[1063], 1, 0⟩)], []⟩),
   (911, ⟨0, 16, [(2, ⟨[830833], 1, 0⟩), (8, ⟨[830833], 1, 0⟩), (10, ⟨[], 5882825302415039208094793083, 80⟩), (12, ⟨[], 506685755999483649233531029001, 86⟩)], [(19, 126)]⟩),
   (1039, ⟨0, 3, [], []⟩),
   (1103, ⟨0, 3, [], []⟩),
   (1231, ⟨0, 3, [], []⟩),
   (1423, ⟨0, 2, [], []⟩),
   (1487, ⟨0, 2, [], []⟩),
   (1871, ⟨0, 2, [], []⟩),
   (1999, ⟨0, 2, [], []⟩),
   (2063, ⟨0, 2, [], []⟩),
   (510031, ⟨0, 3, [], [(349, 41)]⟩),
   (947963087, ⟨1, 2, [], [(227, 60)]⟩),
   (4338835663, ⟨0, 4, [], [(181, 99)]⟩)],
  [],
  [(17, ⟨1514, 15, [(2, ⟨[307], 1, 0⟩), (4, ⟨[88741], 1, 0⟩), (6, ⟨[25646167], 1, 0⟩), (8, ⟨[307], 1, 0⟩), (10, ⟨[2141993519227], 1, 0⟩), (12, ⟨[2919196853], 1, 0⟩), (14, ⟨[307], 1, 0⟩)], []⟩),
   (337, ⟨0, 10, [(4, ⟨[12936304421], 1, 0⟩)], []⟩),
   (401, ⟨0, 8, [(6, ⟨[263047], 1, 0⟩)], []⟩),
   (593, ⟨1, 5, [(2, ⟨[2161], 1, 0⟩), (4, ⟨[56277101], 1, 0⟩)], []⟩),
   (977, ⟨0, 3, [], []⟩),
   (1297, ⟨0, 2, [], []⟩),
   (1361, ⟨0, 2, [], []⟩),
   (1489, ⟨0, 2, [], []⟩),
   (1553, ⟨0, 2, [], []⟩),
   (1873, ⟨0, 2, [], []⟩),
   (2129, ⟨0, 2, [], []⟩),
   (183569, ⟨1, 2, [], [(191, 35)]⟩),
   (292561, ⟨0, 7, [(6, ⟨[], 688306226466406670842286517497, 86⟩)], [(23, 112)]⟩),
   (37226181521, ⟨0, 1, [], [(439, 29)]⟩),
   (64141071121, ⟨0, 1, [], [(503, 16)]⟩),
   (1855860368209, ⟨0, 2, [], [(37, 52)]⟩)],
  [],
  [(19, ⟨1262, 34, [(4, ⟨[911], 1, 0⟩), (6, ⟨[70841], 1, 0⟩), (10, ⟨[62060021], 1, 0⟩), (12, ⟨[599, 29251], 1, 0⟩), (16, ⟨[3044803], 1, 0⟩), (18, ⟨[], 109912203092239643840221, 66⟩), (22, ⟨[], 22032686660724825185699, 64⟩), (24, ⟨[911], 1, 0⟩), (28, ⟨[], 49020077085866095408697255245043, 92⟩), (30, ⟨[], 243270318891483838103593381595151809701, 111⟩)], []⟩),
   (83, ⟨188, 20, [(2, ⟨[367], 1, 0⟩), (4, ⟨[48037081], 1, 0⟩), (6, ⟨[11411291417], 1, 0⟩), (8, ⟨[367], 1, 0⟩), (10, ⟨[75527], 1, 0⟩), (12, ⟨[1396513], 1, 0⟩), (14, ⟨[367], 1, 0⟩), (16, ⟨[], 1221859590609954454331, 61⟩), (18, ⟨[], 443158482123528695131558369, 77⟩)], []⟩),
   (211, ⟨2, 17, [(10, ⟨[], 3693170746409441903, 53⟩), (12, ⟨[], 59728461534428847978185603, 74⟩), (16, ⟨[], 473657018821793557815477348357239, 94⟩)], [(647, 8)]⟩),
   (467, ⟨1, 7, [(2, ⟨[11503], 1, 0⟩), (6, ⟨[104707], 1, 0⟩)], []⟩),
   (659, ⟨0, 5, [(2, ⟨[33457], 1, 0⟩), (4, ⟨[993821], 1, 0⟩)], []⟩),
   (787, ⟨0, 4, [], []⟩),
   (1171, ⟨0, 3, [], []⟩),
   (1427, ⟨0, 2, [], []⟩),
   (1619, ⟨0, 2, [], []⟩),
   (1747, ⟨0, 2, [], []⟩),
   (1811, ⟨0, 2, [], []⟩),
   (2003, ⟨1, 3, [(2, ⟨[38971], 1, 0⟩)], [(89, 14)]⟩),
   (2131, ⟨0, 2, [], []⟩),
   (4051, ⟨0, 2, [], [(797, 13)]⟩),
   (4691, ⟨1, 2, [], [(59, 19)]⟩),
   (627091, ⟨0, 7, [(6, ⟨[], 2096940470909067558575566985954393, 96⟩)], [(107, 119)]⟩),
   (6038099, ⟨0, 4, [], [(43, 68)]⟩),
   (130298323, ⟨0, 2, [], [(277, 45)]⟩),
   (1214826131, ⟨0, 4, [(2, ⟨[5881], 1, 0⟩)], [(107, 105)]⟩),
   (2157039208787, ⟨0, 2, [], [(283, 75)]⟩)],
  [],
  [(149, ⟨46, 18, [(4, ⟨[2861, 691], 1, 0⟩), (6, ⟨[11016462577051], 1, 0⟩), (10, ⟨[], 81042426245204504653, 57⟩), (12, ⟨[], 120547934639675608922684101, 75⟩), (16, ⟨[], 59416196556663663338167408436938801, 101⟩)], []⟩),
   (277, ⟨1, 12, [(4, ⟨[5908670381], 1, 0⟩), (6, ⟨[130298323], 1, 0⟩), (10, ⟨[], 39837637452925553691341, 65⟩)], []⟩),
   (661, ⟨0, 5, [], []⟩),
   (853, ⟨0, 4, [], []⟩),
   (1109, ⟨1, 3, [(2, ⟨[967], 1, 0⟩)], []⟩),
   (1237, ⟨0, 3, [], []⟩),
   (1301, ⟨0, 2, [], []⟩),
   (1429, ⟨0, 2, [], []⟩),
   (1493, ⟨0, 2, [], []⟩),
   (1621, ⟨1, 6, [], [(307, 48)]⟩),
   (1877, ⟨0, 2, [], []⟩),
   (2069, ⟨0, 2, [], []⟩),
   (3541, ⟨0, 11, [(6, ⟨[], 1971869752912886480347, 61⟩), (10, ⟨[], 310014446590939523050939797006548711, 103⟩)], [(59, 121)]⟩),
   (6037, ⟨0, 3, [], [(509, 33)]⟩),
   (14869, ⟨0, 1, [], [(479, 1)]⟩),
   (51157, ⟨0, 3, [], [(37140797, 36)]⟩),
   (128341, ⟨0, 6, [], [(70841, 86)]⟩),
   (211093, ⟨0, 7, [], [(131, 107)]⟩),
   (684757, ⟨0, 1, [], [(827, 12)]⟩),
   (11552213, ⟨1, 2, [], [(199, 47)]⟩),
   (28792661, ⟨0, 5, [], [(73, 115)]⟩),
   (85581973, ⟨0, 7, [], [(991, 159)]⟩),
   (2229158741, ⟨0, 1, [], [(607, 6)]⟩),
   (43713558101, ⟨0, 1, [], [(457, 22)]⟩),
   (145159381141, ⟨0, 3, [], [(617, 104)]⟩),
   (1208179545301, ⟨0, 3, [], [(193, 89)]⟩)],
  [],
  [(23, ⟨1025, 29, [(4, ⟨[292561], 1, 0⟩), (6, ⟨[5336717], 1, 0⟩), (12, ⟨[47691619], 1, 0⟩), (16, ⟨[], 62246266355102810647, 57⟩), (18, ⟨[], 1593054163875287385497, 61⟩), (22, ⟨[], 1597216194112486480522357, 70⟩), (24, ⟨[292561], 1, 0⟩), (28, ⟨[], 346361707161442899450733625059757, 94⟩)], []⟩),
   (151, ⟨11, 23, [(6, ⟨[7960598843, 1499], 1, 0⟩), (10, ⟨[14864609], 1, 0⟩), (12, ⟨[], 141451988078598368963321713, 76⟩), (16, ⟨[], 73538851834886948286116255722820417, 101⟩), (18, ⟨[], 551384202790942883219906855223948809, 103⟩), (22, ⟨[], 159764764739136995908858213297392839887603, 119⟩)], []⟩),
   (599, ⟨1, 12, [(6, ⟨[], 46268622795238201, 48⟩), (10, ⟨[], 2200420115771923410745843, 70⟩)], [(19, 60)]⟩),
   (727, ⟨1, 13, [(4, ⟨[19587401, 14281], 1, 0⟩), (6, ⟨[19481464031], 1, 0⟩), (12, ⟨[], 37383924394683041135267816627, 83⟩)], [(181, 12), (281, 76)]⟩),
   (919, ⟨0, 4, [], [(971, 7)]⟩),
   (983, ⟨0, 3, [(2, ⟨[9391], 1, 0⟩)], []⟩),
   (1303, ⟨0, 3, [], [(359, 4)]⟩),
   (1367, ⟨0, 2, [], []⟩),
   (1559, ⟨0, 2, [], []⟩),
   (1879, ⟨0, 2, [], []⟩),
   (30103, ⟨1, 9, [(4, ⟨[4651], 1, 0⟩), (6, ⟨[], 242624280173460781009, 59⟩)], [(173, 121)]⟩),
   (2922391, ⟨0, 1, [], [(1709, 7)]⟩),
   (25646167, ⟨0, 2, [], [(17, 37)]⟩),
   (208097431, ⟨0, 1, [], [(547, 11)]⟩),
   (1274564409623, ⟨1, 3, [(2, ⟨[1220002291], 1, 0⟩)], [(307, 89)]⟩)],
  [],
  [(89, ⟨155, 22, [(2, ⟨[8011], 1, 0⟩), (4, ⟨[691], 1, 0⟩), (6, ⟨[502628805631], 1, 0⟩), (8, ⟨[8011], 1, 0⟩), (12, ⟨[2003], 29785404613009501, 47⟩), (14, ⟨[8011], 1, 0⟩), (16, ⟨[], 38319879329876787695150038009, 83⟩), (18, ⟨[], 124144491546329200451312931487339291, 102⟩), (20, ⟨[8011], 1, 0⟩)], []⟩),
   (281, ⟨1, 12, [(2, ⟨[727], 1, 0⟩), (8, ⟨[727], 1, 0⟩), (10, ⟨[], 3080431016586387089431411, 71⟩)], []⟩),
   (409, ⟨0, 8, [(4, ⟨[8971], 1, 0⟩), (6, ⟨[15919], 1, 0⟩)], []⟩),
   (601, ⟨0, 5, [], []⟩),
   (857, ⟨0, 4, [(2, ⟨[735307], 1, 0⟩)], []⟩),
   (1049, ⟨0, 3, [(2, ⟨[439], 1, 0⟩)], []⟩),
   (1433, ⟨0, 2, [], []⟩),
   (1753, ⟨0, 2, [], []⟩),
   (2137, ⟨0, 2, [], []⟩),
   (3673, ⟨0, 1, [], [(1151, 2)]⟩),
   (5209, ⟨0, 2, [], [(433, 9)]⟩),
   (28057, ⟨0, 10, [(4, ⟨[26383494491], 1, 0⟩)], [(167, 141)]⟩),
   (175897, ⟨0, 1, [], [(67, 16)]⟩),
   (552793, ⟨0, 1, [], [(743, 16)]⟩),
   (6718489, ⟨0, 2, [], [(293, 40)]⟩),
   (48037081, ⟨0, 5, [], [(83, 103)]⟩),
   (232096537, ⟨0, 2, [], [(311, 34)]⟩),
   (11411291417, ⟨0, 3, [(2, ⟨[156841], 1, 0⟩)], [(83, 90)]⟩),
   (100648118041, ⟨0, 1, [], [(563, 10)]⟩)],
  [],
  [(283, ⟨1, 16, [(4, ⟨[5064511], 1, 0⟩), (6, ⟨[2157039208787], 1, 0⟩), (10, ⟨[13718321], 1, 0⟩), (12, ⟨[], 128034808568577646348913, 67⟩)], [(521, 32)]⟩),
   (347, ⟨1, 9, [(4, ⟨[46753151], 1, 0⟩), (6, ⟨[44236319], 1, 0⟩)], []⟩),
   (859, ⟨0, 4, [], [(13, 5)]⟩),
   (1051, ⟨0, 9, [], [(307, 57)]⟩),
   (1307, ⟨0, 2, [], []⟩),
   (1499, ⟨1, 2, [], [(151, 4)]⟩),
   (1627, ⟨0, 2, [], []⟩),
   (2011, ⟨0, 2, [], []⟩),
   (2203, ⟨0, 2, [], []⟩),
   (2267, ⟨0, 2, [], []⟩),
   (3931, ⟨0, 11, [(6, ⟨[5694151], 1, 0⟩), (10, ⟨[], 881334826022584328370949542112654661, 104⟩)], [(617, 122)]⟩),
   (412891, ⟨0, 4, [], [(293, 56)]⟩),
   (1204507, ⟨0, 1, [], [(1097, 3)]⟩),
   (5076443, ⟨1, 2, [], [(223, 45)]⟩),
   (26383494491, ⟨0, 3, [], [(28057, 83)]⟩),
   (11016462577051, ⟨0, 3, [], [(149, 87)]⟩)],
  [],
  [(29, ⟨902, 2, [], []⟩),
   (157, ⟨43, 17, [(6, ⟨[1205476469], 1, 0⟩), (10, ⟨[], 321910472390668481, 50⟩), (12, ⟨[], 17363110560953191417787977, 73⟩), (16, ⟨[], 137141688616858069571325203831551601, 102⟩)], []⟩),
   (349, ⟨0, 9, [(4, ⟨[510031], 1, 0⟩), (6, ⟨[], 1812169199976451, 44⟩)], []⟩),
   (541, ⟨0, 6, [], [(86143, 6)]⟩),
   (733, ⟨0, 4, [], []⟩),
   (797, ⟨1, 4, [(2, ⟨[4051], 1, 0⟩)], []⟩),
   (1117, ⟨0, 3, [], []⟩),
   (1181, ⟨0, 3, [(2, ⟨[1395943], 1, 0⟩)], []⟩),
   (1373, ⟨0, 2, [], []⟩),
   (1693, ⟨0, 4, [], [(1259, 23)]⟩),
   (1949, ⟨0, 2, [], []⟩),
   (2141, ⟨0, 2, [], []⟩),
   (2269, ⟨0, 2, [], []⟩),
   (30941, ⟨1, 8, [(2, ⟨[14083, 433], 1, 0⟩)], [(13, 111)]⟩),
   (233437, ⟨1, 5, [(4, ⟨[4113721], 1, 0⟩)], [(367, 83)]⟩),
   (993821, ⟨0, 1, [], [(659, 2)]⟩),
   (11078936989, ⟨0, 1, [], [(991, 12)]⟩),
   (24903325661, ⟨0, 1, [], [(397, 31)]⟩),
   (96427561501, ⟨0, 1, [], [(557, 10)]⟩),
   (251059142817757, ⟨0, 2, [], [(251, 56)]⟩)],
  [],
  [(31, ⟨704, 30, [(6, ⟨[917087137], 1, 0⟩), (10, ⟨[150332843], 1, 0⟩), (12, ⟨[7908811, 2426789], 1, 0⟩), (16, ⟨[], 751670559138758105956097, 69⟩), (18, ⟨[571], 88770666332610762169, 57⟩), (22, ⟨[], 667110388134976008804624141476513, 95⟩), (28, ⟨[], 157239352376340524231485994405813969, 102⟩)], []⟩),
   (223, ⟨0, 15, [(6, ⟨[5076443, 1709, 491], 1, 0⟩), (10, ⟨[379721, 1676483623], 1, 0⟩), (12, ⟨[], 192301713437249830660141039, 76⟩)], []⟩),
   (479, ⟨1, 6, [(2, ⟨[5347], 1, 0⟩), (4, ⟨[52753304641], 1, 0⟩)], []⟩),
   (607, ⟨0, 5, [(4, ⟨[2229158741], 1, 0⟩)], []⟩),
   (863, ⟨0, 4, [], []⟩),
   (991, ⟨1, 24, [(6, ⟨[85581973, 11078936989], 1, 0⟩), (12, ⟨[11779], 76245442970561142995885817173227, 92⟩), (16, ⟨[], 447252277644063885250270822477529928428173, 121⟩), (18, ⟨[], 4453801665849590448512230498737182143291673202554399, 150⟩), (22, ⟨[], 4463475802162202365730165345008683689093228430965524623320729, 176⟩)], [(113, 205)]⟩),
   (1439, ⟨0, 2, [], []⟩),
   (1567, ⟨0, 2, [], []⟩),
   (1759, ⟨0, 2, [], []⟩),
   (1823, ⟨0, 2, [], []⟩),
   (1951, ⟨0, 6, [], [(113, 52)]⟩),
   (2143, ⟨0, 2, [], []⟩),
   (2207, ⟨0, 2, [], []⟩),
   (5023, ⟨0, 1, [], [(953, 7)]⟩),
   (264031, ⟨0, 5, [], [(13, 81)]⟩),
   (598303, ⟨0, 1, [], [(773, 14)]⟩),
   (44236319, ⟨0, 1, [], [(347, 24)]⟩),
   (19481464031, ⟨0, 2, [], [(727, 67)]⟩),
   (21570026591, ⟨0, 1, [], [(3019, 32)]⟩)],
  [],
  [(97, ⟨152, 18, [(6, ⟨[20241187, 967], 1, 0⟩), (10, ⟨[], 837197335075000483, 52⟩), (12, ⟨[], 8224356155341457, 46⟩), (16, ⟨[], 62065212901958868055012327674641, 92⟩)], []⟩),
   (353, ⟨0, 9, [(2, ⟨[6577], 1, 0⟩), (4, ⟨[4201], 1, 0⟩), (6, ⟨[], 1940350890330343, 44⟩), (8, ⟨[6577], 1, 0⟩)], []⟩),
   (673, ⟨1, 5, [(4, ⟨[192811], 1, 0⟩)], []⟩),
   (929, ⟨1, 3, [(2, ⟨[5503], 1, 0⟩)], []⟩),
   (1249, ⟨0, 3, [], []⟩),
   (1697, ⟨0, 2, [], []⟩),
   (1889, ⟨0, 2, [], []⟩),
   (2017, ⟨0, 11, [(10, ⟨[], 4419297420801248089593523, 71⟩)], [(79, 100)]⟩),
   (2081, ⟨0, 2, [], []⟩),
   (2273, ⟨0, 2, [], []⟩),
   (8353, ⟨0, 3, [], [(87683177, 35)]⟩),
   (13537, ⟨0, 4, [], [(419, 45)]⟩),
   (30241, ⟨0, 1, [], [(10303, 14)]⟩),
   (384481, ⟨0, 1, [], [(17293, 5)]⟩),
   (927137, ⟨0, 1, [], [(397, 14)]⟩),
   (1396513, ⟨0, 3, [], [(83, 52)]⟩),
   (14864609, ⟨0, 4, [], [(151, 90)]⟩),
   (39449441, ⟨0, 5, [(2, ⟨[140521], 1, 0⟩)], [(79, 113)]⟩),
   (917087137, ⟨0, 4, [], [(31, 119)]⟩),
   (3276517921, ⟨0, 3, [], [(239, 77)]⟩),
   (372649725281, ⟨1, 2, [], [(10303, 77)]⟩)],
  [],
  [(163, ⟨27, 19, [(6, ⟨[18871143464293], 1, 0⟩), (10, ⟨[], 579189657172292026411, 60⟩), (12, ⟨[], 353935270032444417543418921, 77⟩), (16, ⟨[], 1045385229073696091726753742628399, 95⟩), (18, ⟨[], 6638186796150908519200060724906649994573, 115⟩)], []⟩),
   (227, ⟨1, 15, [(2, ⟨[709], 1, 0⟩), (4, ⟨[2666986681], 1, 0⟩), (6, ⟨[947963087, 4999], 1, 0⟩), (8, ⟨[709], 1, 0⟩), (10, ⟨[517243], 1, 0⟩), (12, ⟨[], 63305062436853931201, 57⟩), (14, ⟨[709], 1, 0⟩)], []⟩),
   (419, ⟨1, 8, [(2, ⟨[13537], 1, 0⟩), (4, ⟨[996625831], 1, 0⟩), (6, ⟨[7603], 1, 0⟩)], []⟩),
   (547, ⟨1, 6, [(4, ⟨[208097431], 1, 0⟩)], []⟩),
   (739, ⟨0, 4, [], []⟩),
   (1123, ⟨0, 3, [], []⟩),
   (1187, ⟨0, 3, [], []⟩),
   (1571, ⟨0, 2, [], []⟩),
   (1699, ⟨0, 2, [], []⟩),
   (2083, ⟨0, 5, [], [(449, 40)]⟩),
   (2531, ⟨0, 8, [(6, ⟨[], 262981074155234889637, 59⟩)], [(107, 78)]⟩),
   (3491, ⟨0, 2, [], [(523, 14)]⟩),
   (5347, ⟨0, 4, [], [(479, 36)]⟩),
   (32099, ⟨0, 4, [], [(167, 59)]⟩),
   (1084451, ⟨0, 1, [], [(6577, 10)]⟩),
   (20241187, ⟨0, 3, [], [(97, 69)]⟩),
   (47691619, ⟨0, 3, [], [(23, 76)]⟩),
   (52379047267, ⟨0, 3, [], [(61, 98)]⟩),
   (465900166691, ⟨0, 3, [(2, ⟨[], 434995922491317607327, 59⟩)], [(179, 91)]⟩)],
  [],
  [(37, ⟨595, 23, [(6, ⟨[37140797], 1, 0⟩), (10, ⟨[1855860368209, 2663], 1, 0⟩), (12, ⟨[], 6765811783780036261, 54⟩), (16, ⟨[], 20685514809952653407837, 64⟩), (18, ⟨[], 17359221971967836881896586927, 82⟩), (22, ⟨[], 692212272557557726349195515994581, 95⟩)], []⟩),
   (101, ⟨105, 24, [(2, ⟨[10303], 1, 0⟩), (6, ⟨[15100497917], 1, 0⟩), (8, ⟨[10303], 1, 0⟩), (10, ⟨[2585122674619], 1, 0⟩), (12, ⟨[2891083442729], 1, 0⟩), (16, ⟨[], 495524866683236613273561451103, 86⟩), (18, ⟨[], 170902383709652215219813338051451, 93⟩), (20, ⟨[10303], 1, 0⟩), (22, ⟨[], 2674814932656234398364682705905741356866709, 123⟩)], []⟩),
   (229, ⟨0, 15, [(6, ⟨[215227848907], 1, 0⟩), (10, ⟨[], 398341412240537151131351, 68⟩), (12, ⟨[], 20889421999306008742479178021, 82⟩)], []⟩),
   (293, ⟨1, 11, [(2, ⟨[86143], 1, 0⟩), (4, ⟨[412891], 1, 0⟩), (6, ⟨[6718489], 1, 0⟩), (8, ⟨[86143], 1, 0⟩), (10, ⟨[], 210988204328838971959, 59⟩)], []⟩),
   (421, ⟨0, 8, [], []⟩),
   (613, ⟨1, 5, [(4, ⟨[20161], 1, 0⟩)], []⟩),
   (677, ⟨0, 5, [(2, ⟨[459007], 1, 0⟩), (4, ⟨[1901], 1, 0⟩)], []⟩),
   (997, ⟨0, 3, [], []⟩),
   (1061, ⟨0, 3, [], []⟩),
   (1381, ⟨0, 2, [], []⟩),
   (1637, ⟨0, 2, [], []⟩),
   (2213, ⟨0, 2, [], []⟩),
   (19301, ⟨0, 9, [(6, ⟨[], 1782803049176515245950183, 70⟩)], [(167, 126)]⟩),
   (88741, ⟨0, 3, [], [(17, 45)]⟩),
   (2426789, ⟨0, 2, [], [(31, 42)]⟩),
   (351837221, ⟨0, 3, [(2, ⟨[], 1135682848007707, 43⟩)], [(709, 79)]⟩),
   (1445413861, ⟨0, 5, [], [(1723, 122)]⟩),
   (11488911589, ⟨0, 2, [], [(233, 65)]⟩),
   (12936304421, ⟨0, 2, [], [(337, 44)]⟩),
   (18871143464293, ⟨0, 3, [], [(163, 90)]⟩)],
  [],
  [(103, ⟨66, 29, [(6, ⟨[585604027], 1, 0⟩), (10, ⟨[24837228904511, 27457], 1, 0⟩), (12, ⟨[313], 4599804903375193615897, 62⟩), (16, ⟨[], 9531993265696373376448650946993, 90⟩), (18, ⟨[], 1719123581448138027562643544243028633, 105⟩), (22, ⟨[], 382096079363662483730835826588152283, 103⟩), (28, ⟨[], 1493658648664006489393998788649990081056477, 122⟩)], []⟩),
   (167, ⟨1, 21, [(2, ⟨[28057], 1, 0⟩), (4, ⟨[19301], 1, 0⟩), (6, ⟨[31130721917], 1, 0⟩), (8, ⟨[28057], 1, 0⟩), (10, ⟨[32099, 1940599], 1, 0⟩), (12, ⟨[], 473375783427855652553947921, 77⟩), (14, ⟨[28057], 1, 0⟩), (16, ⟨[], 67575223230561311592283823, 75⟩), (18, ⟨[], 10268449314768133715916636356439123166297, 116⟩), (20, ⟨[28057], 1, 0⟩)], []⟩),
   (359, ⟨1, 9, [(4, ⟨[16656709681], 1, 0⟩), (6, ⟨[4019, 1303], 1, 0⟩)], []⟩),
   (487, ⟨0, 6, [], []⟩),
   (743, ⟨0, 4, [(2, ⟨[552793], 1, 0⟩)], []⟩),
   (1063, ⟨1, 5, [(4, ⟨[1291], 1, 0⟩)], [(719, 17)]⟩),
   (1319, ⟨0, 2, [], []⟩),
   (1447, ⟨0, 2, [], []⟩),
   (1511, ⟨0, 2, [], []⟩),
   (1831, ⟨0, 2, [], []⟩),
   (2087, ⟨0, 2, [], []⟩),
   (2663, ⟨0, 2, [], [(37, 13)]⟩),
   (5479, ⟨0, 3, [], [(79, 31)]⟩),
   (9511, ⟨0, 1, [], [(569, 9)]⟩),
   (1395943, ⟨0, 1, [], [(1181, 2)]⟩),
   (996625831, ⟨0, 1, [], [(419, 27)]⟩),
   (1676483623, ⟨0, 1, [], [(223, 2)]⟩)],
  [],
  [(41, ⟨481, 30, [(2, ⟨[1723], 1, 0⟩), (6, ⟨[113229229], 1, 0⟩), (8, ⟨[1723], 1, 0⟩), (10, ⟨[4499415031], 1, 0⟩), (12, ⟨[17615988547, 110969, 11831], 1, 0⟩), (16, ⟨[], 65353006687519380705093457, 75⟩), (18, ⟨[], 8759939737000245511941799, 72⟩), (20, ⟨[1723], 1, 0⟩), (22, ⟨[], 10919610054116823386575609431067, 90⟩), (26, ⟨[1723], 1, 0⟩), (28, ⟨[], 71613420061852753096102806653829320929859, 118⟩)], []⟩),
   (233, ⟨1, 15, [(4, ⟨[95483851], 1, 0⟩), (6, ⟨[11488911589], 1, 0⟩), (10, ⟨[], 20592037022359530080981, 64⟩), (12, ⟨[], 8906195099362022915492443, 72⟩)], []⟩),
   (617, ⟨0, 16, [(2, ⟨[3931], 1, 0⟩), (4, ⟨[145159381141], 1, 0⟩), (8, ⟨[3931], 1, 0⟩), (12, ⟨[], 38592181531151807801943457426099, 91⟩), (14, ⟨[3931], 1, 0⟩)], [(113, 98)]⟩),
   (809, ⟨0, 4, [], []⟩),
   (937, ⟨0, 3, [], []⟩),
   (1129, ⟨0, 3, [], []⟩),
   (1193, ⟨1, 3, [(2, ⟨[1424443], 1, 0⟩)], []⟩),
   (1321, ⟨0, 2, [], []⟩),
   (2089, ⟨0, 2, [], []⟩),
   (2153, ⟨0, 2, [], []⟩),
   (2281, ⟨0, 2, [], []⟩),
   (2857, ⟨1, 4, [], [(139, 37)]⟩),
   (4201, ⟨0, 4, [], [(353, 40)]⟩),
   (15401, ⟨0, 1, [], [(131, 1)]⟩),
   (140521, ⟨0, 4, [], [(39449441, 63)]⟩),
   (156841, ⟨0, 2, [], [(11411291417, 24)]⟩),
   (3500201, ⟨0, 5, [(2, ⟨[28411], 1, 0⟩)], [(43, 100)]⟩),
   (87683177, ⟨1, 4, [(2, ⟨[8353], 1, 0⟩)], [(139, 88)]⟩),
   (201261481, ⟨0, 5, [], [(691, 120)]⟩),
   (2891083442729, ⟨0, 2, [], [(101, 75)]⟩)],
  [],
  [(43, ⟨490, 23, [(4, ⟨[3500201], 1, 0⟩), (10, ⟨[6038099], 1, 0⟩), (12, ⟨[], 40911050578149780601, 57⟩), (16, ⟨[], 216177342546567307679383, 67⟩), (18, ⟨[], 99175288689375807257, 58⟩), (22, ⟨[], 884148445987561332939645066201750893, 104⟩)], []⟩),
   (107, ⟨99, 22, [(4, ⟨[627091], 1, 0⟩), (6, ⟨[1214826131], 1, 0⟩), (10, ⟨[2531], 1, 0⟩), (12, ⟨[], 17354493736051281660371, 64⟩), (16, ⟨[], 298001434996696772340986314384801, 94⟩), (18, ⟨[], 1458367844971174212254357, 70⟩)], []⟩),
   (491, ⟨1, 8, [(2, ⟨[6529], 1, 0⟩)], [(223, 12)]⟩),
   (619, ⟨0, 5, [], []⟩),
   (683, ⟨1, 4, [], []⟩),
   (811, ⟨0, 5, [], [(941, 8)]⟩),
   (1259, ⟨1, 5, [(2, ⟨[1693], 1, 0⟩)], [(113, 23)]⟩),
   (1451, ⟨0, 2, [], []⟩),
   (1579, ⟨0, 2, [], []⟩),
   (2027, ⟨0, 2, [], []⟩),
   (4651, ⟨0, 6, [], [(30103, 62)]⟩),
   (95531, ⟨0, 7, [(6, ⟨[], 1805462172200657056568965897, 79⟩)], [(173, 106)]⟩),
   (192811, ⟨0, 1, [], [(673, 1)]⟩),
   (579883, ⟨0, 2, [], [(761, 38)]⟩),
   (150332843, ⟨0, 4, [(2, ⟨[840241], 1, 0⟩)], [(31, 99)]⟩),
   (13739597803, ⟨0, 1, [], [(317, 32)]⟩),
   (805243954219, ⟨0, 2, [], [(59, 74)]⟩),
   (4242586390571, ⟨0, 2, [], [(61, 74)]⟩),
   (25977783867691, ⟨0, 1, [], [(10627, 5)]⟩),
   (32528030679467, ⟨0, 3, [(2, ⟨[], 1058072779884378909726083557, 78⟩)], [(313, 92)]⟩)],
  [],
  [(109, ⟨88, 23, [(4, ⟨[24061], 1, 0⟩), (6, ⟨[53306107], 1, 0⟩), (10, ⟨[9967], 23971944503021153, 47⟩), (12, ⟨[], 2838707974206810175409941, 71⟩), (16, ⟨[], 400706797255068758036954693985521, 94⟩), (18, ⟨[], 2664128404134007786366568953129253, 97⟩), (22, ⟨[], 17292468164115937822775139251397028589, 108⟩)], []⟩),
   (173, ⟨16, 19, [(2, ⟨[30103], 1, 0⟩), (4, ⟨[95531], 1, 0⟩), (6, ⟨[8576317], 1, 0⟩), (8, ⟨[30103], 1, 0⟩), (10, ⟨[], 1050148826719336195721, 61⟩), (12, ⟨[], 4604380875173944579871833, 71⟩), (14, ⟨[30103], 1, 0⟩), (16, ⟨[], 576601210794774030777521445754267, 95⟩), (18, ⟨[], 12135078677104344006949726606153368979, 107⟩)], []⟩),
   (557, ⟨1, 6, [(4, ⟨[96427561501], 1, 0⟩)], []⟩),
   (877, ⟨0, 4, [], []⟩),
   (941, ⟨0, 3, [(2, ⟨[811], 1, 0⟩)], []⟩),
   (1069, ⟨0, 3, [], []⟩),
   (1453, ⟨0, 4, [], [(131, 24)]⟩),
   (1709, ⟨1, 3, [(2, ⟨[2922391], 1, 0⟩)], [(223, 14)]⟩),
   (1901, ⟨0, 2, [], [(677, 1)]⟩),
   (2029, ⟨0, 2, [], []⟩),
   (2221, ⟨0, 2, [], []⟩),
   (2861, ⟨0, 8, [(2, ⟨[430957], 1, 0⟩), (6, ⟨[], 548604002128702866067, 60⟩)], [(149, 75)]⟩),
   (19501, ⟨0, 3, [], [(503, 34)]⟩),
   (60589, ⟨0, 1, [], [(887, 10)]⟩),
   (430957, ⟨0, 4, [], [(2861, 62)]⟩),
   (56277101, ⟨0, 1, [], [(593, 7)]⟩),
   (113229229, ⟨0, 5, [], [(41, 129)]⟩),
   (217869037, ⟨0, 2, [], [(443, 51)]⟩),
   (5908670381, ⟨0, 2, [], [(277, 61)]⟩),
   (19408913261, ⟨0, 2, [], [(373, 36)]⟩),
   (126867415853933, ⟨0, 3, [(2, ⟨[], 98744424573342927503113021, 75⟩)], [(67, 132)]⟩)],
  [],
  [(47, ⟨548, 2, [], []⟩),
   (239, ⟨1, 14, [(2, ⟨[3019], 1, 0⟩), (4, ⟨[3276517921], 1, 0⟩), (8, ⟨[3019], 1, 0⟩), (10, ⟨[], 26550464126812634441687, 65⟩), (12, ⟨[], 1505656684590852648797983, 70⟩)], []⟩),
   (367, ⟨1, 22, [(6, ⟨[233437, 92882357], 1, 0⟩), (10, ⟨[1783], 24928392738061853664119, 65⟩), (12, ⟨[], 112954068984392784784168156157, 84⟩), (16, ⟨[], 454406051013462760838522105594576896399, 112⟩), (18, ⟨[], 14627635688583596304904549227422284256181294097, 134⟩)], [(83, 116)]⟩),
   (431, ⟨0, 7, [(6, ⟨[1009], 1, 0⟩)], []⟩),
   (751, ⟨0, 4, [], []⟩),
   (1327, ⟨0, 2, [], []⟩),
   (1583, ⟨0, 2, [], []⟩),
   (2287, ⟨0, 2, [], []⟩),
   (9391, ⟨0, 1, [], [(983, 7)]⟩),
   (9967, ⟨0, 3, [], [(109, 37)]⟩),
   (11503, ⟨0, 3, [], [(467, 38)]⟩),
   (15919, ⟨0, 1, [], [(409, 12)]⟩),
   (153436090543, ⟨0, 3, [], [(73, 102)]⟩)],
  [],
  [(113, ⟨14, 32, [(2, ⟨[991], 1, 0⟩), (8, ⟨[991], 1, 0⟩), (10, ⟨[617], 555085255645420259, 51⟩), (12, ⟨[68147, 1951, 802198966531], 1, 0⟩), (16, ⟨[1259], 566356365970842946503877118579, 86⟩), (18, ⟨[], 9104841786285852222140180721263281123, 107⟩), (22, ⟨[], 1484520425576434196455942238665054573307722183, 131⟩), (26, ⟨[991], 1, 0⟩), (28, ⟨[], 3090699901812715724400209560241181333420642869189106280381, 167⟩), (30, ⟨[], 126897578926837836285743652330288245808515076516642116058473, 171⟩)], []⟩),
   (241, ⟨1, 14, [(6, ⟨[63113, 3117376319], 1, 0⟩), (10, ⟨[], 13625956967612438879, 55⟩), (12, ⟨[], 1698257678577380445298567, 70⟩)], []⟩),
   (433, ⟨0, 7, [(6, ⟨[5209], 1, 0⟩)], [(30941, 1)]⟩),
   (881, ⟨0, 4, [(2, ⟨[40897], 1, 0⟩)], []⟩),
   (1009, ⟨0, 4, [], [(431, 8)]⟩),
   (1201, ⟨0, 3, [], []⟩),
   (1777, ⟨0, 2, [], []⟩),
   (2161, ⟨0, 4, [], [(593, 25)]⟩),
   (6449, ⟨0, 2, [], [(139, 19)]⟩),
   (6577, ⟨1, 5, [(4, ⟨[1084451], 1, 0⟩)], [(353, 57)]⟩),
   (33457, ⟨0, 2, [], [(659, 21)]⟩),
   (830833, ⟨0, 7, [(6, ⟨[], 328914448003502041859441764822572343, 103⟩)], [(911, 135)]⟩),
   (840241, ⟨0, 3, [], [(150332843, 45)]⟩),
   (13718321, ⟨0, 2, [], [(283, 42)]⟩),
   (52274161, ⟨0, 1, [], [(463, 21)]⟩),
   (4802611441, ⟨0, 3, [], [(263, 67)]⟩),
   (16656709681, ⟨0, 2, [], [(359, 38)]⟩)],
  [],
  [(179, ⟨10, 19, [(6, ⟨[465900166691], 1, 0⟩), (10, ⟨[], 1476506973452541937787, 61⟩), (12, ⟨[], 13773436437177678648842599, 73⟩), (16, ⟨[], 8614271778343053099690062630693, 89⟩), (18, ⟨[], 35792133474583554973841412894654212574781, 117⟩)], []⟩),
   (307, ⟨1, 17, [(4, ⟨[1051, 1621], 1, 0⟩), (6, ⟨[1274564409623], 1, 0⟩), (10, ⟨[], 12135499643725165489, 55⟩), (12, ⟨[], 20390887542170848365521, 64⟩), (16, ⟨[], 22053675034602274485575902995876173, 99⟩)], [(17, 53)]⟩),
   (499, ⟨0, 6, [], []⟩),
   (563, ⟨0, 6, [(2, ⟨[10243], 1, 0⟩), (4, ⟨[100648118041], 1, 0⟩)], []⟩),
   (691, ⟨1, 19, [(6, ⟨[201261481], 1, 0⟩), (10, ⟨[], 24854751785966517721989384461, 82⟩), (12, ⟨[], 11867671737515078848413213281823433, 99⟩), (16, ⟨[], 6107647843075281563923824418421953565086099, 124⟩), (18, ⟨[], 1291914609293426832775792841959712034923417907022909, 148⟩)], [(89, 113), (149, 26)]⟩),
   (883, ⟨0, 12, [(10, ⟨[], 12542130584817661821301955131, 81⟩)], [(199, 79)]⟩),
   (947, ⟨0, 3, [], []⟩),
   (1459, ⟨0, 2, [], []⟩),
   (1523, ⟨0, 2, [], []⟩),
   (1907, ⟨0, 2, [], []⟩),
   (2099, ⟨0, 2, [], []⟩),
   (4019, ⟨0, 2, [], [(359, 17)]⟩),
   (5107, ⟨0, 6, [], [(311, 67)]⟩),
   (7603, ⟨0, 2, [], [(419, 10)]⟩),
   (68147, ⟨1, 4, [], [(113, 64)]⟩),
   (5229043, ⟨0, 5, [(4, ⟨[], 4951217315114730776265551, 71⟩)], [(13, 104)]⟩),
   (160174771, ⟨0, 1, [], [(257, 22)]⟩),
   (1220002291, ⟨0, 1, [], [(1274564409623, 8)]⟩)],
  [],
  [(53, ⟨388, 19, [(6, ⟨[778986167], 1, 0⟩), (10, ⟨[], 178250690949465223, 50⟩), (12, ⟨[11681692691969], 1, 0⟩), (16, ⟨[], 121936356626073149, 49⟩), (18, ⟨[], 48462152114082501880441639027, 83⟩)], []⟩),
   (181, ⟨0, 20, [(6, ⟨[4338835663], 1, 0⟩), (10, ⟨[727], 52198426022458982993, 57⟩), (12, ⟨[], 1243222805588133145313080453, 78⟩), (16, ⟨[], 1334330052880007782765169510725896497, 105⟩), (18, ⟨[], 43713986862401934971169718340891095138399, 118⟩)], []⟩),
   (373, ⟨1, 9, [(4, ⟨[19408913261], 1, 0⟩), (6, ⟨[93115265278967], 1, 0⟩)], []⟩),
   (757, ⟨0, 12, [(10, ⟨[], 695253001351430256034674463, 78⟩)], [(59, 78)]⟩),
   (821, ⟨0, 4, [], []⟩),
   (1013, ⟨0, 3, [(2, ⟨[14071], 1, 0⟩)], []⟩),
   (1973, ⟨0, 2, [], []⟩),
   (2293, ⟨0, 2, [], []⟩),
   (62060021, ⟨0, 4, [], [(19, 101)]⟩),
   (92882357, ⟨1, 2, [], [(367, 53)]⟩),
   (123210869, ⟨1, 2, [], [(131, 54)]⟩),
   (192750517, ⟨0, 2, [], [(263, 51)]⟩),
   (1205476469, ⟨0, 3, [(2, ⟨[], 1453173518518184431, 52⟩)], [(157, 80)]⟩),
   (2919196853, ⟨0, 1, [], [(17, 12)]⟩),
   (41284013010997, ⟨0, 1, [], [(571, 31)]⟩)],
  [],
  [(311, ⟨1, 10, [(2, ⟨[5107], 1, 0⟩), (6, ⟨[232096537], 1, 0⟩), (8, ⟨[5107], 1, 0⟩)], []⟩),
   (439, ⟨1, 8, [(4, ⟨[37226181521], 1, 0⟩), (6, ⟨[14255627], 1, 0⟩)], [(1049, 5)]⟩),
   (503, ⟨0, 6, [(2, ⟨[19501], 1, 0⟩), (4, ⟨[64141071121], 1, 0⟩)], []⟩),
   (631, ⟨0, 8, [], [(587, 26)]⟩),
   (823, ⟨0, 4, [], []⟩),
   (887, ⟨0, 3, [(2, ⟨[60589], 1, 0⟩)], []⟩),
   (1399, ⟨0, 2, [], []⟩),
   (1783, ⟨0, 5, [(4, ⟨[67271], 1, 0⟩)], [(367, 36)]⟩),
   (1847, ⟨0, 2, [], []⟩),
   (2039, ⟨0, 2, [], []⟩),
   (11831, ⟨1, 2, [], [(41, 25)]⟩),
   (14071, ⟨0, 1, [], [(1013, 6)]⟩),
   (1940599, ⟨0, 2, [], [(167, 23)]⟩),
   (778986167, ⟨0, 3, [(2, ⟨[], 606819449156338057, 51⟩)], [(53, 73)]⟩),
   (4499415031, ⟨0, 4, [], [(41, 107)]⟩),
   (93115265278967, ⟨0, 1, [], [(373, 18)]⟩)],
  [],
  [(313, ⟨0, 18, [(6, ⟨[32528030679467], 1, 0⟩), (10, ⟨[], 45496715226775242238997, 65⟩), (12, ⟨[], 68230482393564369051965163217, 83⟩), (16, ⟨[], 8513323650861412285292940499857514436561, 116⟩)], [(103, 58)]⟩),
   (569, ⟨1, 5, [(4, ⟨[9511], 1, 0⟩)], []⟩),
   (761, ⟨1, 6, [(2, ⟨[579883], 1, 0⟩)], [(67, 23)]⟩),
   (953, ⟨1, 3, [(2, ⟨[5023], 1, 0⟩)], []⟩),
   (1657, ⟨0, 2, [], []⟩),
   (1721, ⟨0, 2, [], []⟩),
   (1913, ⟨0, 2, [], []⟩),
   (2297, ⟨0, 2, [], []⟩),
   (5113, ⟨1, 9, [(6, ⟨[14686393], 1, 0⟩)], [(71, 99)]⟩),
   (5881, ⟨0, 4, [], [(1214826131, 45)]⟩),
   (18041, ⟨0, 6, [], [(13, 83)]⟩),
   (70841, ⟨1, 8, [(2, ⟨[128341], 1, 0⟩)], [(19, 118)]⟩),
   (110969, ⟨0, 2, [], [(41, 33)]⟩),
   (461561, ⟨0, 4, [], [(73, 62)]⟩),
   (704761, ⟨0, 1, [], [(839, 12)]⟩),
   (2180921, ⟨0, 2, [], [(331, 28)]⟩),
   (4113721, ⟨0, 1, [], [(233437, 11)]⟩),
   (14686393, ⟨0, 2, [], [(5113, 30)]⟩),
   (2666986681, ⟨0, 3, [], [(227, 83)]⟩)],
  [],
  [(59, ⟨313, 23, [(2, ⟨[3541], 1, 0⟩), (6, ⟨[757, 4691], 1, 0⟩), (8, ⟨[3541], 1, 0⟩), (10, ⟨[805243954219], 1, 0⟩), (12, ⟨[], 1809873235795386729241, 61⟩), (16, ⟨[], 361353204962363828785531, 68⟩), (18, ⟨[], 133697756407027732618836578191, 84⟩), (20, ⟨[3541], 1, 0⟩), (22, ⟨[], 3510560793849907751974626892589, 88⟩)], []⟩),
   (251, ⟨0, 14, [(2, ⟨[1471], 1, 0⟩), (6, ⟨[251059142817757], 1, 0⟩), (8, ⟨[1471], 1, 0⟩), (10, ⟨[], 996485371546731729076261, 69⟩), (12, ⟨[], 62779574892815645663533519513, 83⟩)], []⟩),
   (379, ⟨0, 9, [], []⟩),
   (443, ⟨1, 12, [(6, ⟨[217869037], 1, 0⟩), (10, ⟨[], 4648227196802681694379, 62⟩)], [(67, 46)]⟩),
   (571, ⟨1, 10, [(6, ⟨[41284013010997], 1, 0⟩)], [(31, 2), (461, 39)]⟩),
   (827, ⟨1, 4, [(2, ⟨[684757], 1, 0⟩)], []⟩),
   (1019, ⟨0, 3, [], []⟩),
   (1531, ⟨0, 2, [], []⟩),
   (1723, ⟨1, 16, [(4, ⟨[1445413861], 1, 0⟩), (10, ⟨[], 1767667399325495343379133, 70⟩), (12, ⟨[], 55226652022619479793648525108175427, 100⟩)], [(41, 150)]⟩),
   (1787, ⟨0, 2, [], []⟩),
   (1979, ⟨0, 2, [], []⟩),
   (3323, ⟨1, 2, [], [(73, 16)]⟩),
   (4091, ⟨0, 1, [], [(86143, 1)]⟩),
   (28411, ⟨0, 4, [], [(3500201, 57)]⟩),
   (38971, ⟨0, 1, [], [(2003, 5)]⟩),
   (517243, ⟨0, 2, [], [(227, 36)]⟩),
   (1424443, ⟨0, 1, [], [(1193, 1)]⟩),
   (53306107, ⟨0, 5, [(4, ⟨[], 8074355653340698936673238920201, 89⟩)], [(109, 112)]⟩),
   (585604027, ⟨0, 6, [(4, ⟨[], 44869290061550428223518235328061, 92⟩)], [(103, 148)]⟩),
   (7960598843, ⟨0, 4, [(2, ⟨[], 63371133947133537493, 57⟩)], [(151, 116)]⟩),
   (2141993519227, ⟨0, 1, [], [(17, 21)]⟩),
   (2585122674619, ⟨0, 3, [], [(101, 88)]⟩)],
  [],
  [(61, ⟨297, 23, [(6, ⟨[52379047267], 1, 0⟩), (10, ⟨[4242586390571], 1, 0⟩), (12, ⟨[], 2698588123869212594293, 62⟩), (16, ⟨[], 362759437743508955104646759, 77⟩), (18, ⟨[], 607127818287731321660577427051, 86⟩), (22, ⟨[], 40957844886377442763169709027626155549, 109⟩)], []⟩),
   (317, ⟨1, 10, [(6, ⟨[13739597803], 1, 0⟩)], []⟩),
   (509, ⟨1, 6, [(2, ⟨[6037], 1, 0⟩)], []⟩),
   (701, ⟨1, 4, [(2, ⟨[492103], 1, 0⟩)], []⟩),
   (829, ⟨0, 4, [], []⟩),
   (1021, ⟨0, 3, [], []⟩),
   (1213, ⟨0, 3, [], []⟩),
   (1277, ⟨0, 2, [], []⟩),
   (1597, ⟨0, 2, [], []⟩),
   (1789, ⟨0, 2, [], []⟩),
   (2237, ⟨0, 2, [], []⟩),
   (24061, ⟨0, 9, [(6, ⟨[], 1750240756974145601201, 61⟩)], [(109, 125)]⟩),
   (8576317, ⟨0, 4, [], [(173, 91)]⟩),
   (37140797, ⟨0, 4, [(2, ⟨[51157], 1, 0⟩)], [(37, 86)]⟩),
   (15100497917, ⟨0, 4, [(2, ⟨[], 228025037356421836807, 59⟩)], [(101, 115)]⟩),
   (31130721917, ⟨0, 4, [(2, ⟨[], 1990436931425263, 44⟩)], [(167, 112)]⟩),
   (232611722621, ⟨1, 2, [], [(17293, 76)]⟩)],
  [],
  [(127, ⟨79, 19, [(4, ⟨[262209281], 1, 0⟩), (10, ⟨[], 47834644354838156839, 57⟩), (12, ⟨[], 17745074512381246528093441, 73⟩), (16, ⟨[], 4616286038541669433183364625464321, 97⟩), (18, ⟨[], 74456077515638586287814488044114033537, 110⟩)], []⟩),
   (191, ⟨1, 18, [(6, ⟨[10627, 183569], 1, 0⟩), (10, ⟨[], 64955127378814706256961, 66⟩), (12, ⟨[92041], 1, 0⟩), (16, ⟨[], 3153651086937051299292748168322873857, 106⟩)], []⟩),
   (383, ⟨1, 8, [(2, ⟨[147073], 1, 0⟩), (6, ⟨[24918639887359], 1, 0⟩)], []⟩),
   (1087, ⟨0, 11, [(6, ⟨[], 1651113709150307137, 52⟩), (10, ⟨[], 381890583129299203178561, 68⟩)], [(257, 85)]⟩),
   (1151, ⟨1, 3, [(2, ⟨[3673], 1, 0⟩)], []⟩),
   (1279, ⟨0, 2, [], []⟩),
   (1471, ⟨0, 11, [(10, ⟨[], 4532707776990342372167053, 71⟩)], [(251, 88)]⟩),
   (1663, ⟨0, 2, [], []⟩),
   (2111, ⟨0, 2, [], []⟩),
   (2239, ⟨0, 2, [], []⟩),
   (5503, ⟨0, 2, [], [(929, 8)]⟩),
   (10303, ⟨1, 11, [(4, ⟨[372649725281, 30241], 1, 0⟩), (6, ⟨[], 9419343444813078071359, 63⟩), (10, ⟨[], 13479666657447977494975605754806702753473, 116⟩)], [(101, 141)]⟩),
   (86143, ⟨0, 5, [(4, ⟨[541, 4091], 1, 0⟩)], [(293, 72)]⟩),
   (459007, ⟨0, 2, [], [(677, 20)]⟩),
   (5064511, ⟨0, 5, [], [(283, 91)]⟩),
   (46753151, ⟨0, 2, [], [(347, 41)]⟩),
   (3117376319, ⟨0, 1, [], [(241, 29)]⟩),
   (502628805631, ⟨0, 3, [], [(89, 101)]⟩),
   (24837228904511, ⟨0, 2, [], [(103, 63)]⟩),
   (24918639887359, ⟨0, 1, [], [(383, 16)]⟩)]]

def known := lucasRows.map LucasRow.prime

def excluded := Nat.factorialBinarySplitting 32768 * (keys table).prod

lemma small_divides (p : ℕ) (hp : 0 < p) (hle : p ≤ 32768) : p ∣ excluded := by
  unfold excluded
  rw [← Nat.factorial_eq_factorialBinarySplitting]
  exact dvd_mul_of_dvd_left (Nat.dvd_factorial hp hle) _

lemma key_divides (p : ℕ) (hp : p ∈ keys table) : p ∣ excluded :=
  dvd_mul_of_dvd_right (List.dvd_prod hp) _

lemma checked_primes : chainOK [2] lucasRows = true := by decide +kernel

lemma known_prime : ∀ q ∈ known, Nat.Prime q :=
  chain_sound lucasRows [2] (by intro p hp; simpa using (List.mem_singleton.mp hp ▸ Nat.prime_two : p.Prime))
    checked_primes

lemma coverage : (List.range 2333).all (smallOK table 1155) = true := by decide +kernel

lemma checked_rows : (keys table).all (rowOK table known 1155 18000 134 excluded) = true := by decide +kernel

lemma checked_budget : ((keys table).map (weight table)).sum = 12736 := by decide +kernel

lemma final_inequality : (2:ℕ)^(12736+134)*10^1500 < 2^18000 := by
  rw [show 12736+134=12870 by decide, ← binpow 12870 (2:ℕ), ← binpow 1500 (10:ℕ), ← binpow 18000 (2:ℕ)]
  decide

theorem four_prime_divisor {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500) :
    ¬ n.Coprime 1155 := by
  apply cover_bound known_prime (by decide : Nat.Coprime 2 1155) (by decide : 2 ≤ 2333)
    _ coverage checked_rows (by decide : 2 ≤ 32768) _ small_divides key_divides
    checked_budget final_inequality ho hn hs
  · rw [← binpow 18000 (2333:ℕ), ← binpow 18000 (2333-1:ℕ)]
    decide
  · rw [show 8*18000=144000 by decide, ← binpow 144000 (32768:ℕ), ← binpow 144000 (32768-1:ℕ)]
    decide

end OddPerfectFour

namespace OddPerfectWith13
open SmallPrimeLedger ResidualBound

private def lucasPage0 : List LucasRow := [
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩]

private def lucasPage1 : List LucasRow := [
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨149, 2, [2, 2, 37]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨167, 5, [2, 83]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨227, 2, [2, 113]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨239, 7, [2, 7, 17]⟩,
  ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨263, 5, [2, 131]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨271, 6, [2, 3, 3, 3, 5]⟩,
  ⟨277, 5, [2, 2, 3, 23]⟩,
  ⟨281, 3, [2, 2, 2, 5, 7]⟩,
  ⟨283, 3, [2, 3, 47]⟩,
  ⟨293, 2, [2, 2, 73]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨311, 17, [2, 5, 31]⟩,
  ⟨313, 10, [2, 2, 2, 3, 13]⟩,
  ⟨317, 2, [2, 2, 79]⟩]

private def lucasPage2 : List LucasRow := [
  ⟨331, 3, [2, 3, 5, 11]⟩,
  ⟨337, 10, [2, 2, 2, 2, 3, 7]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨349, 2, [2, 2, 3, 29]⟩,
  ⟨353, 3, [2, 2, 2, 2, 2, 11]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨367, 6, [2, 3, 61]⟩,
  ⟨373, 2, [2, 2, 3, 31]⟩,
  ⟨379, 2, [2, 3, 3, 3, 7]⟩,
  ⟨383, 5, [2, 191]⟩,
  ⟨389, 2, [2, 2, 97]⟩,
  ⟨397, 5, [2, 2, 3, 3, 11]⟩,
  ⟨401, 3, [2, 2, 2, 2, 5, 5]⟩,
  ⟨409, 21, [2, 2, 2, 3, 17]⟩,
  ⟨419, 2, [2, 11, 19]⟩,
  ⟨421, 2, [2, 2, 3, 5, 7]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨439, 15, [2, 3, 73]⟩,
  ⟨443, 2, [2, 13, 17]⟩,
  ⟨449, 3, [2, 2, 2, 2, 2, 2, 7]⟩,
  ⟨457, 13, [2, 2, 2, 3, 19]⟩,
  ⟨461, 2, [2, 2, 5, 23]⟩,
  ⟨463, 3, [2, 3, 7, 11]⟩,
  ⟨467, 2, [2, 233]⟩,
  ⟨479, 13, [2, 239]⟩,
  ⟨487, 3, [2, 3, 3, 3, 3, 3]⟩,
  ⟨491, 2, [2, 5, 7, 7]⟩,
  ⟨499, 7, [2, 3, 83]⟩,
  ⟨503, 5, [2, 251]⟩,
  ⟨509, 2, [2, 2, 127]⟩,
  ⟨521, 3, [2, 2, 2, 5, 13]⟩]

private def lucasPage3 : List LucasRow := [
  ⟨523, 2, [2, 3, 3, 29]⟩,
  ⟨541, 2, [2, 2, 3, 3, 3, 5]⟩,
  ⟨547, 2, [2, 3, 7, 13]⟩,
  ⟨557, 2, [2, 2, 139]⟩,
  ⟨563, 2, [2, 281]⟩,
  ⟨569, 3, [2, 2, 2, 71]⟩,
  ⟨571, 3, [2, 3, 5, 19]⟩,
  ⟨577, 5, [2, 2, 2, 2, 2, 2, 3, 3]⟩,
  ⟨593, 3, [2, 2, 2, 2, 37]⟩,
  ⟨599, 7, [2, 13, 23]⟩,
  ⟨607, 3, [2, 3, 101]⟩,
  ⟨613, 2, [2, 2, 3, 3, 17]⟩,
  ⟨617, 3, [2, 2, 2, 7, 11]⟩,
  ⟨619, 2, [2, 3, 103]⟩,
  ⟨631, 3, [2, 3, 3, 5, 7]⟩,
  ⟨641, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩,
  ⟨643, 11, [2, 3, 107]⟩,
  ⟨647, 5, [2, 17, 19]⟩,
  ⟨653, 2, [2, 2, 163]⟩,
  ⟨659, 2, [2, 7, 47]⟩,
  ⟨661, 2, [2, 2, 3, 5, 11]⟩,
  ⟨673, 5, [2, 2, 2, 2, 2, 3, 7]⟩,
  ⟨677, 2, [2, 2, 13, 13]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨691, 3, [2, 3, 5, 23]⟩,
  ⟨701, 2, [2, 2, 5, 5, 7]⟩,
  ⟨709, 2, [2, 2, 3, 59]⟩,
  ⟨727, 5, [2, 3, 11, 11]⟩,
  ⟨733, 6, [2, 2, 3, 61]⟩,
  ⟨739, 3, [2, 3, 3, 41]⟩,
  ⟨743, 5, [2, 7, 53]⟩,
  ⟨751, 3, [2, 3, 5, 5, 5]⟩]

private def lucasPage4 : List LucasRow := [
  ⟨757, 2, [2, 2, 3, 3, 3, 7]⟩,
  ⟨761, 6, [2, 2, 2, 5, 19]⟩,
  ⟨769, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨773, 2, [2, 2, 193]⟩,
  ⟨797, 2, [2, 2, 199]⟩,
  ⟨811, 3, [2, 3, 3, 3, 3, 5]⟩,
  ⟨821, 2, [2, 2, 5, 41]⟩,
  ⟨823, 3, [2, 3, 137]⟩,
  ⟨827, 2, [2, 7, 59]⟩,
  ⟨829, 2, [2, 2, 3, 3, 23]⟩,
  ⟨839, 11, [2, 419]⟩,
  ⟨853, 2, [2, 2, 3, 71]⟩,
  ⟨857, 3, [2, 2, 2, 107]⟩,
  ⟨859, 2, [2, 3, 11, 13]⟩,
  ⟨863, 5, [2, 431]⟩,
  ⟨877, 2, [2, 2, 3, 73]⟩,
  ⟨881, 3, [2, 2, 2, 2, 5, 11]⟩,
  ⟨883, 2, [2, 3, 3, 7, 7]⟩,
  ⟨887, 5, [2, 443]⟩,
  ⟨907, 2, [2, 3, 151]⟩,
  ⟨911, 17, [2, 5, 7, 13]⟩,
  ⟨937, 5, [2, 2, 2, 3, 3, 13]⟩,
  ⟨941, 2, [2, 2, 5, 47]⟩,
  ⟨947, 2, [2, 11, 43]⟩,
  ⟨967, 5, [2, 3, 7, 23]⟩,
  ⟨977, 3, [2, 2, 2, 2, 61]⟩,
  ⟨983, 5, [2, 491]⟩,
  ⟨991, 6, [2, 3, 3, 5, 11]⟩,
  ⟨997, 7, [2, 2, 3, 83]⟩,
  ⟨1009, 11, [2, 2, 2, 2, 3, 3, 7]⟩,
  ⟨1013, 3, [2, 2, 11, 23]⟩,
  ⟨1031, 14, [2, 5, 103]⟩]

private def lucasPage5 : List LucasRow := [
  ⟨1039, 3, [2, 3, 173]⟩,
  ⟨1049, 3, [2, 2, 2, 131]⟩,
  ⟨1051, 7, [2, 3, 5, 5, 7]⟩,
  ⟨1063, 3, [2, 3, 3, 59]⟩,
  ⟨1069, 6, [2, 2, 3, 89]⟩,
  ⟨1087, 3, [2, 3, 181]⟩,
  ⟨1091, 2, [2, 5, 109]⟩,
  ⟨1093, 5, [2, 2, 3, 7, 13]⟩,
  ⟨1097, 3, [2, 2, 2, 137]⟩,
  ⟨1103, 5, [2, 19, 29]⟩,
  ⟨1109, 2, [2, 2, 277]⟩,
  ⟨1123, 2, [2, 3, 11, 17]⟩,
  ⟨1129, 11, [2, 2, 2, 3, 47]⟩,
  ⟨1151, 17, [2, 5, 5, 23]⟩,
  ⟨1163, 5, [2, 7, 83]⟩,
  ⟨1171, 2, [2, 3, 3, 5, 13]⟩,
  ⟨1181, 7, [2, 2, 5, 59]⟩,
  ⟨1187, 2, [2, 593]⟩,
  ⟨1193, 3, [2, 2, 2, 149]⟩,
  ⟨1201, 11, [2, 2, 2, 2, 3, 5, 5]⟩,
  ⟨1217, 3, [2, 2, 2, 2, 2, 2, 19]⟩,
  ⟨1229, 2, [2, 2, 307]⟩,
  ⟨1231, 3, [2, 3, 5, 41]⟩,
  ⟨1259, 2, [2, 17, 37]⟩,
  ⟨1277, 2, [2, 2, 11, 29]⟩,
  ⟨1279, 3, [2, 3, 3, 71]⟩,
  ⟨1289, 6, [2, 2, 2, 7, 23]⟩,
  ⟨1291, 2, [2, 3, 5, 43]⟩,
  ⟨1301, 2, [2, 2, 5, 5, 13]⟩,
  ⟨1303, 6, [2, 3, 7, 31]⟩,
  ⟨1307, 2, [2, 653]⟩,
  ⟨1321, 13, [2, 2, 2, 3, 5, 11]⟩]

private def lucasPage6 : List LucasRow := [
  ⟨1327, 3, [2, 3, 13, 17]⟩,
  ⟨1373, 2, [2, 2, 7, 7, 7]⟩,
  ⟨1399, 13, [2, 3, 233]⟩,
  ⟨1409, 3, [2, 2, 2, 2, 2, 2, 2, 11]⟩,
  ⟨1427, 2, [2, 23, 31]⟩,
  ⟨1433, 3, [2, 2, 2, 179]⟩,
  ⟨1453, 2, [2, 2, 3, 11, 11]⟩,
  ⟨1459, 3, [2, 3, 3, 3, 3, 3, 3]⟩,
  ⟨1471, 6, [2, 3, 5, 7, 7]⟩,
  ⟨1493, 2, [2, 2, 373]⟩,
  ⟨1499, 2, [2, 7, 107]⟩,
  ⟨1523, 2, [2, 761]⟩,
  ⟨1531, 2, [2, 3, 3, 5, 17]⟩,
  ⟨1553, 3, [2, 2, 2, 2, 97]⟩,
  ⟨1559, 19, [2, 19, 41]⟩,
  ⟨1567, 3, [2, 3, 3, 3, 29]⟩,
  ⟨1579, 3, [2, 3, 263]⟩,
  ⟨1583, 5, [2, 7, 113]⟩,
  ⟨1597, 11, [2, 2, 3, 7, 19]⟩,
  ⟨1601, 3, [2, 2, 2, 2, 2, 2, 5, 5]⟩,
  ⟨1607, 5, [2, 11, 73]⟩,
  ⟨1609, 7, [2, 2, 2, 3, 67]⟩,
  ⟨1613, 3, [2, 2, 13, 31]⟩,
  ⟨1621, 2, [2, 2, 3, 3, 3, 3, 5]⟩,
  ⟨1693, 2, [2, 2, 3, 3, 47]⟩,
  ⟨1699, 3, [2, 3, 283]⟩,
  ⟨1709, 3, [2, 2, 7, 61]⟩,
  ⟨1723, 3, [2, 3, 7, 41]⟩,
  ⟨1733, 2, [2, 2, 433]⟩,
  ⟨1741, 2, [2, 2, 3, 5, 29]⟩,
  ⟨1747, 2, [2, 3, 3, 97]⟩,
  ⟨1759, 6, [2, 3, 293]⟩]

private def lucasPage7 : List LucasRow := [
  ⟨1783, 10, [2, 3, 3, 3, 3, 11]⟩,
  ⟨1787, 2, [2, 19, 47]⟩,
  ⟨1789, 6, [2, 2, 3, 149]⟩,
  ⟨1801, 11, [2, 2, 2, 3, 3, 5, 5]⟩,
  ⟨1861, 2, [2, 2, 3, 5, 31]⟩,
  ⟨1879, 6, [2, 3, 313]⟩,
  ⟨1889, 3, [2, 2, 2, 2, 2, 59]⟩,
  ⟨1901, 2, [2, 2, 5, 5, 19]⟩,
  ⟨1913, 3, [2, 2, 2, 239]⟩,
  ⟨1949, 2, [2, 2, 487]⟩,
  ⟨1951, 3, [2, 3, 5, 5, 13]⟩,
  ⟨1987, 2, [2, 3, 331]⟩,
  ⟨2011, 3, [2, 3, 5, 67]⟩,
  ⟨2017, 5, [2, 2, 2, 2, 2, 3, 3, 7]⟩,
  ⟨2029, 2, [2, 2, 3, 13, 13]⟩,
  ⟨2053, 2, [2, 2, 3, 3, 3, 19]⟩,
  ⟨2069, 2, [2, 2, 11, 47]⟩,
  ⟨2083, 2, [2, 3, 347]⟩,
  ⟨2099, 2, [2, 1049]⟩,
  ⟨2129, 3, [2, 2, 2, 2, 7, 19]⟩,
  ⟨2143, 3, [2, 3, 3, 7, 17]⟩,
  ⟨2161, 23, [2, 2, 2, 2, 3, 3, 3, 5]⟩,
  ⟨2203, 5, [2, 3, 367]⟩,
  ⟨2207, 5, [2, 1103]⟩,
  ⟨2221, 2, [2, 2, 3, 5, 37]⟩,
  ⟨2273, 3, [2, 2, 2, 2, 2, 71]⟩,
  ⟨2287, 19, [2, 3, 3, 127]⟩,
  ⟨2309, 2, [2, 2, 577]⟩,
  ⟨2311, 3, [2, 3, 5, 7, 11]⟩,
  ⟨2333, 2, [2, 2, 11, 53]⟩,
  ⟨2531, 2, [2, 5, 11, 23]⟩,
  ⟨2551, 6, [2, 3, 5, 5, 17]⟩]

private def lucasPage8 : List LucasRow := [
  ⟨2557, 2, [2, 2, 3, 3, 71]⟩,
  ⟨2579, 2, [2, 1289]⟩,
  ⟨2621, 2, [2, 2, 5, 131]⟩,
  ⟨2647, 3, [2, 3, 3, 3, 7, 7]⟩,
  ⟨2657, 3, [2, 2, 2, 2, 2, 83]⟩,
  ⟨2689, 19, [2, 2, 2, 2, 2, 2, 2, 3, 7]⟩,
  ⟨2693, 2, [2, 2, 673]⟩,
  ⟨2699, 2, [2, 19, 71]⟩,
  ⟨2729, 3, [2, 2, 2, 11, 31]⟩,
  ⟨2741, 2, [2, 2, 5, 137]⟩,
  ⟨2753, 3, [2, 2, 2, 2, 2, 2, 43]⟩,
  ⟨2791, 6, [2, 3, 3, 5, 31]⟩,
  ⟨2803, 2, [2, 3, 467]⟩,
  ⟨2819, 2, [2, 1409]⟩,
  ⟨2837, 2, [2, 2, 709]⟩,
  ⟨2843, 2, [2, 7, 7, 29]⟩,
  ⟨2857, 11, [2, 2, 2, 3, 7, 17]⟩,
  ⟨2861, 2, [2, 2, 5, 11, 13]⟩,
  ⟨2887, 5, [2, 3, 13, 37]⟩,
  ⟨2897, 3, [2, 2, 2, 2, 181]⟩,
  ⟨2957, 2, [2, 2, 739]⟩,
  ⟨2969, 3, [2, 2, 2, 7, 53]⟩,
  ⟨2971, 10, [2, 3, 3, 3, 5, 11]⟩,
  ⟨3011, 2, [2, 5, 7, 43]⟩,
  ⟨3019, 2, [2, 3, 503]⟩,
  ⟨3037, 2, [2, 2, 3, 11, 23]⟩,
  ⟨3049, 11, [2, 2, 2, 3, 127]⟩,
  ⟨3119, 7, [2, 1559]⟩,
  ⟨3121, 7, [2, 2, 2, 2, 3, 5, 13]⟩,
  ⟨3137, 3, [2, 2, 2, 2, 2, 2, 7, 7]⟩,
  ⟨3167, 5, [2, 1583]⟩,
  ⟨3343, 5, [2, 3, 557]⟩]

private def lucasPage9 : List LucasRow := [
  ⟨3347, 2, [2, 7, 239]⟩,
  ⟨3361, 22, [2, 2, 2, 2, 2, 3, 5, 7]⟩,
  ⟨3433, 5, [2, 2, 2, 3, 11, 13]⟩,
  ⟨3461, 2, [2, 2, 5, 173]⟩,
  ⟨3467, 2, [2, 1733]⟩,
  ⟨3499, 2, [2, 3, 11, 53]⟩,
  ⟨3511, 7, [2, 3, 3, 3, 5, 13]⟩,
  ⟨3541, 7, [2, 2, 3, 5, 59]⟩,
  ⟨3571, 2, [2, 3, 5, 7, 17]⟩,
  ⟨3583, 3, [2, 3, 3, 199]⟩,
  ⟨3637, 2, [2, 2, 3, 3, 101]⟩,
  ⟨3671, 13, [2, 5, 367]⟩,
  ⟨3673, 5, [2, 2, 2, 3, 3, 3, 17]⟩,
  ⟨3767, 5, [2, 7, 269]⟩,
  ⟨3803, 2, [2, 1901]⟩,
  ⟨3823, 3, [2, 3, 7, 7, 13]⟩,
  ⟨3833, 3, [2, 2, 2, 479]⟩,
  ⟨3851, 2, [2, 5, 5, 7, 11]⟩,
  ⟨3911, 13, [2, 5, 17, 23]⟩,
  ⟨3931, 2, [2, 3, 5, 131]⟩,
  ⟨3967, 6, [2, 3, 661]⟩,
  ⟨4013, 2, [2, 2, 17, 59]⟩,
  ⟨4051, 10, [2, 3, 3, 3, 3, 5, 5]⟩,
  ⟨4091, 2, [2, 5, 409]⟩,
  ⟨4111, 12, [2, 3, 5, 137]⟩,
  ⟨4177, 5, [2, 2, 2, 2, 3, 3, 29]⟩,
  ⟨4201, 11, [2, 2, 2, 3, 5, 5, 7]⟩,
  ⟨4211, 6, [2, 5, 421]⟩,
  ⟨4231, 3, [2, 3, 3, 5, 47]⟩,
  ⟨4271, 7, [2, 5, 7, 61]⟩,
  ⟨4349, 2, [2, 2, 1087]⟩,
  ⟨4423, 3, [2, 3, 11, 67]⟩]

private def lucasPage10 : List LucasRow := [
  ⟨4523, 5, [2, 7, 17, 19]⟩,
  ⟨4549, 6, [2, 2, 3, 379]⟩,
  ⟨4567, 3, [2, 3, 761]⟩,
  ⟨4651, 3, [2, 3, 5, 5, 31]⟩,
  ⟨4691, 2, [2, 5, 7, 67]⟩,
  ⟨4831, 3, [2, 3, 5, 7, 23]⟩,
  ⟨4877, 2, [2, 2, 23, 53]⟩,
  ⟨4937, 3, [2, 2, 2, 617]⟩,
  ⟨4957, 2, [2, 2, 3, 7, 59]⟩,
  ⟨4967, 5, [2, 13, 191]⟩,
  ⟨4999, 3, [2, 3, 7, 7, 17]⟩,
  ⟨5023, 3, [2, 3, 3, 3, 3, 31]⟩,
  ⟨5101, 6, [2, 2, 3, 5, 5, 17]⟩,
  ⟨5107, 2, [2, 3, 23, 37]⟩,
  ⟨5113, 19, [2, 2, 2, 3, 3, 71]⟩,
  ⟨5119, 3, [2, 3, 853]⟩,
  ⟨5147, 2, [2, 31, 83]⟩,
  ⟨5153, 5, [2, 2, 2, 2, 2, 7, 23]⟩,
  ⟨5171, 2, [2, 5, 11, 47]⟩,
  ⟨5279, 7, [2, 7, 13, 29]⟩,
  ⟨5323, 5, [2, 3, 887]⟩,
  ⟨5347, 3, [2, 3, 3, 3, 3, 3, 11]⟩,
  ⟨5351, 11, [2, 5, 5, 107]⟩,
  ⟨5441, 3, [2, 2, 2, 2, 2, 2, 5, 17]⟩,
  ⟨5443, 2, [2, 3, 907]⟩,
  ⟨5449, 7, [2, 2, 2, 3, 227]⟩,
  ⟨5503, 3, [2, 3, 7, 131]⟩,
  ⟨5519, 13, [2, 31, 89]⟩,
  ⟨5581, 6, [2, 2, 3, 3, 5, 31]⟩,
  ⟨5591, 11, [2, 5, 13, 43]⟩,
  ⟨5749, 2, [2, 2, 3, 479]⟩,
  ⟨5897, 3, [2, 2, 2, 11, 67]⟩]

private def lucasPage11 : List LucasRow := [
  ⟨5923, 2, [2, 3, 3, 7, 47]⟩,
  ⟨5981, 3, [2, 2, 5, 13, 23]⟩,
  ⟨6037, 5, [2, 2, 3, 503]⟩,
  ⟨6101, 2, [2, 2, 5, 5, 61]⟩,
  ⟨6163, 3, [2, 3, 13, 79]⟩,
  ⟨6211, 2, [2, 3, 3, 3, 5, 23]⟩,
  ⟨6263, 5, [2, 31, 101]⟩,
  ⟨6287, 7, [2, 7, 449]⟩,
  ⟨6317, 2, [2, 2, 1579]⟩,
  ⟨6323, 2, [2, 29, 109]⟩,
  ⟨6379, 2, [2, 3, 1063]⟩,
  ⟨6427, 3, [2, 3, 3, 3, 7, 17]⟩,
  ⟨6449, 3, [2, 2, 2, 2, 13, 31]⟩,
  ⟨6529, 7, [2, 2, 2, 2, 2, 2, 2, 3, 17]⟩,
  ⟨6577, 5, [2, 2, 2, 2, 3, 137]⟩,
  ⟨6679, 7, [2, 3, 3, 7, 53]⟩,
  ⟨6689, 3, [2, 2, 2, 2, 2, 11, 19]⟩,
  ⟨6823, 3, [2, 3, 3, 379]⟩,
  ⟨6917, 2, [2, 2, 7, 13, 19]⟩,
  ⟨7001, 3, [2, 2, 2, 5, 5, 5, 7]⟩,
  ⟨7103, 5, [2, 53, 67]⟩,
  ⟨7229, 2, [2, 2, 13, 139]⟩,
  ⟨7321, 7, [2, 2, 2, 3, 5, 61]⟩,
  ⟨7351, 6, [2, 3, 5, 5, 7, 7]⟩,
  ⟨7607, 5, [2, 3803]⟩,
  ⟨7621, 2, [2, 2, 3, 5, 127]⟩,
  ⟨7673, 3, [2, 2, 2, 7, 137]⟩,
  ⟨7741, 7, [2, 2, 3, 3, 5, 43]⟩,
  ⟨7789, 2, [2, 2, 3, 11, 59]⟩,
  ⟨7867, 3, [2, 3, 3, 19, 23]⟩,
  ⟨7883, 2, [2, 7, 563]⟩,
  ⟨7937, 3, [2, 2, 2, 2, 2, 2, 2, 2, 31]⟩]

private def lucasPage12 : List LucasRow := [
  ⟨8011, 14, [2, 3, 3, 5, 89]⟩,
  ⟨8111, 11, [2, 5, 811]⟩,
  ⟨8161, 7, [2, 2, 2, 2, 2, 3, 5, 17]⟩,
  ⟨8527, 5, [2, 3, 7, 7, 29]⟩,
  ⟨8537, 3, [2, 2, 2, 11, 97]⟩,
  ⟨8663, 5, [2, 61, 71]⟩,
  ⟨8933, 2, [2, 2, 7, 11, 29]⟩,
  ⟨9103, 6, [2, 3, 37, 41]⟩,
  ⟨9203, 2, [2, 43, 107]⟩,
  ⟨9209, 3, [2, 2, 2, 1151]⟩,
  ⟨9277, 5, [2, 2, 3, 773]⟩,
  ⟨9283, 2, [2, 3, 7, 13, 17]⟩,
  ⟨9391, 3, [2, 3, 5, 313]⟩,
  ⟨9403, 3, [2, 3, 1567]⟩,
  ⟨9511, 3, [2, 3, 5, 317]⟩,
  ⟨9601, 13, [2, 2, 2, 2, 2, 2, 2, 3, 5, 5]⟩,
  ⟨9833, 3, [2, 2, 2, 1229]⟩,
  ⟨9923, 2, [2, 11, 11, 41]⟩,
  ⟨9967, 3, [2, 3, 11, 151]⟩,
  ⟨10037, 2, [2, 2, 13, 193]⟩,
  ⟨10243, 7, [2, 3, 3, 569]⟩,
  ⟨10289, 3, [2, 2, 2, 2, 643]⟩,
  ⟨10303, 3, [2, 3, 17, 101]⟩,
  ⟨10589, 2, [2, 2, 2647]⟩,
  ⟨10627, 5, [2, 3, 7, 11, 23]⟩,
  ⟨10847, 5, [2, 11, 17, 29]⟩,
  ⟨10883, 2, [2, 5441]⟩,
  ⟨10891, 2, [2, 3, 3, 5, 11, 11]⟩,
  ⟨11173, 5, [2, 2, 3, 7, 7, 19]⟩,
  ⟨11257, 10, [2, 2, 2, 3, 7, 67]⟩,
  ⟨11467, 5, [2, 3, 3, 7, 7, 13]⟩,
  ⟨11503, 3, [2, 3, 3, 3, 3, 71]⟩]

private def lucasPage13 : List LucasRow := [
  ⟨11777, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 23]⟩,
  ⟨11831, 7, [2, 5, 7, 13, 13]⟩,
  ⟨11933, 2, [2, 2, 19, 157]⟩,
  ⟨11971, 10, [2, 3, 3, 5, 7, 19]⟩,
  ⟨12073, 7, [2, 2, 2, 3, 503]⟩,
  ⟨12373, 2, [2, 2, 3, 1031]⟩,
  ⟨12503, 5, [2, 7, 19, 47]⟩,
  ⟨12791, 7, [2, 5, 1279]⟩,
  ⟨12959, 7, [2, 11, 19, 31]⟩,
  ⟨13003, 5, [2, 3, 11, 197]⟩,
  ⟨13217, 3, [2, 2, 2, 2, 2, 7, 59]⟩,
  ⟨13309, 6, [2, 2, 3, 1109]⟩,
  ⟨13367, 5, [2, 41, 163]⟩,
  ⟨13441, 11, [2, 2, 2, 2, 2, 2, 2, 3, 5, 7]⟩,
  ⟨13763, 2, [2, 7, 983]⟩,
  ⟨13873, 5, [2, 2, 2, 2, 3, 17, 17]⟩,
  ⟨13913, 3, [2, 2, 2, 37, 47]⟩,
  ⟨14071, 7, [2, 3, 5, 7, 67]⟩,
  ⟨14281, 19, [2, 2, 2, 3, 5, 7, 17]⟩,
  ⟨14561, 6, [2, 2, 2, 2, 2, 5, 7, 13]⟩,
  ⟨14593, 5, [2, 2, 2, 2, 2, 2, 2, 2, 3, 19]⟩,
  ⟨14633, 3, [2, 2, 2, 31, 59]⟩,
  ⟨14657, 3, [2, 2, 2, 2, 2, 2, 229]⟩,
  ⟨14947, 2, [2, 3, 47, 53]⟩,
  ⟨15073, 5, [2, 2, 2, 2, 2, 3, 157]⟩,
  ⟨15359, 11, [2, 7, 1097]⟩,
  ⟨15401, 6, [2, 2, 2, 5, 5, 7, 11]⟩,
  ⟨15493, 5, [2, 2, 3, 1291]⟩,
  ⟨15601, 23, [2, 2, 2, 2, 3, 5, 5, 13]⟩,
  ⟨15607, 3, [2, 3, 3, 3, 17, 17]⟩,
  ⟨15761, 3, [2, 2, 2, 2, 5, 197]⟩,
  ⟨15797, 2, [2, 2, 11, 359]⟩]

private def lucasPage14 : List LucasRow := [
  ⟨15971, 2, [2, 5, 1597]⟩,
  ⟨16301, 2, [2, 2, 5, 5, 163]⟩,
  ⟨16811, 7, [2, 5, 41, 41]⟩,
  ⟨17293, 7, [2, 2, 3, 11, 131]⟩,
  ⟨17327, 5, [2, 8663]⟩,
  ⟨17393, 3, [2, 2, 2, 2, 1087]⟩,
  ⟨17657, 3, [2, 2, 2, 2207]⟩,
  ⟨17791, 3, [2, 3, 5, 593]⟩,
  ⟨17911, 3, [2, 3, 3, 5, 199]⟩,
  ⟨18787, 2, [2, 3, 31, 101]⟩,
  ⟨19301, 2, [2, 2, 5, 5, 193]⟩,
  ⟨19319, 11, [2, 13, 743]⟩,
  ⟨19381, 7, [2, 2, 3, 5, 17, 19]⟩,
  ⟨19433, 3, [2, 2, 2, 7, 347]⟩,
  ⟨20051, 2, [2, 5, 5, 401]⟩,
  ⟨20129, 3, [2, 2, 2, 2, 2, 17, 37]⟩,
  ⟨20233, 5, [2, 2, 2, 3, 3, 281]⟩,
  ⟨20359, 11, [2, 3, 3, 3, 13, 29]⟩,
  ⟨20639, 11, [2, 17, 607]⟩,
  ⟨20903, 5, [2, 7, 1493]⟩,
  ⟨21179, 2, [2, 10589]⟩,
  ⟨21617, 3, [2, 2, 2, 2, 7, 193]⟩,
  ⟨21881, 3, [2, 2, 2, 5, 547]⟩,
  ⟨21929, 3, [2, 2, 2, 2741]⟩,
  ⟨22133, 2, [2, 2, 11, 503]⟩,
  ⟨22651, 3, [2, 3, 5, 5, 151]⟩,
  ⟨23549, 2, [2, 2, 7, 29, 29]⟩,
  ⟨23747, 2, [2, 31, 383]⟩,
  ⟨23753, 3, [2, 2, 2, 2969]⟩,
  ⟨23869, 2, [2, 2, 3, 3, 3, 13, 17]⟩,
  ⟨23873, 3, [2, 2, 2, 2, 2, 2, 373]⟩,
  ⟨24061, 10, [2, 2, 3, 5, 401]⟩]

private def lucasPage15 : List LucasRow := [
  ⟨24953, 3, [2, 2, 2, 3119]⟩,
  ⟨25229, 2, [2, 2, 7, 17, 53]⟩,
  ⟨25301, 3, [2, 2, 5, 5, 11, 23]⟩,
  ⟨26029, 6, [2, 2, 3, 3, 3, 241]⟩,
  ⟨26407, 5, [2, 3, 3, 3, 3, 163]⟩,
  ⟨26497, 5, [2, 2, 2, 2, 2, 2, 2, 3, 3, 23]⟩,
  ⟨26561, 3, [2, 2, 2, 2, 2, 2, 5, 83]⟩,
  ⟨26881, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7]⟩,
  ⟨26987, 2, [2, 103, 131]⟩,
  ⟨27277, 6, [2, 2, 3, 2273]⟩,
  ⟨27967, 3, [2, 3, 59, 79]⟩,
  ⟨28057, 5, [2, 2, 2, 3, 7, 167]⟩,
  ⟨28349, 2, [2, 2, 19, 373]⟩,
  ⟨29251, 2, [2, 3, 3, 5, 5, 5, 13]⟩,
  ⟨29453, 2, [2, 2, 37, 199]⟩,
  ⟨29851, 2, [2, 3, 5, 5, 199]⟩,
  ⟨29983, 5, [2, 3, 19, 263]⟩,
  ⟨29989, 2, [2, 2, 3, 3, 7, 7, 17]⟩,
  ⟨30097, 10, [2, 2, 2, 2, 3, 3, 11, 19]⟩,
  ⟨30103, 3, [2, 3, 29, 173]⟩,
  ⟨30187, 5, [2, 3, 3, 3, 13, 43]⟩,
  ⟨30223, 3, [2, 3, 3, 23, 73]⟩,
  ⟨30241, 11, [2, 2, 2, 2, 2, 3, 3, 3, 5, 7]⟩,
  ⟨30431, 11, [2, 5, 17, 179]⟩,
  ⟨31891, 2, [2, 3, 5, 1063]⟩,
  ⟨32603, 2, [2, 16301]⟩,
  ⟨34033, 7, [2, 2, 2, 2, 3, 709]⟩,
  ⟨35201, 3, [2, 2, 2, 2, 2, 2, 2, 5, 5, 11]⟩,
  ⟨35401, 13, [2, 2, 2, 3, 5, 5, 59]⟩,
  ⟨36097, 5, [2, 2, 2, 2, 2, 2, 2, 2, 3, 47]⟩,
  ⟨36457, 5, [2, 2, 2, 3, 7, 7, 31]⟩,
  ⟨36541, 10, [2, 2, 3, 3, 5, 7, 29]⟩]

private def lucasPage16 : List LucasRow := [
  ⟨37339, 3, [2, 3, 7, 7, 127]⟩,
  ⟨37379, 2, [2, 11, 1699]⟩,
  ⟨38069, 2, [2, 2, 31, 307]⟩,
  ⟨38803, 5, [2, 3, 29, 223]⟩,
  ⟨38867, 2, [2, 19433]⟩,
  ⟨39103, 5, [2, 3, 7, 7, 7, 19]⟩,
  ⟨40897, 5, [2, 2, 2, 2, 2, 2, 3, 3, 71]⟩,
  ⟨41051, 2, [2, 5, 5, 821]⟩,
  ⟨41399, 7, [2, 7, 2957]⟩,
  ⟨42019, 2, [2, 3, 47, 149]⟩,
  ⟨42359, 7, [2, 21179]⟩,
  ⟨42937, 5, [2, 2, 2, 3, 1789]⟩,
  ⟨44041, 11, [2, 2, 2, 3, 5, 367]⟩,
  ⟨44111, 7, [2, 5, 11, 401]⟩,
  ⟨44267, 2, [2, 22133]⟩,
  ⟨44701, 2, [2, 2, 3, 5, 5, 149]⟩,
  ⟨45319, 3, [2, 3, 7, 13, 83]⟩,
  ⟨46399, 3, [2, 3, 11, 19, 37]⟩,
  ⟨47507, 2, [2, 23753]⟩,
  ⟨47527, 3, [2, 3, 89, 89]⟩,
  ⟨47933, 2, [2, 2, 23, 521]⟩,
  ⟨49201, 7, [2, 2, 2, 2, 3, 5, 5, 41]⟩,
  ⟨50513, 3, [2, 2, 2, 2, 7, 11, 41]⟩,
  ⟨51853, 11, [2, 2, 3, 29, 149]⟩,
  ⟨52883, 2, [2, 137, 193]⟩,
  ⟨52951, 3, [2, 3, 5, 5, 353]⟩,
  ⟨53231, 23, [2, 5, 5323]⟩,
  ⟨53551, 3, [2, 3, 3, 5, 5, 7, 17]⟩,
  ⟨54601, 22, [2, 2, 2, 3, 5, 5, 7, 13]⟩,
  ⟨55219, 2, [2, 3, 9203]⟩,
  ⟨55663, 3, [2, 3, 9277]⟩,
  ⟨56821, 6, [2, 2, 3, 5, 947]⟩]

private def lucasPage17 : List LucasRow := [
  ⟨58193, 3, [2, 2, 2, 2, 3637]⟩,
  ⟨58907, 2, [2, 29453]⟩,
  ⟨59581, 6, [2, 2, 3, 3, 5, 331]⟩,
  ⟨60293, 2, [2, 2, 15073]⟩,
  ⟨60919, 3, [2, 3, 11, 13, 71]⟩,
  ⟨61291, 3, [2, 3, 3, 3, 5, 227]⟩,
  ⟨62081, 6, [2, 2, 2, 2, 2, 2, 2, 5, 97]⟩,
  ⟨63473, 3, [2, 2, 2, 2, 3967]⟩,
  ⟨65497, 7, [2, 2, 2, 3, 2729]⟩,
  ⟨66571, 7, [2, 3, 5, 7, 317]⟩,
  ⟨66947, 2, [2, 11, 17, 179]⟩,
  ⟨67271, 14, [2, 5, 7, 31, 31]⟩,
  ⟨68147, 2, [2, 13, 2621]⟩,
  ⟨70687, 5, [2, 3, 3, 3, 7, 11, 17]⟩,
  ⟨70841, 3, [2, 2, 2, 5, 7, 11, 23]⟩,
  ⟨74887, 3, [2, 3, 7, 1783]⟩,
  ⟨75527, 5, [2, 11, 3433]⟩,
  ⟨78649, 11, [2, 2, 2, 3, 29, 113]⟩,
  ⟨78787, 2, [2, 3, 3, 3, 1459]⟩,
  ⟨82799, 13, [2, 41399]⟩,
  ⟨84449, 3, [2, 2, 2, 2, 2, 7, 13, 29]⟩,
  ⟨84719, 13, [2, 42359]⟩,
  ⟨86143, 3, [2, 3, 7, 7, 293]⟩,
  ⟨87943, 3, [2, 3, 14657]⟩,
  ⟨88523, 2, [2, 7, 6323]⟩,
  ⟨88741, 2, [2, 2, 3, 3, 5, 17, 29]⟩,
  ⟨91381, 17, [2, 2, 3, 5, 1523]⟩,
  ⟨92419, 2, [2, 3, 73, 211]⟩,
  ⟨93607, 3, [2, 3, 15601]⟩,
  ⟨94951, 6, [2, 3, 3, 5, 5, 211]⟩,
  ⟨95531, 2, [2, 5, 41, 233]⟩,
  ⟨98269, 2, [2, 2, 3, 19, 431]⟩]

private def lucasPage18 : List LucasRow := [
  ⟨98519, 7, [2, 7, 31, 227]⟩,
  ⟨100411, 2, [2, 3, 5, 3347]⟩,
  ⟨101027, 2, [2, 50513]⟩,
  ⟨102451, 3, [2, 3, 5, 5, 683]⟩,
  ⟨103231, 3, [2, 3, 3, 5, 31, 37]⟩,
  ⟨103483, 2, [2, 3, 3, 5749]⟩,
  ⟨104281, 26, [2, 2, 2, 3, 5, 11, 79]⟩,
  ⟨104707, 2, [2, 3, 3, 3, 7, 277]⟩,
  ⟨106747, 2, [2, 3, 17791]⟩,
  ⟨109169, 3, [2, 2, 2, 2, 6823]⟩,
  ⟨110969, 6, [2, 2, 2, 11, 13, 97]⟩,
  ⟨111869, 2, [2, 2, 27967]⟩,
  ⟨117701, 2, [2, 2, 5, 5, 11, 107]⟩,
  ⟨117973, 5, [2, 2, 3, 3, 29, 113]⟩,
  ⟨119869, 2, [2, 2, 3, 7, 1427]⟩,
  ⟨119981, 2, [2, 2, 5, 7, 857]⟩,
  ⟨120587, 2, [2, 60293]⟩,
  ⟨121453, 6, [2, 2, 3, 29, 349]⟩,
  ⟨126311, 23, [2, 5, 17, 743]⟩,
  ⟨126631, 6, [2, 3, 3, 3, 5, 7, 67]⟩,
  ⟨127873, 15, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 37]⟩,
  ⟨128341, 2, [2, 2, 3, 3, 5, 23, 31]⟩,
  ⟨135743, 5, [2, 67, 1013]⟩,
  ⟨140521, 7, [2, 2, 2, 3, 5, 1171]⟩,
  ⟨142039, 3, [2, 3, 3, 13, 607]⟩,
  ⟨144013, 2, [2, 2, 3, 11, 1091]⟩,
  ⟨144061, 2, [2, 2, 3, 5, 7, 7, 7, 7]⟩,
  ⟨145829, 2, [2, 2, 36457]⟩,
  ⟨145931, 2, [2, 5, 14593]⟩,
  ⟨147073, 5, [2, 2, 2, 2, 2, 2, 2, 3, 383]⟩,
  ⟨148123, 2, [2, 3, 3, 3, 13, 211]⟩,
  ⟨148933, 6, [2, 2, 3, 3, 3, 7, 197]⟩]

private def lucasPage19 : List LucasRow := [
  ⟨149627, 2, [2, 79, 947]⟩,
  ⟨151273, 5, [2, 2, 2, 3, 3, 11, 191]⟩,
  ⟨155921, 3, [2, 2, 2, 2, 5, 1949]⟩,
  ⟨156841, 14, [2, 2, 2, 3, 5, 1307]⟩,
  ⟨160031, 11, [2, 5, 13, 1231]⟩,
  ⟨161033, 3, [2, 2, 2, 20129]⟩,
  ⟨166027, 2, [2, 3, 7, 59, 67]⟩,
  ⟨166867, 2, [2, 3, 7, 29, 137]⟩,
  ⟨170293, 2, [2, 2, 3, 23, 617]⟩,
  ⟨171043, 2, [2, 3, 29, 983]⟩,
  ⟨175897, 10, [2, 2, 2, 3, 3, 7, 349]⟩,
  ⟨179899, 2, [2, 3, 29983]⟩,
  ⟨182509, 6, [2, 2, 3, 67, 227]⟩,
  ⟨183307, 2, [2, 3, 137, 223]⟩,
  ⟨183569, 3, [2, 2, 2, 2, 7, 11, 149]⟩,
  ⟨189733, 2, [2, 2, 3, 97, 163]⟩,
  ⟨189967, 3, [2, 3, 7, 4523]⟩,
  ⟨189977, 3, [2, 2, 2, 23747]⟩,
  ⟨192811, 2, [2, 3, 5, 6427]⟩,
  ⟨193811, 2, [2, 5, 19381]⟩,
  ⟨195131, 6, [2, 5, 13, 19, 79]⟩,
  ⟨196039, 3, [2, 3, 3, 10891]⟩,
  ⟨206603, 2, [2, 11, 9391]⟩,
  ⟨211093, 14, [2, 2, 3, 7, 7, 359]⟩,
  ⟨212561, 3, [2, 2, 2, 2, 5, 2657]⟩,
  ⟨222841, 13, [2, 2, 2, 3, 3, 5, 619]⟩,
  ⟨223037, 2, [2, 2, 11, 37, 137]⟩,
  ⟨226283, 2, [2, 7, 7, 2309]⟩,
  ⟨232189, 2, [2, 2, 3, 11, 1759]⟩,
  ⟨233437, 5, [2, 2, 3, 7, 7, 397]⟩,
  ⟨236377, 10, [2, 2, 2, 3, 3, 7, 7, 67]⟩,
  ⟨239597, 3, [2, 2, 7, 43, 199]⟩]

private def lucasPage20 : List LucasRow := [
  ⟨246947, 2, [2, 7, 31, 569]⟩,
  ⟨257351, 23, [2, 5, 5, 5147]⟩,
  ⟨260339, 2, [2, 13, 17, 19, 31]⟩,
  ⟨262321, 13, [2, 2, 2, 2, 3, 5, 1093]⟩,
  ⟨263047, 3, [2, 3, 7, 6263]⟩,
  ⟨268207, 5, [2, 3, 44701]⟩,
  ⟨282091, 3, [2, 3, 5, 9403]⟩,
  ⟨292561, 7, [2, 2, 2, 2, 3, 5, 23, 53]⟩,
  ⟨300277, 2, [2, 2, 3, 3, 19, 439]⟩,
  ⟨301627, 3, [2, 3, 3, 13, 1289]⟩,
  ⟨319387, 2, [2, 3, 53231]⟩,
  ⟨319411, 2, [2, 3, 3, 3, 5, 7, 13, 13]⟩,
  ⟨320063, 5, [2, 160031]⟩,
  ⟨322067, 2, [2, 161033]⟩,
  ⟨337279, 3, [2, 3, 67, 839]⟩,
  ⟨351773, 2, [2, 2, 87943]⟩,
  ⟨365293, 2, [2, 2, 3, 3, 73, 139]⟩,
  ⟨379721, 3, [2, 2, 2, 5, 11, 863]⟩,
  ⟨384481, 7, [2, 2, 2, 2, 2, 3, 3, 3, 5, 89]⟩,
  ⟨394817, 3, [2, 2, 2, 2, 2, 2, 31, 199]⟩,
  ⟨402137, 5, [2, 2, 2, 7, 43, 167]⟩,
  ⟨412891, 3, [2, 3, 5, 13763]⟩,
  ⟨414767, 5, [2, 11, 17, 1109]⟩,
  ⟨430957, 2, [2, 2, 3, 3, 11971]⟩,
  ⟨459007, 3, [2, 3, 113, 677]⟩,
  ⟨461561, 3, [2, 2, 2, 5, 11, 1049]⟩,
  ⟨467531, 6, [2, 5, 7, 6679]⟩,
  ⟨491489, 3, [2, 2, 2, 2, 2, 15359]⟩,
  ⟨492103, 23, [2, 3, 3, 3, 13, 701]⟩,
  ⟨510031, 7, [2, 3, 3, 3, 5, 1889]⟩,
  ⟨516349, 6, [2, 2, 3, 3, 3, 7, 683]⟩,
  ⟨517243, 2, [2, 3, 11, 17, 461]⟩]

private def lucasPage21 : List LucasRow := [
  ⟨519349, 2, [2, 2, 3, 113, 383]⟩,
  ⟨522061, 6, [2, 2, 3, 5, 7, 11, 113]⟩,
  ⟨536621, 2, [2, 2, 5, 7, 3833]⟩,
  ⟨552481, 7, [2, 2, 2, 2, 2, 3, 5, 1151]⟩,
  ⟨552787, 5, [2, 3, 13, 19, 373]⟩,
  ⟨552793, 5, [2, 2, 2, 3, 31, 743]⟩,
  ⟨572183, 5, [2, 13, 59, 373]⟩,
  ⟨579883, 3, [2, 3, 127, 761]⟩,
  ⟨590077, 6, [2, 2, 3, 3, 37, 443]⟩,
  ⟨598303, 5, [2, 3, 3, 43, 773]⟩,
  ⟨617341, 6, [2, 2, 3, 5, 10289]⟩,
  ⟨627091, 2, [2, 3, 5, 20903]⟩,
  ⟨628561, 7, [2, 2, 2, 2, 3, 3, 3, 3, 5, 97]⟩,
  ⟨637841, 21, [2, 2, 2, 2, 5, 7, 17, 67]⟩,
  ⟨660449, 3, [2, 2, 2, 2, 2, 20639]⟩,
  ⟨665069, 2, [2, 2, 23, 7229]⟩,
  ⟨684757, 5, [2, 2, 3, 3, 23, 827]⟩,
  ⟨704761, 19, [2, 2, 2, 3, 5, 7, 839]⟩,
  ⟨715903, 5, [2, 3, 11, 10847]⟩,
  ⟨732541, 10, [2, 2, 3, 5, 29, 421]⟩,
  ⟨735307, 5, [2, 3, 11, 13, 857]⟩,
  ⟨762737, 3, [2, 2, 2, 2, 13, 19, 193]⟩,
  ⟨788173, 2, [2, 2, 3, 7, 11, 853]⟩,
  ⟨830833, 15, [2, 2, 2, 2, 3, 19, 911]⟩,
  ⟨840241, 14, [2, 2, 2, 2, 3, 3, 3, 5, 389]⟩,
  ⟨864079, 3, [2, 3, 144013]⟩,
  ⟨866329, 11, [2, 2, 2, 3, 36097]⟩,
  ⟨888623, 5, [2, 7, 63473]⟩,
  ⟨889453, 2, [2, 2, 3, 3, 31, 797]⟩,
  ⟨931837, 2, [2, 2, 3, 19, 61, 67]⟩,
  ⟨935063, 5, [2, 467531]⟩,
  ⟨993821, 2, [2, 2, 5, 17, 37, 79]⟩]

private def lucasPage22 : List LucasRow := [
  ⟨1072829, 2, [2, 2, 268207]⟩,
  ⟨1073243, 2, [2, 536621]⟩,
  ⟨1080851, 2, [2, 5, 5, 21617]⟩,
  ⟨1149457, 15, [2, 2, 2, 2, 3, 7, 11, 311]⟩,
  ⟨1167449, 3, [2, 2, 2, 145931]⟩,
  ⟨1171579, 2, [2, 3, 19, 43, 239]⟩,
  ⟨1191373, 6, [2, 2, 3, 7, 13, 1091]⟩,
  ⟨1195723, 2, [2, 3, 3, 3, 3, 11, 11, 61]⟩,
  ⟨1197017, 3, [2, 2, 2, 149627]⟩,
  ⟨1198661, 2, [2, 2, 5, 73, 821]⟩,
  ⟨1204507, 5, [2, 3, 3, 61, 1097]⟩,
  ⟨1205047, 3, [2, 3, 3, 66947]⟩,
  ⟨1269193, 10, [2, 2, 2, 3, 52883]⟩,
  ⟨1275683, 2, [2, 637841]⟩,
  ⟨1318861, 6, [2, 2, 3, 3, 5, 17, 431]⟩,
  ⟨1347967, 6, [2, 3, 3, 74887]⟩,
  ⟨1353733, 5, [2, 2, 3, 97, 1163]⟩,
  ⟨1366861, 6, [2, 2, 3, 5, 11, 19, 109]⟩,
  ⟨1383937, 5, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 53]⟩,
  ⟨1391323, 2, [2, 3, 67, 3461]⟩,
  ⟨1395943, 3, [2, 3, 197, 1181]⟩,
  ⟨1396909, 6, [2, 2, 3, 3, 38803]⟩,
  ⟨1423319, 14, [2, 13, 13, 4211]⟩,
  ⟨1424443, 3, [2, 3, 199, 1193]⟩,
  ⟨1438537, 5, [2, 2, 2, 3, 11, 5449]⟩,
  ⟨1482307, 3, [2, 3, 7, 29, 1217]⟩,
  ⟨1535837, 2, [2, 2, 599, 641]⟩,
  ⟨1567117, 6, [2, 2, 3, 3, 101, 431]⟩,
  ⟨1571029, 2, [2, 2, 3, 89, 1471]⟩,
  ⟨1628917, 2, [2, 2, 3, 135743]⟩,
  ⟨1655981, 2, [2, 2, 5, 82799]⟩,
  ⟨1664101, 11, [2, 2, 3, 3, 5, 5, 43, 43]⟩]

private def lucasPage23 : List LucasRow := [
  ⟨1707521, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 23, 29]⟩,
  ⟨1721441, 3, [2, 2, 2, 2, 2, 5, 7, 29, 53]⟩,
  ⟨1722739, 2, [2, 3, 41, 47, 149]⟩,
  ⟨1768661, 2, [2, 2, 5, 191, 463]⟩,
  ⟨1772893, 17, [2, 2, 3, 3, 11, 11, 11, 37]⟩,
  ⟨1793161, 14, [2, 2, 2, 3, 3, 5, 17, 293]⟩,
  ⟨1806113, 3, [2, 2, 2, 2, 2, 7, 11, 733]⟩,
  ⟨1876403, 2, [2, 11, 19, 67, 67]⟩,
  ⟨1886513, 3, [2, 2, 2, 2, 157, 751]⟩,
  ⟨1940599, 3, [2, 3, 3, 3, 3, 3, 3, 11, 11, 11]⟩,
  ⟨1977917, 2, [2, 2, 17, 17, 29, 59]⟩,
  ⟨2039423, 5, [2, 7, 11, 17, 19, 41]⟩,
  ⟨2180921, 3, [2, 2, 2, 5, 7, 7789]⟩,
  ⟨2395537, 10, [2, 2, 2, 2, 3, 11, 13, 349]⟩,
  ⟨2398471, 3, [2, 3, 5, 31, 2579]⟩,
  ⟨2426789, 2, [2, 2, 7, 13, 59, 113]⟩,
  ⟨2454637, 5, [2, 2, 3, 59, 3467]⟩,
  ⟨2479237, 2, [2, 2, 3, 206603]⟩,
  ⟨2513123, 2, [2, 661, 1901]⟩,
  ⟨2573621, 2, [2, 2, 5, 7, 31, 593]⟩,
  ⟨2837431, 3, [2, 3, 3, 3, 3, 5, 31, 113]⟩,
  ⟨2922391, 17, [2, 3, 3, 5, 19, 1709]⟩,
  ⟨2961121, 13, [2, 2, 2, 2, 2, 3, 5, 31, 199]⟩,
  ⟨2993311, 15, [2, 3, 3, 5, 79, 421]⟩,
  ⟨3044803, 5, [2, 3, 17, 29851]⟩,
  ⟨3144079, 12, [2, 3, 3, 7, 24953]⟩,
  ⟨3264829, 2, [2, 2, 3, 7, 38867]⟩,
  ⟨3365591, 23, [2, 5, 23, 14633]⟩,
  ⟨3409261, 6, [2, 2, 3, 5, 56821]⟩,
  ⟨3416953, 13, [2, 2, 2, 3, 7, 11, 43, 43]⟩,
  ⟨3482179, 7, [2, 3, 7, 17, 4877]⟩,
  ⟨3500201, 3, [2, 2, 2, 5, 5, 11, 37, 43]⟩]

private def lucasPage24 : List LucasRow := [
  ⟨3715757, 2, [2, 2, 11, 84449]⟩,
  ⟨3773027, 2, [2, 1886513]⟩,
  ⟨3852677, 3, [2, 2, 17, 53, 1069]⟩,
  ⟨3989437, 2, [2, 2, 3, 11, 30223]⟩,
  ⟨4008619, 3, [2, 3, 3, 79, 2819]⟩,
  ⟨4113721, 7, [2, 2, 2, 3, 3, 3, 5, 13, 293]⟩,
  ⟨4216801, 22, [2, 2, 2, 2, 2, 3, 5, 5, 7, 251]⟩,
  ⟨4353691, 2, [2, 3, 5, 11, 79, 167]⟩,
  ⟨4534771, 13, [2, 3, 5, 71, 2129]⟩,
  ⟨5064511, 11, [2, 3, 5, 11, 103, 149]⟩,
  ⟨5076443, 2, [2, 7, 479, 757]⟩,
  ⟨5132597, 2, [2, 2, 7, 183307]⟩,
  ⟨5306527, 5, [2, 3, 3, 3, 98269]⟩,
  ⟨5336717, 3, [2, 2, 7, 11, 17327]⟩,
  ⟨5408467, 2, [2, 3, 7, 131, 983]⟩,
  ⟨5524811, 6, [2, 5, 552481]⟩,
  ⟨5535749, 2, [2, 2, 1383937]⟩,
  ⟨5591899, 2, [2, 3, 3, 13, 23, 1039]⟩,
  ⟨5778439, 3, [2, 3, 37, 26029]⟩,
  ⟨5835173, 2, [2, 2, 7, 271, 769]⟩,
  ⟨5874179, 2, [2, 61, 89, 541]⟩,
  ⟨5885051, 2, [2, 5, 5, 117701]⟩,
  ⟨5926729, 11, [2, 2, 2, 3, 246947]⟩,
  ⟨6038099, 2, [2, 11, 23, 11933]⟩,
  ⟨6304673, 3, [2, 2, 2, 2, 2, 11, 17911]⟩,
  ⟨6370543, 3, [2, 3, 3, 3, 117973]⟩,
  ⟨6718489, 19, [2, 2, 2, 3, 7, 7, 29, 197]⟩,
  ⟨6731183, 5, [2, 3365591]⟩,
  ⟨7545913, 5, [2, 2, 2, 3, 11, 101, 283]⟩,
  ⟨7908811, 2, [2, 3, 5, 7, 13, 2897]⟩,
  ⟨8407757, 2, [2, 2, 7, 300277]⟩,
  ⟨8522341, 2, [2, 2, 3, 5, 142039]⟩]

private def lucasPage25 : List LucasRow := [
  ⟨8576317, 5, [2, 2, 3, 3, 7, 34033]⟩,
  ⟨8576671, 3, [2, 3, 5, 17, 67, 251]⟩,
  ⟨8990239, 3, [2, 3, 151, 9923]⟩,
  ⟨9146099, 2, [2, 13, 351773]⟩,
  ⟨9170197, 5, [2, 2, 3, 7, 109169]⟩,
  ⟨9170881, 19, [2, 2, 2, 2, 2, 2, 3, 5, 41, 233]⟩,
  ⟨9589289, 3, [2, 2, 2, 1198661]⟩,
  ⟨10332211, 2, [2, 3, 5, 7, 49201]⟩,
  ⟨11229013, 2, [2, 2, 3, 3, 379, 823]⟩,
  ⟨11510231, 13, [2, 5, 379, 3037]⟩,
  ⟨11552213, 2, [2, 2, 7, 31, 13309]⟩,
  ⟨14751887, 5, [2, 17, 137, 3167]⟩,
  ⟨16599041, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 1621]⟩,
  ⟨17396887, 6, [2, 3, 13, 223037]⟩,
  ⟨18263431, 3, [2, 3, 3, 5, 307, 661]⟩,
  ⟨18676583, 5, [2, 19, 491489]⟩,
  ⟨19485337, 5, [2, 2, 2, 3, 13, 19, 19, 173]⟩,
  ⟨19587401, 3, [2, 2, 2, 5, 5, 7, 17, 823]⟩,
  ⟨20241187, 2, [2, 3, 7, 17, 28349]⟩,
  ⟨20740403, 2, [2, 1879, 5519]⟩,
  ⟨21302947, 23, [2, 3, 3, 3, 7, 7, 83, 97]⟩,
  ⟨21472771, 13, [2, 3, 5, 11, 31, 2099]⟩,
  ⟨21869777, 3, [2, 2, 2, 2, 1366861]⟩,
  ⟨22199431, 7, [2, 3, 5, 11, 67271]⟩,
  ⟨24109339, 2, [2, 3, 11, 365293]⟩,
  ⟨25646167, 3, [2, 3, 3, 3, 7, 13, 17, 307]⟩,
  ⟨28792661, 2, [2, 2, 5, 13, 37, 41, 73]⟩,
  ⟨34770289, 13, [2, 2, 2, 2, 3, 7, 103483]⟩,
  ⟨35864887, 3, [2, 3, 383, 15607]⟩,
  ⟨37140797, 5, [2, 2, 7, 11, 120587]⟩,
  ⟨39449441, 7, [2, 2, 2, 2, 2, 5, 79, 3121]⟩,
  ⟨39626941, 2, [2, 2, 3, 5, 660449]⟩]

private def lucasPage26 : List LucasRow := [
  ⟨43052731, 2, [2, 3, 5, 7, 439, 467]⟩,
  ⟨43435141, 2, [2, 2, 3, 5, 7, 19, 5443]⟩,
  ⟨43580447, 7, [2, 7, 13, 23, 29, 359]⟩,
  ⟨44236319, 7, [2, 7, 7, 31, 14561]⟩,
  ⟨44285993, 3, [2, 2, 2, 5535749]⟩,
  ⟨45869891, 2, [2, 5, 11, 11, 167, 227]⟩,
  ⟨46753151, 7, [2, 5, 5, 935063]⟩,
  ⟨47047331, 2, [2, 5, 11, 17, 139, 181]⟩,
  ⟨48037081, 17, [2, 2, 2, 3, 5, 7, 13, 53, 83]⟩,
  ⟨48063373, 5, [2, 2, 3, 7, 572183]⟩,
  ⟨49103233, 5, [2, 2, 2, 2, 2, 2, 2, 3, 127873]⟩,
  ⟨52274161, 17, [2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 2689]⟩,
  ⟨53257367, 5, [2, 1531, 17393]⟩,
  ⟨53306107, 3, [2, 3, 7, 1269193]⟩,
  ⟨55918991, 7, [2, 5, 5591899]⟩,
  ⟨56277101, 2, [2, 2, 5, 5, 11, 11, 4651]⟩,
  ⟨58735811, 6, [2, 5, 7, 7, 119869]⟩,
  ⟨60307567, 3, [2, 3, 11, 491, 1861]⟩,
  ⟨62060021, 2, [2, 2, 5, 11, 282091]⟩,
  ⟨64012601, 3, [2, 2, 2, 5, 5, 320063]⟩,
  ⟨71732389, 2, [2, 2, 3, 7, 13, 13, 31, 163]⟩,
  ⟨77053541, 2, [2, 2, 5, 3852677]⟩,
  ⟨77941349, 2, [2, 2, 19485337]⟩,
  ⟨84241453, 5, [2, 2, 3, 37, 189733]⟩,
  ⟨87683177, 3, [2, 2, 2, 7, 19, 23, 3583]⟩,
  ⟨89589673, 5, [2, 2, 2, 3, 3, 3, 414767]⟩,
  ⟨92882357, 2, [2, 2, 7, 17, 195131]⟩,
  ⟨93853931, 2, [2, 5, 181, 51853]⟩,
  ⟨95483851, 12, [2, 3, 5, 5, 7, 7, 11, 1181]⟩,
  ⟨99594247, 3, [2, 3, 16599041]⟩,
  ⟨108365261, 2, [2, 2, 5, 227, 23869]⟩,
  ⟨111457937, 3, [2, 2, 2, 2, 577, 12073]⟩]

private def lucasPage27 : List LucasRow := [
  ⟨113229229, 10, [2, 2, 3, 7, 1347967]⟩,
  ⟨123182329, 11, [2, 2, 2, 3, 5132597]⟩,
  ⟨128674369, 7, [2, 2, 2, 2, 2, 2, 3, 3, 127, 1759]⟩,
  ⟨130298323, 2, [2, 3, 7, 11, 139, 2029]⟩,
  ⟨133338869, 2, [2, 2, 13, 29, 29, 3049]⟩,
  ⟨136191721, 17, [2, 2, 2, 3, 5, 7, 73, 2221]⟩,
  ⟨141914947, 2, [2, 3, 17, 1391323]⟩,
  ⟨150332843, 2, [2, 11, 73, 93607]⟩,
  ⟨160174771, 3, [2, 3, 5, 7, 762737]⟩,
  ⟨182634311, 13, [2, 5, 18263431]⟩,
  ⟨188686763, 2, [2, 11, 8576671]⟩,
  ⟨192750517, 2, [2, 2, 3, 3, 3, 3, 3, 3, 7, 7, 19, 71]⟩,
  ⟨196412933, 2, [2, 2, 49103233]⟩,
  ⟨201261481, 13, [2, 2, 2, 3, 5, 7, 239597]⟩,
  ⟨203773061, 10, [2, 2, 5, 37, 509, 541]⟩,
  ⟨208097431, 6, [2, 3, 5, 131, 52951]⟩,
  ⟨208280959, 3, [2, 3, 29, 1197017]⟩,
  ⟨232096537, 5, [2, 2, 2, 3, 3, 3, 7, 7, 21929]⟩,
  ⟨251101831, 6, [2, 3, 5, 7, 1195723]⟩,
  ⟨256967299, 2, [2, 3, 3, 7, 2039423]⟩,
  ⟨262209281, 3, [2, 2, 2, 2, 2, 2, 2, 2, 5, 127, 1613]⟩,
  ⟨326876707, 3, [2, 3, 3, 13, 1396909]⟩,
  ⟨351837221, 2, [2, 2, 5, 7, 2513123]⟩,
  ⟨363858181, 6, [2, 2, 3, 5, 7, 866329]⟩,
  ⟨398137391, 7, [2, 5, 7, 37, 347, 443]⟩,
  ⟨461955121, 14, [2, 2, 2, 2, 3, 5, 11, 233, 751]⟩,
  ⟨480393499, 2, [2, 3, 13, 2287, 2693]⟩,
  ⟨530405459, 2, [2, 11, 24109339]⟩,
  ⟨534027881, 3, [2, 2, 2, 5, 59, 226283]⟩,
  ⟨547620341, 10, [2, 2, 5, 23, 29, 41051]⟩,
  ⟨568614203, 2, [2, 13, 21869777]⟩,
  ⟨585604027, 2, [2, 3, 3, 3, 7, 61, 109, 233]⟩]

private def lucasPage28 : List LucasRow := [
  ⟨604842197, 2, [2, 2, 7, 131, 269, 613]⟩,
  ⟨619256119, 3, [2, 3, 13, 263, 30187]⟩,
  ⟨745603139, 2, [2, 7, 53257367]⟩,
  ⟨778986167, 5, [2, 7, 31, 607, 2957]⟩,
  ⟨875335231, 7, [2, 3, 3, 5, 7, 11, 126311]⟩,
  ⟨917087137, 5, [2, 2, 2, 2, 2, 3, 7, 7, 19, 31, 331]⟩,
  ⟨934773179, 2, [2, 593, 788173]⟩,
  ⟨935668157, 2, [2, 2, 73, 541, 5923]⟩,
  ⟨947963087, 5, [2, 7, 19, 83, 42937]⟩,
  ⟨987552913, 5, [2, 2, 2, 2, 3, 61, 337279]⟩,
  ⟨996625831, 12, [2, 3, 5, 139, 199, 1201]⟩,
  ⟨1205476469, 2, [2, 2, 7, 43052731]⟩,
  ⟨1210653581, 2, [2, 2, 5, 61, 389, 2551]⟩,
  ⟨1214826131, 2, [2, 5, 7, 7, 2479237]⟩,
  ⟨1361917211, 2, [2, 5, 136191721]⟩,
  ⟨1394714501, 2, [2, 2, 5, 5, 5, 97, 149, 193]⟩,
  ⟨1445413861, 2, [2, 2, 3, 3, 5, 11, 59, 12373]⟩,
  ⟨1478526139, 2, [2, 3, 3, 419, 196039]⟩,
  ⟨1706822489, 15, [2, 2, 2, 7, 7, 613, 7103]⟩,
  ⟨1708157531, 2, [2, 5, 109, 1567117]⟩,
  ⟨1723610611, 2, [2, 3, 3, 3, 5, 1193, 5351]⟩,
  ⟨2229158741, 3, [2, 2, 5, 111457937]⟩,
  ⟨2662289521, 21, [2, 2, 2, 2, 3, 5, 11, 197, 5119]⟩,
  ⟨2666986681, 11, [2, 2, 2, 3, 5, 19, 227, 5153]⟩,
  ⟨2723834423, 5, [2, 1361917211]⟩,
  ⟨2886653113, 13, [2, 2, 2, 3, 7, 7, 2454637]⟩,
  ⟨2913546949, 10, [2, 2, 3, 13, 18676583]⟩,
  ⟨2919196853, 3, [2, 2, 11, 13, 643, 7937]⟩,
  ⟨3117376319, 7, [2, 7, 37, 223, 26987]⟩,
  ⟨3158528101, 2, [2, 2, 3, 5, 5, 7, 13, 127, 911]⟩,
  ⟨3276517921, 19, [2, 2, 2, 2, 2, 3, 5, 13, 13, 13, 13, 239]⟩,
  ⟨3703062191, 17, [2, 5, 19, 19, 41, 127, 197]⟩]

private def lucasPage29 : List LucasRow := [
  ⟨4097920381, 2, [2, 2, 3, 5, 17, 19, 19, 31, 359]⟩,
  ⟨4338835663, 7, [2, 3, 7, 107, 263, 3671]⟩,
  ⟨4499415031, 3, [2, 3, 5, 11, 41, 41, 8111]⟩,
  ⟨4748492087, 5, [2, 13, 182634311]⟩,
  ⟨4802611441, 29, [2, 2, 2, 2, 3, 5, 11, 263, 6917]⟩,
  ⟨5718469541, 2, [2, 2, 5, 7, 7, 5835173]⟩,
  ⟨5908670381, 2, [2, 2, 5, 139, 277, 7673]⟩,
  ⟨6114099671, 7, [2, 5, 7, 73, 157, 7621]⟩,
  ⟨7384865953, 10, [2, 2, 2, 2, 2, 3, 461, 166867]⟩,
  ⟨7960598843, 2, [2, 7, 568614203]⟩,
  ⟨8492931131, 2, [2, 5, 1277, 665069]⟩,
  ⟨8741207159, 11, [2, 61, 911, 78649]⟩,
  ⟨11411291417, 3, [2, 2, 2, 7, 203773061]⟩,
  ⟨11488911589, 2, [2, 2, 3, 3, 3, 7, 11, 37, 37339]⟩,
  ⟨12936304421, 2, [2, 2, 5, 13, 13, 41, 277, 337]⟩,
  ⟨13080080081, 3, [2, 2, 2, 2, 5, 71, 1433, 1607]⟩,
  ⟨13294159051, 2, [2, 3, 5, 5, 173, 467, 1097]⟩,
  ⟨13739597803, 2, [2, 3, 3, 7, 71, 1535837]⟩,
  ⟨15100497917, 2, [2, 2, 7, 31, 17396887]⟩,
  ⟨15954977651, 6, [2, 5, 5, 59, 5408467]⟩,
  ⟨15991874273, 3, [2, 2, 2, 2, 2, 11, 31, 83, 17657]⟩,
  ⟨16656709681, 14, [2, 2, 2, 2, 3, 3, 5, 13, 359, 4957]⟩,
  ⟨16912503169, 17, [2, 2, 2, 2, 2, 2, 2, 3, 11, 811, 4937]⟩,
  ⟨16985862263, 5, [2, 8492931131]⟩,
  ⟨17615988547, 5, [2, 3, 13, 137, 401, 4111]⟩,
  ⟨19408913261, 2, [2, 2, 5, 11, 17, 373, 13913]⟩,
  ⟨19481464031, 7, [2, 5, 7, 6287, 44267]⟩,
  ⟨24903325661, 2, [2, 2, 5, 199, 397, 15761]⟩,
  ⟨25085030513, 3, [2, 2, 2, 2, 1229, 1275683]⟩,
  ⟨26383494491, 2, [2, 5, 15493, 170293]⟩,
  ⟨27532181491, 3, [2, 3, 5, 11, 11, 83, 91381]⟩,
  ⟨28070044711, 3, [2, 3, 5, 935668157]⟩]

private def lucasPage30 : List LucasRow := [
  ⟨30152894311, 3, [2, 3, 3, 5, 7, 7, 11, 31, 20051]⟩,
  ⟨31130721917, 3, [2, 2, 7, 31, 35864887]⟩,
  ⟨37226181521, 15, [2, 2, 2, 2, 5, 11, 173, 439, 557]⟩,
  ⟨38568967187, 2, [2, 53, 363858181]⟩,
  ⟨39168525373, 11, [2, 2, 3, 23, 141914947]⟩,
  ⟨43713558101, 2, [2, 2, 5, 5, 229, 457, 4177]⟩,
  ⟨52129070633, 3, [2, 2, 2, 107, 7741, 7867]⟩,
  ⟨52379047267, 2, [2, 3, 7, 13, 31, 61, 97, 523]⟩,
  ⟨52753304641, 19, [2, 2, 2, 2, 2, 2, 3, 5, 89, 479, 1289]⟩,
  ⟨56422630543, 3, [2, 3, 10883, 864079]⟩,
  ⟨64141071121, 17, [2, 2, 2, 2, 3, 3, 5, 7, 503, 25301]⟩,
  ⟨69438918701, 2, [2, 2, 5, 5, 109, 6370543]⟩,
  ⟨75137056459, 11, [2, 3, 43, 73, 3989437]⟩,
  ⟨96427561501, 2, [2, 2, 3, 3, 5, 5, 5, 17, 31, 73, 557]⟩,
  ⟨100648118041, 17, [2, 2, 2, 3, 5, 29, 47, 563, 1093]⟩,
  ⟨113588136659, 2, [2, 19, 19, 1009, 155921]⟩,
  ⟨138877837403, 2, [2, 69438918701]⟩,
  ⟨145159381141, 2, [2, 2, 3, 5, 103, 617, 38069]⟩,
  ⟨153436090543, 3, [2, 3, 7, 37, 73, 751, 1801]⟩,
  ⟨161093043169, 19, [2, 2, 2, 2, 2, 3, 73, 421, 54601]⟩,
  ⟨171686630257, 5, [2, 2, 2, 2, 3, 373, 9589289]⟩,
  ⟨197766983233, 10, [2, 2, 2, 2, 2, 2, 3, 3, 7, 13, 3773027]⟩,
  ⟨215227848907, 2, [2, 3, 3, 7, 1708157531]⟩,
  ⟨219857721169, 13, [2, 2, 2, 2, 3, 607, 7545913]⟩,
  ⟨232611722621, 2, [2, 2, 5, 389, 3767, 7937]⟩,
  ⟨282666675661, 2, [2, 2, 3, 5, 31, 31, 43, 173, 659]⟩,
  ⟨324689634013, 2, [2, 2, 3, 17, 18787, 84719]⟩,
  ⟨332144352187, 3, [2, 3, 19, 2913546949]⟩,
  ⟨465900166691, 2, [2, 5, 7, 1123, 5926729]⟩,
  ⟨502628805631, 3, [2, 3, 3, 3, 5, 7, 89, 373, 8011]⟩,
  ⟨516879573103, 3, [2, 3, 3, 19, 9103, 166027]⟩,
  ⟨601479790507, 3, [2, 3, 3, 3, 3, 7, 530405459]⟩]

private def lucasPage31 : List LucasRow := [
  ⟨713406215047, 3, [2, 3, 7, 16985862263]⟩,
  ⟨731048936627, 2, [2, 1861, 196412933]⟩,
  ⟨781053596251, 3, [2, 3, 5, 5, 5, 5, 208280959]⟩,
  ⟨802198966531, 2, [2, 3, 5, 13, 61, 61, 552787]⟩,
  ⟨805243954219, 2, [2, 3, 11, 37, 101, 3264829]⟩,
  ⟨1208179545301, 2, [2, 2, 3, 3, 5, 5, 7, 13, 14751887]⟩,
  ⟨1274564409623, 5, [2, 7, 102451, 888623]⟩,
  ⟨1590233913227, 2, [2, 7, 113588136659]⟩,
  ⟨1799285027599, 3, [2, 3, 3, 389, 256967299]⟩,
  ⟨1855860368209, 19, [2, 2, 2, 2, 3, 7, 7, 11, 71732389]⟩,
  ⟨2051945602849, 23, [2, 2, 2, 2, 2, 3, 3, 19, 41, 9146099]⟩,
  ⟨2141993519227, 2, [2, 3, 3, 11, 17, 71, 101, 88741]⟩,
  ⟨2157039208787, 2, [2, 7, 11, 12959, 1080851]⟩,
  ⟨2439757997191, 12, [2, 3, 3, 5, 29, 934773179]⟩,
  ⟨2585122674619, 3, [2, 3, 11, 39168525373]⟩,
  ⟨2891083442729, 3, [2, 2, 2, 13, 37, 251, 2993311]⟩,
  ⟨3616235784389, 2, [2, 2, 83, 6379, 1707521]⟩,
  ⟨3740221981231, 13, [2, 3, 5, 7, 23, 47, 1399, 11777]⟩,
  ⟨3937230404603, 5, [2, 11, 17, 17, 619256119]⟩,
  ⟨4242586390571, 6, [2, 5, 11, 38568967187]⟩,
  ⟨5088070890737, 3, [2, 2, 2, 2, 31, 103, 99594247]⟩,
  ⟨6041730265889, 3, [2, 2, 2, 2, 2, 1723, 3361, 32603]⟩,
  ⟨7232471568779, 2, [2, 3616235784389]⟩,
  ⟨7506586171153, 5, [2, 2, 2, 2, 3, 3, 52129070633]⟩,
  ⟨7810535962511, 7, [2, 5, 781053596251]⟩,
  ⟨8893601686247, 5, [2, 100411, 44285993]⟩,
  ⟨10768274427527, 5, [2, 7, 11, 42019, 1664101]⟩,
  ⟨11016462577051, 2, [2, 3, 3, 5, 5, 7, 31, 103, 149, 7351]⟩,
  ⟨15595887414521, 3, [2, 2, 2, 5, 7, 71, 1987, 394817]⟩,
  ⟨18145704541823, 5, [2, 11, 13, 29, 12791, 171043]⟩,
  ⟨18871143464293, 2, [2, 2, 3, 7, 19, 41, 67, 163, 26407]⟩,
  ⟨18944890940537, 3, [2, 2, 2, 11, 11, 109, 149, 1205047]⟩]

private def lucasPage32 : List LucasRow := [
  ⟨23582627392631, 13, [2, 5, 73, 293, 1193, 92419]⟩,
  ⟨24674378796673, 5, [2, 2, 2, 2, 2, 2, 2, 3, 11, 41, 977, 145829]⟩,
  ⟨24837228904511, 11, [2, 5, 11, 131, 1723610611]⟩,
  ⟨24918639887359, 3, [2, 3, 3, 7, 197766983233]⟩,
  ⟨32528030679467, 2, [2, 7, 853, 2723834423]⟩,
  ⟨41284013010997, 15, [2, 2, 3, 7, 17, 211, 5171, 26497]⟩,
  ⟨47499457809697, 5, [2, 2, 2, 2, 2, 3, 67, 7384865953]⟩,
  ⟨61852291453291, 2, [2, 3, 5, 13, 131, 1210653581]⟩,
  ⟨66058513717631, 7, [2, 5, 7, 2887, 326876707]⟩,
  ⟨93115265278967, 5, [2, 7, 499, 1187, 11229013]⟩,
  ⟨126867415853933, 2, [2, 2, 13, 2439757997191]⟩,
  ⟨168174800019067, 2, [2, 3, 53, 1787, 9833, 30097]⟩,
  ⟨230512752775793, 3, [2, 2, 2, 2, 31, 106747, 4353691]⟩,
  ⟨251059142817757, 14, [2, 2, 3, 3, 3, 7, 13, 43, 251, 1471, 1609]⟩,
  ⟨704888374953941, 2, [2, 2, 5, 47, 251, 563, 5306527]⟩,
  ⟨1132454163544897, 5, [2, 2, 2, 2, 2, 2, 3, 109, 373, 4549, 31891]⟩,
  ⟨1189053246917359, 3, [2, 3, 3, 66058513717631]⟩,
  ⟨1750258119644519, 7, [2, 11, 11, 7232471568779]⟩,
  ⟨1812169199976451, 19, [2, 3, 5, 5, 7, 19, 349, 2143, 121453]⟩,
  ⟨1890149702927663, 5, [2, 11, 11, 7810535962511]⟩,
  ⟨1940350890330343, 3, [2, 3, 3, 7, 19, 59, 61, 97, 353, 6577]⟩,
  ⟨2380770923825363, 2, [2, 65497, 101027, 179899]⟩,
  ⟨4228269369065659, 3, [2, 3, 3, 3, 3, 3, 7, 13873, 89589673]⟩,
  ⟨5762327206359623, 5, [2, 53, 73, 101, 127, 223, 260339]⟩,
  ⟨7150653381392141, 2, [2, 2, 5, 277, 1307, 987552913]⟩,
  ⟨8224356155341457, 3, [2, 2, 2, 2, 13, 5874179, 6731183]⟩,
  ⟨9619414659135667, 7, [2, 3, 3, 7, 11, 373, 461, 571, 70687]⟩,
  ⟨17933033601040531, 12, [2, 3, 5, 7, 4008619, 21302947]⟩,
  ⟨23971944503021153, 3, [2, 2, 2, 2, 2, 11, 17, 71, 56422630543]⟩,
  ⟨27935336611728311, 17, [2, 5, 19, 71, 16811, 123182329]⟩,
  ⟨29785404613009501, 19, [2, 2, 3, 3, 5, 5, 5, 7, 7, 13, 6379, 1628917]⟩,
  ⟨50544702849929377, 5, [2, 2, 2, 2, 2, 3, 11, 17, 61, 7321, 6304673]⟩]

private def lucasPage33 : List LucasRow := [
  ⟨59097442119890627, 2, [2, 1073243, 27532181491]⟩,
  ⟨73467869634582697, 10, [2, 2, 2, 3, 3, 3, 3, 3, 7, 13, 211, 647, 1531, 1987]⟩,
  ⟨143554218709131407, 5, [2, 11, 2557, 23549, 108365261]⟩,
  ⟨166379320891863221, 2, [2, 2, 5, 1327, 2753, 47507, 47933]⟩,
  ⟨178250690949465223, 5, [2, 3, 3, 3, 11, 53, 131, 2011, 3851, 5581]⟩,
  ⟨196837753163384369, 3, [2, 2, 2, 2, 7, 37, 47499457809697]⟩,
  ⟨230088764338664069, 2, [2, 2, 17, 17, 97, 2051945602849]⟩,
  ⟨354584652719343763, 2, [2, 3, 59097442119890627]⟩,
  ⟨555085255645420259, 2, [2, 11, 2837, 8893601686247]⟩,
  ⟨606819449156338057, 5, [2, 2, 2, 3, 19, 29, 58907, 778986167]⟩,
  ⟨837197335075000483, 3, [2, 3, 3, 11, 4228269369065659]⟩,
  ⟨967794128702071679, 7, [2, 7, 9209, 7506586171153]⟩,
  ⟨1132476710598889987, 2, [2, 3, 11, 11, 59, 6211, 13217, 322067]⟩,
  ⟨1651113709150307137, 5, [2, 2, 2, 2, 2, 2, 3, 7, 17, 73, 103, 157, 199, 283, 1087]⟩,
  ⟨2871392081815431791, 7, [2, 5, 7, 11, 5101, 731048936627]⟩,
  ⟨3124914562747294549, 2, [2, 2, 3, 7, 11, 1171579, 2886653113]⟩,
  ⟨3693170746409441903, 5, [2, 11, 73, 402137, 5718469541]⟩,
  ⟨6115909044841454629, 14, [2, 2, 3, 3, 3, 7, 11, 19, 37, 590077, 1772893]⟩,
  ⟨6765811783780036261, 10, [2, 2, 3, 5, 7, 13, 19, 31, 37, 43, 67, 137, 144061]⟩,
  ⟨13625956967612438879, 17, [2, 11, 13, 94951, 319387, 1571029]⟩,
  ⟨13627953404099290499, 2, [2, 11, 547, 1132454163544897]⟩,
  ⟨32147832919817717593, 22, [2, 2, 2, 3, 7, 7, 61, 223, 829, 1063, 1279, 1783]⟩,
  ⟨40911050578149780601, 7, [2, 2, 2, 3, 5, 5, 11, 13, 37, 43, 139, 631, 3416953]⟩,
  ⟨47834644354838156839, 3, [2, 3, 11, 739, 8527, 98519, 1167449]⟩,
  ⟨52198426022458982993, 3, [2, 2, 2, 2, 11, 17, 232189, 75137056459]⟩,
  ⟨62246266355102810647, 3, [2, 3, 17, 79, 101, 179, 47527, 8990239]⟩,
  ⟨63371133947133537493, 5, [2, 2, 3, 11, 60307567, 7960598843]⟩,
  ⟨81042426245204504653, 2, [2, 2, 3, 11, 13, 67, 704888374953941]⟩,
  ⟨128020985937141860471, 17, [2, 5, 1861, 13309, 516879573103]⟩,
  ⟨142543030393176192727, 3, [2, 3, 67, 354584652719343763]⟩,
  ⟨210988204328838971959, 3, [2, 3, 7, 11, 1913, 11510231, 20740403]⟩,
  ⟨228025037356421836807, 5, [2, 3, 3, 11, 6317, 12073, 15100497917]⟩]

private def lucasPage34 : List LucasRow := [
  ⟨434995922491317607327, 5, [2, 3, 977, 3011, 14947, 37379, 44111]⟩,
  ⟨545058655241743911997, 2, [2, 2, 3, 3, 7, 13, 166379320891863221]⟩,
  ⟨548604002128702866067, 3, [2, 3, 3, 3, 3, 7, 7, 19, 53, 2861, 55663, 430957]⟩,
  ⟨579189657172292026411, 3, [2, 3, 5, 11, 23, 1553, 13367, 55219, 66571]⟩,
  ⟨703207451121161180833, 10, [2, 2, 2, 2, 2, 3, 3, 11, 71, 97, 1373, 21881, 1072829]⟩,
  ⟨1050148826719336195721, 3, [2, 2, 2, 5, 11, 53, 71, 4567, 138877837403]⟩,
  ⟨1809873235795386729241, 23, [2, 2, 2, 3, 3, 5, 7, 13, 59, 163, 1741, 3541, 931837]⟩,
  ⟨2346320474383711003267, 2, [2, 3, 11, 23, 71, 101, 137, 881, 5591, 319411]⟩,
  ⟨26550464126812634441687, 5, [2, 11, 29, 43, 967794128702071679]⟩,
  ⟨30223862073379814571187, 2, [2, 3, 7, 13, 1123, 1321, 2791, 5581, 2395537]⟩,
  ⟨54865148032607481054509, 2, [2, 2, 11, 11, 137, 829, 8537, 20233, 5778439]⟩,
  ⟨109912203092239643840221, 10, [2, 2, 3, 3, 5, 7, 7, 7, 19, 127, 199, 523, 29989, 236377]⟩,
  ⟨127343074941179660425013, 2, [2, 2, 5524811, 5762327206359623]⟩,
  ⟨381890583129299203178561, 3, [2, 2, 2, 2, 2, 2, 5, 11, 58193, 39626941, 47047331]⟩,
  ⟨398341412240537151131351, 11, [2, 5, 5, 11, 23, 229, 251101831, 547620341]⟩,
  ⟨751670559138758105956097, 3, [2, 2, 2, 2, 2, 2, 2, 2, 13, 17, 31, 37, 409, 1129, 25085030513]⟩,
  ⟨1782803049176515245950183, 5, [2, 7, 127343074941179660425013]⟩,
  ⟨4532707776990342372167053, 2, [2, 2, 3, 3, 3, 7, 11, 545058655241743911997]⟩,
  ⟨30674838646241970503072021, 2, [2, 2, 5, 17, 743, 3343, 111869, 324689634013]⟩,
  ⟨62808687065057200355608963, 2, [2, 3, 13, 13, 29, 9283, 230088764338664069]⟩,
  ⟨120547934639675608922684101, 2, [2, 2, 3, 3, 5, 5, 7, 13, 17, 31, 73, 103, 149, 653, 7351, 519349]⟩,
  ⟨141451988078598368963321713, 10, [2, 2, 2, 2, 3, 7, 13, 19, 61, 151, 877, 1093, 22651, 8522341]⟩,
  ⟨303309617049998388989376043, 3, [2, 3, 7, 29, 1747, 142543030393176192727]⟩,
  ⟨362759437743508955104646759, 19, [2, 17, 3715757, 2871392081815431791]⟩,
  ⟨493880259161822173380849353, 3, [2, 2, 2, 103, 107, 7607, 84241453, 8741207159]⟩,
  ⟨654310030787252914425733357, 5, [2, 2, 3, 13, 31, 467, 1722739, 168174800019067]⟩,
  ⟨811141785630879065603160541, 17, [2, 2, 3, 5, 36541, 889453, 5336717, 77941349]⟩,
  ⟨9685006281551157807362016979, 2, [2, 3, 3, 17, 13294159051, 2380770923825363]⟩,
  ⟨32142180034067960734115528951, 11, [2, 5, 5, 11, 31, 71, 709, 26561, 61291, 103231, 222841]⟩,
  ⟨62779574892815645663533519513, 5, [2, 2, 2, 3, 3, 3, 7, 13, 17, 17, 37, 43, 109, 251, 1471, 1609, 9601, 11173]⟩,
  ⟨69143236282655104273318909421, 2, [2, 2, 5, 7, 493880259161822173380849353]⟩,
  ⟨112954068984392784784168156157, 2, [2, 2, 13, 2803, 3571, 182509, 1189053246917359]⟩]

private def lucasPage35 : List LucasRow := [
  ⟨607127818287731321660577427051, 3, [2, 3, 5, 5, 11, 19, 151273, 128020985937141860471]⟩,
  ⟨8859813646194068340402291825431, 11, [2, 5, 17, 1699, 30674838646241970503072021]⟩,
  ⟨62065212901958868055012327674641, 3, [2, 2, 2, 2, 5, 7, 7, 17, 97, 233, 941, 189977, 230512752775793]⟩,
  ⟨298001434996696772340986314384801, 11, [2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 17, 107, 229, 3137, 4201, 15601, 161093043169]⟩,
  ⟨400706797255068758036954693985521, 3, [2, 2, 2, 2, 5, 11, 13, 17, 41, 97, 109, 457, 1721441, 6041730265889]⟩,
  ⟨576601210794774030777521445754267, 2, [2, 3, 17, 1318861, 1438537, 1655981, 1799285027599]⟩,
  ⟨751410597400064602523400427092397, 2, [2, 2, 3, 3, 7, 7, 17, 19, 31, 37, 67, 4423, 128674369, 30152894311]⟩,
  ⟨2096940470909067558575566985954393, 5, [2, 2, 2, 7, 673, 282666675661, 196837753163384369]⟩,
  ⟨2664128404134007786366568953129253, 2, [2, 2, 19, 113, 4349, 19319, 516349, 7150653381392141]⟩,
  ⟨3016442826067111579027810742400547, 2, [2, 3, 11, 661, 69143236282655104273318909421]⟩,
  ⟨59416196556663663338167408436938801, 7, [2, 2, 2, 2, 3, 5, 5, 17, 149, 653, 7001, 23873, 35201, 5088070890737]⟩]

def lucasRows : List LucasRow := [lucasPage0, lucasPage1, lucasPage2, lucasPage3, lucasPage4, lucasPage5, lucasPage6, lucasPage7, lucasPage8, lucasPage9, lucasPage10, lucasPage11, lucasPage12, lucasPage13, lucasPage14, lucasPage15, lucasPage16, lucasPage17, lucasPage18, lucasPage19, lucasPage20, lucasPage21, lucasPage22, lucasPage23, lucasPage24, lucasPage25, lucasPage26, lucasPage27, lucasPage28, lucasPage29, lucasPage30, lucasPage31, lucasPage32, lucasPage33, lucasPage34, lucasPage35].flatten

private def bucket0 : List (ℕ × Row) :=   []

private def bucket1 : List (ℕ × Row) :=   [(193, ⟨1, 18, [(4, ⟨[1394714501], 1, 0⟩), (6, ⟨[1208179545301], 1, 0⟩), (10, ⟨[2662289521], 1, 0⟩), (12, ⟨[], 20496159531710402967268271, 73⟩), (16, ⟨[], 1313213303729485733777638349539, 87⟩)], []⟩),
   (257, ⟨1, 13, [(2, ⟨[1087], 1, 0⟩), (4, ⟨[398137391], 1, 0⟩), (6, ⟨[160174771], 1, 0⟩), (8, ⟨[1087], 1, 0⟩), (10, ⟨[54865148032607481054509], 1, 0⟩), (12, ⟨[62808687065057200355608963], 1, 0⟩)], []⟩),
   (449, ⟨1, 7, [(2, ⟨[2083], 1, 0⟩), (4, ⟨[3703062191], 1, 0⟩)], []⟩),
   (577, ⟨1, 5, [(4, ⟨[77053541], 1, 0⟩)], []⟩),
   (641, ⟨0, 5, [], []⟩),
   (769, ⟨0, 4, [], []⟩),
   (1153, ⟨0, 3, [], []⟩),
   (1217, ⟨0, 3, [(2, ⟨[1482307], 1, 0⟩)], []⟩),
   (1409, ⟨0, 2, [], []⟩),
   (1601, ⟨0, 8, [(2, ⟨[673], 1, 0⟩), (6, ⟨[2843], 1, 0⟩)], [(163, 68)]⟩),
   (2113, ⟨0, 2, [], []⟩),
   (6529, ⟨0, 4, [], [(491, 35)]⟩),
   (13441, ⟨0, 3, [], [(26881, 26)]⟩),
   (26881, ⟨0, 13, [(1, ⟨[13441], 1, 0⟩), (10, ⟨[], 2940326529998008443733812021851055130676633, 123⟩), (12, ⟨[], 33998381749080903053820358863163617092574940526519, 143⟩)], [(67, 182)]⟩),
   (40897, ⟨0, 1, [], [(881, 10)]⟩),
   (62081, ⟨0, 2, [], [(757, 31)]⟩),
   (147073, ⟨0, 3, [], [(383, 51)]⟩),
   (9170881, ⟨0, 7, [(6, ⟨[], 489297707644466946169672351971881801, 103⟩)], [(139, 159)]⟩),
   (262209281, ⟨0, 5, [], [(127, 129)]⟩),
   (16912503169, ⟨0, 3, [], [(89, 75)]⟩),
   (52753304641, ⟨0, 1, [], [(479, 19)]⟩),
   (24674378796673, ⟨0, 2, [], [(197, 78)]⟩),
   (1651113709150307137, ⟨0, 1, [], [(1087, 49)]⟩),
   (381890583129299203178561, ⟨0, 1, [], [(1087, 8)]⟩),
   (751670559138758105956097, ⟨0, 2, [], [(31, 99)]⟩)]

private def bucket2 : List (ℕ × Row) :=   []

private def bucket3 : List (ℕ × Row) :=   [(67, ⟨185, 34, [(4, ⟨[26881], 1, 0⟩), (6, ⟨[522061, 175897], 1, 0⟩), (10, ⟨[1890149702927663], 1, 0⟩), (12, ⟨[126867415853933, 5279], 1, 0⟩), (16, ⟨[443], 2443553221327662287419, 62⟩), (18, ⟨[751410597400064602523400427092397], 1, 0⟩), (22, ⟨[], 15141765868890987213265947337790570432357, 116⟩), (24, ⟨[26881], 1, 0⟩), (28, ⟨[], 163044360967198550222223840302868050243276539, 128⟩), (30, ⟨[], 9002315813304505767134633721874848374856778467448319, 151⟩)], []⟩),
   (131, ⟨29, 25, [(2, ⟨[17293], 1, 0⟩), (6, ⟨[189967, 211093], 1, 0⟩), (8, ⟨[17293], 1, 0⟩), (10, ⟨[15401, 1453], 1, 0⟩), (16, ⟨[], 7579990718342723909594243943849697, 98⟩), (18, ⟨[], 227811244689105928218120525955174519, 102⟩), (20, ⟨[17293], 1, 0⟩), (22, ⟨[], 21169179259842295601898786882680246643293, 117⟩)], []⟩),
   (643, ⟨1, 5, [(4, ⟨[4216801], 1, 0⟩)], []⟩),
   (1091, ⟨0, 3, [(2, ⟨[1191373], 1, 0⟩)], []⟩),
   (1283, ⟨0, 2, [], []⟩),
   (1667, ⟨0, 2, [], []⟩),
   (1987, ⟨1, 7, [(4, ⟨[15595887414521], 1, 0⟩), (6, ⟨[11467], 1, 0⟩)], [(647, 62)]⟩),
   (2179, ⟨0, 2, [], []⟩),
   (2243, ⟨0, 2, [], []⟩),
   (10243, ⟨0, 3, [], [(563, 28)]⟩),
   (10627, ⟨0, 4, [], [(191, 51)]⟩),
   (29251, ⟨0, 3, [], [(19, 39)]⟩),
   (78787, ⟨0, 1, [], [(1223, 1)]⟩),
   (104707, ⟨0, 1, [], [(467, 2)]⟩),
   (1482307, ⟨0, 1, [], [(1217, 1)]⟩),
   (3044803, ⟨0, 4, [], [(19, 76)]⟩),
   (3482179, ⟨0, 4, [], [(2053, 86)]⟩),
   (21472771, ⟨0, 1, [], [(523, 14)]⟩),
   (45869891, ⟨0, 2, [], [(379, 34)]⟩),
   (58735811, ⟨0, 1, [], [(1301, 20)]⟩),
   (745603139, ⟨1, 4, [(2, ⟨[17933033601040531], 1, 0⟩)], [(137, 94)]⟩),
   (17615988547, ⟨0, 2, [], [(41, 38)]⟩),
   (802198966531, ⟨0, 1, [], [(113, 32)]⟩),
   (1812169199976451, ⟨0, 1, [], [(349, 24)]⟩),
   (1132476710598889987, ⟨0, 1, [], [(269, 7)]⟩),
   (13627953404099290499, ⟨0, 2, [], [(139, 116)]⟩),
   (2346320474383711003267, ⟨0, 2, [], [(137, 89)]⟩),
   (62808687065057200355608963, ⟨0, 1, [], [(257, 5)]⟩)]

private def bucket4 : List (ℕ × Row) :=   []

private def bucket5 : List (ℕ × Row) :=   [(197, ⟨0, 21, [(2, ⟨[2053], 1, 0⟩), (4, ⟨[2311, 661, 991], 1, 0⟩), (8, ⟨[2053], 1, 0⟩), (10, ⟨[24674378796673], 1, 0⟩), (12, ⟨[], 3434036198152417405310170981, 80⟩), (14, ⟨[2053], 1, 0⟩), (16, ⟨[9685006281551157807362016979], 1, 0⟩), (18, ⟨[], 1050918067319996757153479109431053593137, 113⟩)], [(262321, 22)]⟩),
   (389, ⟨1, 8, [(4, ⟨[126631], 1, 0⟩), (6, ⟨[148933], 1, 0⟩)], []⟩),
   (709, ⟨0, 15, [(4, ⟨[222841], 1, 0⟩), (6, ⟨[8407757, 351837221], 1, 0⟩), (10, ⟨[32142180034067960734115528951], 1, 0⟩), (12, ⟨[], 16157263201705316569785928208618341, 99⟩)], [(227, 99)]⟩),
   (773, ⟨1, 4, [(2, ⟨[598303], 1, 0⟩)], []⟩),
   (1093, ⟨0, 4, [], [(941, 8)]⟩),
   (1669, ⟨0, 2, [], []⟩),
   (1733, ⟨0, 2, [], []⟩),
   (1861, ⟨0, 2, [], []⟩),
   (2053, ⟨0, 14, [(4, ⟨[2398471], 1, 0⟩), (6, ⟨[3482179], 1, 0⟩), (10, ⟨[], 18508517525380638151201411, 73⟩), (12, ⟨[], 5608916637762804392160121986403692383461, 115⟩)], [(197, 139)]⟩),
   (2309, ⟨0, 2, [], []⟩),
   (3461, ⟨0, 2, [], [(3019, 11)]⟩),
   (148933, ⟨0, 1, [], [(389, 15)]⟩),
   (1353733, ⟨0, 1, [], [(1163, 2)]⟩),
   (43435141, ⟨0, 3, [], [(269, 64)]⟩),
   (1394714501, ⟨1, 4, [(2, ⟨[421], 1, 0⟩)], [(193, 105)]⟩),
   (120547934639675608922684101, ⟨0, 2, [], [(149, 88)]⟩)]

private def bucket6 : List (ℕ × Row) :=   []

private def bucket7 : List (ℕ × Row) :=   [(71, ⟨231, 23, [(2, ⟨[5113], 1, 0⟩), (8, ⟨[5113], 1, 0⟩), (10, ⟨[143554218709131407], 1, 0⟩), (12, ⟨[], 16644106779792822721873, 64⟩), (16, ⟨[], 1769685071205156724258530383, 79⟩), (18, ⟨[], 2132114804102901616229953146908089, 96⟩), (22, ⟨[], 24527216503956734742426433686815072137, 108⟩)], []⟩),
   (199, ⟨2, 19, [(4, ⟨[22199431], 1, 0⟩), (6, ⟨[11552213, 883], 1, 0⟩), (10, ⟨[], 8898687692644312818091, 63⟩), (12, ⟨[], 3876366244480481751001438801, 80⟩), (16, ⟨[], 6079069502027441361285577335138558401, 106⟩), (18, ⟨[], 574551864796631755007804649281198212979, 112⟩)], [(313, 2), (4271, 8)]⟩),
   (263, ⟨0, 13, [(4, ⟨[4802611441], 1, 0⟩), (6, ⟨[192750517], 1, 0⟩), (10, ⟨[3124914562747294549], 1, 0⟩), (12, ⟨[], 162380835016318135643005373, 76⟩)], []⟩),
   (647, ⟨1, 9, [(2, ⟨[1987], 1, 0⟩), (4, ⟨[15954977651], 1, 0⟩), (6, ⟨[73467869634582697], 1, 0⟩), (8, ⟨[1987], 1, 0⟩)], [(43, 41)]⟩),
   (839, ⟨0, 4, [(2, ⟨[704761], 1, 0⟩)], []⟩),
   (967, ⟨1, 4, [], [(97, 4), (431, 6), (1109, 3)]⟩),
   (1031, ⟨0, 3, [], []⟩),
   (1223, ⟨0, 3, [(2, ⟨[78787], 1, 0⟩)], []⟩),
   (1543, ⟨0, 2, [], []⟩),
   (1607, ⟨0, 2, [], []⟩),
   (2311, ⟨1, 10, [], [(197, 101)]⟩),
   (3911, ⟨0, 2, [], [(29, 17)]⟩),
   (4231, ⟨0, 3, [], [(262321, 24)]⟩),
   (4999, ⟨1, 4, [], [(227, 44)]⟩),
   (8647, ⟨0, 1, [], [(17293, 2)]⟩),
   (20359, ⟨1, 4, [], [(97, 56)]⟩),
   (45319, ⟨1, 7, [(4, ⟨[27935336611728311], 1, 0⟩)], [(11, 104)]⟩),
   (67271, ⟨0, 6, [], [(1783, 83)]⟩),
   (75527, ⟨0, 4, [], [(83, 64)]⟩),
   (257351, ⟨0, 2, [], [(383, 34)]⟩),
   (263047, ⟨0, 1, [], [(401, 13)]⟩),
   (492103, ⟨0, 5, [(4, ⟨[], 58644182018092057118321, 66⟩)], [(701, 76)]⟩),
   (2398471, ⟨0, 6, [], [(2053, 108)]⟩),
   (22199431, ⟨0, 5, [], [(199, 110)]⟩),
   (251101831, ⟨0, 4, [], [(229, 91)]⟩),
   (713406215047, ⟨0, 1, [], [(419, 10)]⟩),
   (10768274427527, ⟨0, 2, [], [(5113, 57)]⟩),
   (178250690949465223, ⟨0, 3, [], [(53, 137)]⟩),
   (228025037356421836807, ⟨0, 1, [], [(15100497917, 47)]⟩)]

private def bucket8 : List (ℕ × Row) :=   []

private def bucket9 : List (ℕ × Row) :=   [(73, ⟨220, 23, [(4, ⟨[28792661], 1, 0⟩), (6, ⟨[153436090543], 1, 0⟩), (10, ⟨[461561], 1, 0⟩), (12, ⟨[], 23220132047135956749181, 65⟩), (16, ⟨[], 4813218291433505544005977993, 80⟩), (18, ⟨[], 3514000717681733693029076371283563, 97⟩), (22, ⟨[], 99791439254898834712459730799116101807103, 119⟩)], []⟩),
   (137, ⟨32, 23, [(4, ⟨[319411], 1, 0⟩), (6, ⟨[745603139, 8933], 1, 0⟩), (10, ⟨[2346320474383711003267], 1, 0⟩), (12, ⟨[], 44038088983707871820318461, 74⟩), (16, ⟨[8859813646194068340402291825431], 1, 0⟩), (18, ⟨[], 291173513911804236660449587340421782827, 111⟩), (22, ⟨[], 74274623263518725293909712384249177000468947, 127⟩)], []⟩),
   (457, ⟨0, 7, [(4, ⟨[43713558101], 1, 0⟩), (6, ⟨[1590233913227], 1, 0⟩)], []⟩),
   (521, ⟨0, 6, [(2, ⟨[283], 1, 0⟩)], []⟩),
   (1033, ⟨0, 3, [], []⟩),
   (1097, ⟨1, 3, [(2, ⟨[1204507], 1, 0⟩)], []⟩),
   (1289, ⟨1, 2, [], [(79, 1)]⟩),
   (1481, ⟨0, 2, [], []⟩),
   (1609, ⟨0, 2, [], []⟩),
   (1801, ⟨0, 2, [], []⟩),
   (1993, ⟨0, 2, [], []⟩),
   (5897, ⟨1, 2, [], [(227, 21)]⟩),
   (14281, ⟨0, 3, [], [(727, 26)]⟩),
   (35401, ⟨0, 1, [], [(587, 7)]⟩),
   (44041, ⟨0, 2, [], [(409, 29)]⟩),
   (379721, ⟨0, 2, [], [(223, 37)]⟩),
   (1793161, ⟨0, 5, [], [(157, 95)]⟩),
   (19587401, ⟨0, 2, [], [(727, 48)]⟩),
   (606819449156338057, ⟨0, 2, [], [(778986167, 101)]⟩),
   (1050148826719336195721, ⟨0, 2, [], [(173, 72)]⟩)]

private def bucket10 : List (ℕ × Row) :=   []

private def bucket11 : List (ℕ × Row) :=   [(11, ⟨2351, 36, [(6, ⟨[45319], 1, 0⟩), (10, ⟨[1806113, 15797], 1, 0⟩), (12, ⟨[3158528101], 1, 0⟩), (16, ⟨[50544702849929377], 1, 0⟩), (18, ⟨[6115909044841454629], 1, 0⟩), (22, ⟨[3740221981231], 1, 0⟩), (28, ⟨[303309617049998388989376043], 1, 0⟩), (30, ⟨[], 19194342495775048050414684129181, 90⟩)], []⟩),
   (139, ⟨2, 27, [(4, ⟨[9170881], 1, 0⟩), (6, ⟨[87683177, 2857], 1, 0⟩), (10, ⟨[13627953404099290499], 1, 0⟩), (12, ⟨[6449], 8124954544332435409289, 63⟩), (16, ⟨[], 19560165178137036206087495923461281, 99⟩), (18, ⟨[], 901961697868223571689299543525526039, 104⟩), (22, ⟨[], 6133854690300195978932877329503506178292181307, 133⟩), (24, ⟨[9170881], 1, 0⟩)], []⟩),
   (331, ⟨1, 21, [(6, ⟨[2180921, 604842197], 1, 0⟩), (10, ⟨[703207451121161180833], 1, 0⟩), (12, ⟨[], 32732118109864405795854003701, 82⟩), (16, ⟨[], 67830275161005444367425472761751089371, 109⟩), (18, ⟨[], 2281486702512879669534227181923814808490872549, 131⟩)], [(4271, 91)]⟩),
   (523, ⟨0, 6, [(4, ⟨[21472771], 1, 0⟩)], []⟩),
   (587, ⟨1, 5, [(2, ⟨[631], 1, 0⟩), (4, ⟨[35401], 1, 0⟩)], []⟩),
   (907, ⟨0, 3, [], []⟩),
   (971, ⟨0, 3, [], []⟩),
   (1163, ⟨0, 3, [(2, ⟨[1353733], 1, 0⟩)], []⟩),
   (1291, ⟨0, 3, [], [(1063, 1)]⟩),
   (1483, ⟨0, 2, [], []⟩),
   (1867, ⟨0, 2, [], []⟩),
   (1931, ⟨0, 2, [], []⟩),
   (2251, ⟨0, 2, [], []⟩),
   (2699, ⟨1, 4, [], [(43, 36)]⟩),
   (3019, ⟨1, 10, [(4, ⟨[2551, 3461], 1, 0⟩), (6, ⟨[11257], 1, 0⟩)], [(239, 107)]⟩),
   (7883, ⟨0, 1, [], [(439, 7)]⟩),
   (8011, ⟨1, 10, [(6, ⟨[], 709205509254418541, 51⟩)], [(89, 126)]⟩),
   (11467, ⟨0, 1, [], [(1987, 9)]⟩),
   (13003, ⟨1, 4, [], [(83, 53)]⟩),
   (88523, ⟨1, 2, [], [(691, 33)]⟩),
   (735307, ⟨0, 1, [], [(857, 11)]⟩),
   (7908811, ⟨0, 4, [], [(31, 76)]⟩),
   (95483851, ⟨0, 4, [], [(233, 80)]⟩),
   (215227848907, ⟨0, 2, [], [(229, 75)]⟩),
   (1590233913227, ⟨0, 1, [], [(457, 4)]⟩)]

private def bucket12 : List (ℕ × Row) :=   []

private def bucket13 : List (ℕ × Row) :=   [(269, ⟨1, 12, [(4, ⟨[43435141], 1, 0⟩), (6, ⟨[25229], 1, 0⟩), (10, ⟨[859, 1132476710598889987], 1, 0⟩)], []⟩),
   (397, ⟨0, 8, [(4, ⟨[24903325661], 1, 0⟩), (6, ⟨[1149457], 1, 0⟩)], []⟩),
   (461, ⟨1, 7, [(2, ⟨[571], 1, 0⟩), (6, ⟨[9619414659135667], 1, 0⟩)], []⟩),
   (653, ⟨1, 5, [(4, ⟨[534027881], 1, 0⟩)], []⟩),
   (1229, ⟨0, 3, [], []⟩),
   (1549, ⟨0, 2, [], []⟩),
   (1613, ⟨0, 2, [], []⟩),
   (1741, ⟨0, 2, [], []⟩),
   (1933, ⟨0, 2, [], []⟩),
   (1997, ⟨0, 2, [], []⟩),
   (5581, ⟨0, 15, [(1, ⟨[2791], 1, 0⟩), (6, ⟨[30223862073379814571187], 1, 0⟩), (10, ⟨[], 29322301079715516700458494403797892911, 108⟩), (12, ⟨[], 6023215009534896223606007151546520223941, 115⟩)], [(53, 172)]⟩),
   (17293, ⟨2, 12, [(4, ⟨[232611722621, 384481], 1, 0⟩), (6, ⟨[], 26745280894946221262915443, 73⟩), (10, ⟨[], 217438200001868983714525970991485987709613, 120⟩)], [(131, 157)]⟩),
   (25229, ⟨0, 4, [], [(269, 48)]⟩),
   (27277, ⟨0, 4, [], [(1214826131, 45)]⟩),
   (522061, ⟨0, 6, [], [(67, 100)]⟩),
   (1191373, ⟨0, 1, [], [(1091, 4)]⟩),
   (5336717, ⟨1, 6, [(4, ⟨[811141785630879065603160541], 1, 0⟩)], [(23, 127)]⟩),
   (8407757, ⟨0, 2, [], [(709, 46)]⟩),
   (48063373, ⟨0, 1, [], [(409, 12)]⟩),
   (81042426245204504653, ⟨0, 2, [], [(149, 103)]⟩),
   (4532707776990342372167053, ⟨0, 1, [], [(1471, 12)]⟩)]

private def bucket14 : List (ℕ × Row) :=   []

private def bucket15 : List (ℕ × Row) :=   [(79, ⟨148, 30, [(4, ⟨[39449441], 1, 0⟩), (6, ⟨[2017, 337], 1, 0⟩), (10, ⟨[1750258119644519], 1, 0⟩), (16, ⟨[], 22632301735946234172923888087, 82⟩), (18, ⟨[], 14548564098806166089741452511749681, 99⟩), (22, ⟨[], 86739285180191668834361372170565364637, 110⟩), (24, ⟨[39449441], 1, 0⟩), (28, ⟨[], 2334742737174407352974986322641252085177672950050259, 149⟩)], []⟩),
   (271, ⟨0, 12, [(6, ⟨[9170197], 1, 0⟩), (10, ⟨[], 1047564066355114845263, 61⟩)], []⟩),
   (463, ⟨0, 7, [(4, ⟨[52274161], 1, 0⟩)], []⟩),
   (719, ⟨1, 4, [(2, ⟨[1063], 1, 0⟩)], []⟩),
   (911, ⟨0, 16, [(2, ⟨[830833], 1, 0⟩), (8, ⟨[830833], 1, 0⟩), (10, ⟨[], 5882825302415039208094793083, 80⟩)], [(19, 127)]⟩),
   (1039, ⟨0, 3, [], []⟩),
   (1103, ⟨0, 3, [], []⟩),
   (1231, ⟨0, 3, [], []⟩),
   (1423, ⟨0, 2, [], []⟩),
   (1487, ⟨0, 2, [], []⟩),
   (1871, ⟨0, 2, [], []⟩),
   (1999, ⟨0, 2, [], []⟩),
   (2063, ⟨0, 2, [], []⟩),
   (189967, ⟨0, 4, [], [(131, 70)]⟩),
   (510031, ⟨0, 3, [], [(349, 41)]⟩),
   (3144079, ⟨0, 4, [], [(173, 86)]⟩),
   (55918991, ⟨0, 1, [], [(499, 16)]⟩),
   (947963087, ⟨0, 1, [], [(227, 24)]⟩),
   (4338835663, ⟨0, 4, [], [(181, 124)]⟩),
   (143554218709131407, ⟨0, 2, [], [(71, 77)]⟩)]

private def bucket16 : List (ℕ × Row) :=   []

private def bucket17 : List (ℕ × Row) :=   [(17, ⟨1514, 15, [(2, ⟨[307], 1, 0⟩), (4, ⟨[88741], 1, 0⟩), (6, ⟨[25646167], 1, 0⟩), (8, ⟨[307], 1, 0⟩), (10, ⟨[2141993519227], 1, 0⟩), (12, ⟨[2919196853], 1, 0⟩), (14, ⟨[307], 1, 0⟩)], []⟩),
   (337, ⟨1, 10, [(4, ⟨[12936304421], 1, 0⟩)], [(79, 5)]⟩),
   (401, ⟨0, 8, [(6, ⟨[263047], 1, 0⟩)], []⟩),
   (593, ⟨1, 5, [(2, ⟨[2161], 1, 0⟩), (4, ⟨[56277101], 1, 0⟩)], []⟩),
   (977, ⟨0, 3, [], []⟩),
   (1297, ⟨0, 2, [], []⟩),
   (1361, ⟨0, 2, [], []⟩),
   (1489, ⟨0, 2, [], []⟩),
   (1553, ⟨0, 2, [], []⟩),
   (1873, ⟨0, 2, [], []⟩),
   (2129, ⟨1, 3, [(2, ⟨[4534771], 1, 0⟩)], [(23, 11)]⟩),
   (4177, ⟨0, 3, [], [(5279, 20)]⟩),
   (183569, ⟨0, 3, [], [(191, 40)]⟩),
   (212561, ⟨0, 1, [], [(619, 5)]⟩),
   (292561, ⟨0, 8, [(6, ⟨[], 688306226466406670842286517497, 86⟩)], [(23, 136)]⟩),
   (628561, ⟨0, 3, [], [(93853931, 53)]⟩),
   (1149457, ⟨0, 1, [], [(397, 14)]⟩),
   (13080080081, ⟨0, 3, [], [(5113, 82)]⟩),
   (37226181521, ⟨0, 1, [], [(439, 24)]⟩),
   (64141071121, ⟨0, 1, [], [(503, 16)]⟩),
   (219857721169, ⟨0, 2, [], [(11552213, 38)]⟩),
   (1855860368209, ⟨0, 3, [], [(37, 95)]⟩),
   (8224356155341457, ⟨0, 2, [], [(97, 75)]⟩),
   (52198426022458982993, ⟨0, 2, [], [(181, 94)]⟩),
   (62065212901958868055012327674641, ⟨0, 1, [], [(97, 105)]⟩)]

private def bucket18 : List (ℕ × Row) :=   []

private def bucket19 : List (ℕ × Row) :=   [(19, ⟨1261, 34, [(4, ⟨[911], 1, 0⟩), (6, ⟨[70841], 1, 0⟩), (10, ⟨[104281, 62060021], 1, 0⟩), (12, ⟨[133338869, 29251], 1, 0⟩), (16, ⟨[3044803], 1, 0⟩), (18, ⟨[109912203092239643840221], 1, 0⟩), (22, ⟨[], 22032686660724825185699, 64⟩), (24, ⟨[911], 1, 0⟩), (28, ⟨[], 49020077085866095408697255245043, 92⟩), (30, ⟨[], 243270318891483838103593381595151809701, 111⟩)], []⟩),
   (83, ⟨112, 32, [(2, ⟨[367], 1, 0⟩), (4, ⟨[48037081], 1, 0⟩), (6, ⟨[11411291417], 1, 0⟩), (8, ⟨[367], 1, 0⟩), (10, ⟨[75527, 13003, 15991874273], 1, 0⟩), (12, ⟨[1423319, 43580447], 1, 0⟩), (14, ⟨[367], 1, 0⟩), (16, ⟨[8161], 1221859590609954454331, 61⟩), (18, ⟨[6689], 443158482123528695131558369, 77⟩), (20, ⟨[367], 1, 0⟩), (22, ⟨[], 35717776412461579780294661897628959210459, 117⟩), (24, ⟨[48037081], 1, 0⟩), (26, ⟨[367], 1, 0⟩), (28, ⟨[], 548846408341430561173644534233476209064433838750797161, 156⟩), (30, ⟨[], 12157565617569502044775682303326101621366188794708172483, 160⟩)], []⟩),
   (211, ⟨0, 16, [(10, ⟨[2069, 3693170746409441903], 1, 0⟩), (12, ⟨[], 59728461534428847978185603, 74⟩)], []⟩),
   (467, ⟨1, 7, [(2, ⟨[11503], 1, 0⟩), (4, ⟨[3409261], 1, 0⟩), (6, ⟨[104707], 1, 0⟩)], []⟩),
   (659, ⟨0, 5, [(4, ⟨[993821], 1, 0⟩)], []⟩),
   (787, ⟨0, 4, [], []⟩),
   (1171, ⟨0, 3, [], []⟩),
   (1427, ⟨0, 2, [], []⟩),
   (1619, ⟨0, 2, [], []⟩),
   (1747, ⟨0, 2, [], []⟩),
   (1811, ⟨0, 2, [], []⟩),
   (2003, ⟨0, 2, [], []⟩),
   (2131, ⟨0, 2, [], []⟩),
   (4051, ⟨0, 2, [], [(797, 13)]⟩),
   (4691, ⟨0, 3, [(2, ⟨[2203], 1, 0⟩)], [(59, 22)]⟩),
   (6163, ⟨0, 1, [], [(39449441, 5)]⟩),
   (193811, ⟨0, 1, [], [(677, 1)]⟩),
   (627091, ⟨1, 7, [(6, ⟨[2096940470909067558575566985954393], 1, 0⟩)], [(107, 119)]⟩),
   (6038099, ⟨0, 7, [(4, ⟨[], 40097912790644244031, 56⟩), (6, ⟨[], 229677785935338392195790262700798641591, 111⟩)], [(43, 141)]⟩),
   (130298323, ⟨0, 1, [], [(277, 21)]⟩),
   (1214826131, ⟨0, 4, [(2, ⟨[27277], 1, 0⟩)], [(107, 105)]⟩),
   (2157039208787, ⟨0, 2, [], [(283, 75)]⟩),
   (17933033601040531, ⟨0, 1, [], [(745603139, 35)]⟩),
   (548604002128702866067, ⟨0, 1, [], [(2861, 3)]⟩),
   (9685006281551157807362016979, ⟨0, 1, [], [(197, 33)]⟩)]

private def bucket20 : List (ℕ × Row) :=   []

private def bucket21 : List (ℕ × Row) :=   [(149, ⟨1, 25, [(4, ⟨[691, 2861], 1, 0⟩), (6, ⟨[11016462577051], 1, 0⟩), (10, ⟨[81042426245204504653], 1, 0⟩), (12, ⟨[120547934639675608922684101], 1, 0⟩), (16, ⟨[59416196556663663338167408436938801], 1, 0⟩), (18, ⟨[], 642522639919381388100659831811241267, 104⟩), (22, ⟨[], 13833261925446870758906494404386428658340416933, 134⟩), (24, ⟨[691], 1, 0⟩)], []⟩),
   (277, ⟨0, 13, [(4, ⟨[5908670381], 1, 0⟩), (6, ⟨[119981, 130298323], 1, 0⟩), (10, ⟨[], 39837637452925553691341, 65⟩), (12, ⟨[654310030787252914425733357], 1, 0⟩)], [(4271, 9)]⟩),
   (661, ⟨1, 6, [], [(197, 17)]⟩),
   (853, ⟨0, 4, [], []⟩),
   (1109, ⟨1, 3, [(2, ⟨[967], 1, 0⟩)], []⟩),
   (1237, ⟨0, 3, [], []⟩),
   (1301, ⟨0, 8, [(2, ⟨[997, 1699], 1, 0⟩), (6, ⟨[58735811], 1, 0⟩)], [(163, 62)]⟩),
   (1429, ⟨0, 2, [], []⟩),
   (1493, ⟨0, 2, [], []⟩),
   (1621, ⟨1, 6, [], [(307, 48)]⟩),
   (1877, ⟨0, 2, [], []⟩),
   (2069, ⟨1, 4, [], [(211, 32)]⟩),
   (3541, ⟨0, 8, [(6, ⟨[], 1971869752912886480347, 61⟩)], [(59, 81)]⟩),
   (6037, ⟨0, 3, [], [(509, 33)]⟩),
   (6101, ⟨0, 6, [], [(1723, 71)]⟩),
   (14869, ⟨0, 1, [], [(479, 1)]⟩),
   (128341, ⟨0, 2, [], [(70841, 27)]⟩),
   (211093, ⟨0, 4, [], [(131, 59)]⟩),
   (684757, ⟨0, 1, [], [(827, 12)]⟩),
   (1768661, ⟨0, 2, [], [(433, 25)]⟩),
   (9170197, ⟨0, 3, [], [(271, 48)]⟩),
   (11552213, ⟨1, 4, [(2, ⟨[219857721169], 1, 0⟩)], [(199, 85)]⟩),
   (28792661, ⟨0, 5, [], [(73, 115)]⟩),
   (604842197, ⟨0, 2, [], [(331, 58)]⟩),
   (2229158741, ⟨0, 1, [], [(607, 6)]⟩),
   (43713558101, ⟨0, 1, [], [(457, 22)]⟩),
   (145159381141, ⟨0, 1, [], [(617, 5)]⟩),
   (1208179545301, ⟨0, 3, [], [(193, 89)]⟩),
   (3124914562747294549, ⟨0, 1, [], [(263, 19)]⟩),
   (63371133947133537493, ⟨0, 2, [], [(7960598843, 104)]⟩)]

private def bucket22 : List (ℕ × Row) :=   []

private def bucket23 : List (ℕ × Row) :=   [(23, ⟨1001, 34, [(4, ⟨[292561], 1, 0⟩), (6, ⟨[5336717], 1, 0⟩), (10, ⟨[3937230404603], 1, 0⟩), (12, ⟨[480393499], 1, 0⟩), (16, ⟨[62246266355102810647], 1, 0⟩), (18, ⟨[2129], 1593054163875287385497, 61⟩), (22, ⟨[], 1597216194112486480522357, 70⟩), (24, ⟨[292561], 1, 0⟩), (28, ⟨[], 346361707161442899450733625059757, 94⟩), (30, ⟨[], 74325910099840061343679988572167405743833, 118⟩)], []⟩),
   (151, ⟨1, 30, [(6, ⟨[7960598843, 1499], 1, 0⟩), (10, ⟨[18145704541823], 1, 0⟩), (12, ⟨[141451988078598368963321713], 1, 0⟩), (16, ⟨[], 73538851834886948286116255722820417, 101⟩), (18, ⟨[], 551384202790942883219906855223948809, 103⟩), (22, ⟨[], 159764764739136995908858213297392839887603, 119⟩), (28, ⟨[], 10333327940128053377465393536117755205850522803739374960650929, 177⟩)], [(59, 45)]⟩),
   (599, ⟨1, 5, [(4, ⟨[2221], 1, 0⟩)], []⟩),
   (727, ⟨0, 12, [(4, ⟨[19587401, 14281], 1, 0⟩), (6, ⟨[19481464031], 1, 0⟩), (10, ⟨[], 3754474972017656226859415227, 80⟩)], [(281, 76)]⟩),
   (919, ⟨0, 3, [], []⟩),
   (983, ⟨0, 3, [(2, ⟨[9391], 1, 0⟩)], []⟩),
   (1303, ⟨0, 4, [], [(359, 21)]⟩),
   (1367, ⟨0, 2, [], []⟩),
   (1559, ⟨0, 2, [], []⟩),
   (1879, ⟨0, 2, [], []⟩),
   (12503, ⟨0, 2, [], [(157, 25)]⟩),
   (30103, ⟨1, 9, [(4, ⟨[4651], 1, 0⟩), (6, ⟨[], 242624280173460781009, 59⟩)], [(173, 132)]⟩),
   (1423319, ⟨1, 4, [], [(83, 82)]⟩),
   (2922391, ⟨0, 1, [], [(1709, 19)]⟩),
   (25646167, ⟨0, 2, [], [(17, 37)]⟩),
   (208097431, ⟨0, 1, [], [(547, 11)]⟩),
   (6114099671, ⟨0, 1, [], [(509, 15)]⟩),
   (1274564409623, ⟨1, 3, [(2, ⟨[332144352187], 1, 0⟩)], [(307, 89)]⟩),
   (62246266355102810647, ⟨0, 2, [], [(23, 81)]⟩),
   (26550464126812634441687, ⟨0, 1, [], [(239, 43)]⟩),
   (398341412240537151131351, ⟨0, 1, [], [(229, 44)]⟩),
   (8859813646194068340402291825431, ⟨0, 1, [], [(137, 46)]⟩)]

private def bucket24 : List (ℕ × Row) :=   []

private def bucket25 : List (ℕ × Row) :=   [(89, ⟨155, 22, [(2, ⟨[8011], 1, 0⟩), (4, ⟨[701, 691], 1, 0⟩), (6, ⟨[502628805631], 1, 0⟩), (8, ⟨[8011], 1, 0⟩), (10, ⟨[16912503169], 1, 0⟩), (12, ⟨[29785404613009501], 1, 0⟩), (14, ⟨[8011], 1, 0⟩), (16, ⟨[], 38319879329876787695150038009, 83⟩), (18, ⟨[], 124144491546329200451312931487339291, 102⟩), (20, ⟨[8011], 1, 0⟩)], []⟩),
   (281, ⟨1, 12, [(2, ⟨[727], 1, 0⟩), (8, ⟨[727], 1, 0⟩), (10, ⟨[], 3080431016586387089431411, 71⟩)], []⟩),
   (409, ⟨0, 8, [(4, ⟨[44041], 1, 0⟩), (6, ⟨[48063373], 1, 0⟩)], []⟩),
   (601, ⟨0, 5, [], []⟩),
   (857, ⟨0, 4, [(2, ⟨[735307], 1, 0⟩)], []⟩),
   (1049, ⟨0, 3, [], []⟩),
   (1433, ⟨0, 2, [], []⟩),
   (1753, ⟨0, 2, [], []⟩),
   (2137, ⟨0, 2, [], []⟩),
   (3673, ⟨0, 1, [], [(1151, 2)]⟩),
   (28057, ⟨0, 10, [(4, ⟨[26383494491], 1, 0⟩)], [(167, 141)]⟩),
   (104281, ⟨1, 6, [], [(19, 100)]⟩),
   (175897, ⟨1, 4, [], [(67, 70)]⟩),
   (552793, ⟨0, 1, [], [(743, 16)]⟩),
   (6718489, ⟨0, 2, [], [(293, 40)]⟩),
   (48037081, ⟨0, 8, [(1, ⟨[10037], 1, 0⟩)], [(83, 179)]⟩),
   (232096537, ⟨0, 2, [], [(311, 34)]⟩),
   (1706822489, ⟨0, 1, [], [(433, 7)]⟩),
   (11411291417, ⟨1, 5, [(2, ⟨[156841], 1, 0⟩), (4, ⟨[], 37597818199417207659191916514063308391, 109⟩)], [(83, 166)]⟩),
   (100648118041, ⟨0, 1, [], [(563, 10)]⟩),
   (32147832919817717593, ⟨0, 1, [], [(1783, 62)]⟩),
   (1809873235795386729241, ⟨0, 1, [], [(59, 22)]⟩),
   (62779574892815645663533519513, ⟨0, 1, [], [(251, 53)]⟩),
   (2096940470909067558575566985954393, ⟨0, 1, [], [(627091, 3)]⟩)]

private def bucket26 : List (ℕ × Row) :=   []

private def bucket27 : List (ℕ × Row) :=   [(283, ⟨1, 16, [(4, ⟨[5064511], 1, 0⟩), (6, ⟨[2157039208787], 1, 0⟩), (10, ⟨[188686763], 1, 0⟩), (12, ⟨[], 128034808568577646348913, 67⟩)], [(521, 32)]⟩),
   (347, ⟨1, 9, [(4, ⟨[46753151], 1, 0⟩), (6, ⟨[44236319], 1, 0⟩)], []⟩),
   (859, ⟨1, 4, [], [(269, 9)]⟩),
   (1051, ⟨0, 9, [], [(307, 57)]⟩),
   (1307, ⟨0, 2, [], []⟩),
   (1499, ⟨1, 2, [], [(151, 4)]⟩),
   (1627, ⟨0, 2, [], []⟩),
   (2011, ⟨0, 2, [], []⟩),
   (2203, ⟨0, 2, [], [(4691, 4)]⟩),
   (2267, ⟨0, 2, [], []⟩),
   (2843, ⟨0, 3, [], [(1601, 21)]⟩),
   (2971, ⟨0, 6, [], [(87683177, 53)]⟩),
   (3931, ⟨0, 3, [], [(617, 24)]⟩),
   (148123, ⟨1, 4, [], [(29, 69)]⟩),
   (412891, ⟨0, 4, [], [(293, 56)]⟩),
   (1204507, ⟨0, 1, [], [(1097, 3)]⟩),
   (5076443, ⟨1, 2, [], [(223, 45)]⟩),
   (480393499, ⟨0, 4, [], [(23, 100)]⟩),
   (26383494491, ⟨0, 3, [], [(28057, 83)]⟩),
   (11016462577051, ⟨0, 4, [], [(149, 132)]⟩),
   (576601210794774030777521445754267, ⟨0, 1, [], [(173, 28)]⟩)]

private def bucket28 : List (ℕ × Row) :=   []

private def bucket29 : List (ℕ × Row) :=   [(29, ⟨748, 34, [(4, ⟨[732541], 1, 0⟩), (10, ⟨[18944890940537], 1, 0⟩), (12, ⟨[148123, 4748492087], 1, 0⟩), (16, ⟨[1977917, 3911], 1, 0⟩), (18, ⟨[], 217973615949642553199244631, 76⟩), (22, ⟨[], 154168597062479134669314941883571, 93⟩), (24, ⟨[732541], 1, 0⟩), (28, ⟨[], 92721436434980069480310399645413293, 101⟩), (30, ⟨[], 77122287671734948720232054592456591513307051, 127⟩)], []⟩),
   (157, ⟨43, 17, [(4, ⟨[1793161], 1, 0⟩), (6, ⟨[1205476469, 12503], 1, 0⟩), (10, ⟨[], 321910472390668481, 50⟩), (16, ⟨[], 137141688616858069571325203831551601, 102⟩)], []⟩),
   (349, ⟨0, 9, [(4, ⟨[510031], 1, 0⟩), (6, ⟨[1812169199976451], 1, 0⟩)], []⟩),
   (541, ⟨0, 6, [], []⟩),
   (733, ⟨0, 4, [], []⟩),
   (797, ⟨1, 4, [(2, ⟨[4051], 1, 0⟩)], []⟩),
   (1117, ⟨0, 3, [], []⟩),
   (1181, ⟨0, 3, [(2, ⟨[1395943], 1, 0⟩)], []⟩),
   (1373, ⟨0, 2, [], []⟩),
   (1693, ⟨0, 4, [], [(1259, 23)]⟩),
   (1949, ⟨0, 2, [], []⟩),
   (2141, ⟨0, 2, [], []⟩),
   (2269, ⟨0, 2, [], []⟩),
   (2333, ⟨1, 4, [], [(1471, 34)]⟩),
   (5981, ⟨1, 2, [], [(227, 21)]⟩),
   (233437, ⟨0, 6, [(4, ⟨[4113721], 1, 0⟩)], [(367, 105)]⟩),
   (993821, ⟨0, 1, [], [(659, 2)]⟩),
   (24903325661, ⟨0, 1, [], [(397, 31)]⟩),
   (96427561501, ⟨0, 1, [], [(557, 10)]⟩),
   (251059142817757, ⟨0, 3, [], [(251, 101)]⟩),
   (29785404613009501, ⟨0, 2, [], [(89, 62)]⟩),
   (109912203092239643840221, ⟨0, 1, [], [(19, 68)]⟩),
   (811141785630879065603160541, ⟨0, 1, [], [(5336717, 37)]⟩)]

private def bucket30 : List (ℕ × Row) :=   []

private def bucket31 : List (ℕ × Row) :=   [(31, ⟨675, 36, [(6, ⟨[917087137], 1, 0⟩), (10, ⟨[150332843], 1, 0⟩), (12, ⟨[7908811, 2426789], 1, 0⟩), (16, ⟨[751670559138758105956097], 1, 0⟩), (18, ⟨[571], 88770666332610762169, 57⟩), (22, ⟨[], 667110388134976008804624141476513, 95⟩), (28, ⟨[], 157239352376340524231485994405813969, 102⟩), (30, ⟨[], 568972471024107865287021434301977158534824481, 130⟩)], []⟩),
   (223, ⟨0, 15, [(4, ⟨[30431], 1, 0⟩), (6, ⟨[5076443, 1709], 1, 0⟩), (10, ⟨[379721, 3499], 1, 0⟩), (12, ⟨[], 192301713437249830660141039, 76⟩)], []⟩),
   (479, ⟨1, 6, [(2, ⟨[5347], 1, 0⟩), (4, ⟨[52753304641], 1, 0⟩)], []⟩),
   (607, ⟨0, 5, [(4, ⟨[2229158741], 1, 0⟩)], []⟩),
   (863, ⟨0, 4, [], []⟩),
   (991, ⟨0, 4, [], [(197, 7)]⟩),
   (1439, ⟨0, 2, [], []⟩),
   (1567, ⟨0, 2, [], []⟩),
   (1759, ⟨0, 2, [], []⟩),
   (1823, ⟨0, 2, [], []⟩),
   (1951, ⟨0, 6, [], [(113, 52)]⟩),
   (2143, ⟨0, 2, [], []⟩),
   (2207, ⟨0, 2, [], []⟩),
   (4831, ⟨0, 6, [], [(37140797, 66)]⟩),
   (5023, ⟨0, 1, [], [(953, 7)]⟩),
   (5279, ⟨1, 4, [(2, ⟨[4177], 1, 0⟩)], [(67, 40)]⟩),
   (30431, ⟨0, 6, [], [(223, 86)]⟩),
   (598303, ⟨0, 1, [], [(773, 14)]⟩),
   (43580447, ⟨0, 2, [], [(83, 46)]⟩),
   (44236319, ⟨0, 1, [], [(347, 24)]⟩),
   (19481464031, ⟨0, 2, [], [(727, 55)]⟩),
   (13625956967612438879, ⟨0, 1, [], [(241, 29)]⟩),
   (434995922491317607327, ⟨0, 1, [], [(465900166691, 14)]⟩)]

private def bucket32 : List (ℕ × Row) :=   []

private def bucket33 : List (ℕ × Row) :=   [(97, ⟨60, 32, [(4, ⟨[262321], 1, 0⟩), (6, ⟨[20241187, 967], 1, 0⟩), (10, ⟨[837197335075000483], 1, 0⟩), (12, ⟨[8224356155341457, 20359], 1, 0⟩), (16, ⟨[62065212901958868055012327674641], 1, 0⟩), (18, ⟨[], 27246376531261652103280501613899, 91⟩), (22, ⟨[], 1099969889942338651814361473424613507172281, 122⟩), (24, ⟨[262321], 1, 0⟩), (28, ⟨[], 43063473855579661053230277441618438645892773629932925021, 161⟩), (30, ⟨[], 405184225507149030849843680448187889219205107084038891522687, 173⟩)], []⟩),
   (353, ⟨0, 9, [(2, ⟨[6577], 1, 0⟩), (4, ⟨[4201], 1, 0⟩), (6, ⟨[1940350890330343], 1, 0⟩), (8, ⟨[6577], 1, 0⟩)], []⟩),
   (673, ⟨1, 11, [(4, ⟨[192811], 1, 0⟩), (10, ⟨[], 41832052827966414311, 57⟩)], [(1601, 63)]⟩),
   (929, ⟨1, 3, [(2, ⟨[5503], 1, 0⟩)], []⟩),
   (1249, ⟨0, 3, [], []⟩),
   (1697, ⟨0, 2, [], []⟩),
   (1889, ⟨0, 2, [], []⟩),
   (2017, ⟨0, 14, [(4, ⟨[617341], 1, 0⟩), (10, ⟨[], 4419297420801248089593523, 71⟩), (12, ⟨[], 34626998914598963804823288893576727791, 109⟩)], [(79, 140)]⟩),
   (2081, ⟨0, 2, [], []⟩),
   (2273, ⟨0, 2, [], []⟩),
   (6689, ⟨0, 2, [], [(83, 12)]⟩),
   (8161, ⟨0, 4, [], [(83, 41)]⟩),
   (30241, ⟨0, 7, [], [(10303, 91)]⟩),
   (384481, ⟨0, 2, [], [(17293, 27)]⟩),
   (1806113, ⟨1, 4, [(2, ⟨[171686630257], 1, 0⟩)], [(11, 64)]⟩),
   (2961121, ⟨0, 3, [], [(317, 49)]⟩),
   (4216801, ⟨0, 1, [], [(643, 3)]⟩),
   (39449441, ⟨1, 7, [(2, ⟨[140521, 6163], 1, 0⟩), (6, ⟨[], 659752293556513666386731532041114454228919, 121⟩)], [(79, 158)]⟩),
   (917087137, ⟨0, 6, [(4, ⟨[], 707363113097541065394066657400343621, 104⟩)], [(31, 149)]⟩),
   (3276517921, ⟨0, 3, [], [(239, 91)]⟩),
   (15991874273, ⟨0, 1, [], [(83, 23)]⟩),
   (23971944503021153, ⟨0, 1, [], [(109, 34)]⟩),
   (50544702849929377, ⟨0, 2, [], [(11, 69)]⟩),
   (703207451121161180833, ⟨0, 2, [], [(331, 86)]⟩),
   (298001434996696772340986314384801, ⟨0, 1, [], [(107, 38)]⟩)]

private def bucket34 : List (ℕ × Row) :=   []

private def bucket35 : List (ℕ × Row) :=   [(163, ⟨1, 22, [(4, ⟨[1601, 1301], 1, 0⟩), (6, ⟨[18871143464293], 1, 0⟩), (10, ⟨[579189657172292026411], 1, 0⟩), (12, ⟨[], 353935270032444417543418921, 77⟩), (16, ⟨[], 1045385229073696091726753742628399, 95⟩), (18, ⟨[], 6638186796150908519200060724906649994573, 115⟩)], []⟩),
   (227, ⟨1, 15, [(2, ⟨[709], 1, 0⟩), (4, ⟨[2666986681], 1, 0⟩), (6, ⟨[4999, 947963087], 1, 0⟩), (8, ⟨[709], 1, 0⟩), (10, ⟨[5897, 517243], 1, 0⟩), (12, ⟨[5981], 1, 0⟩), (14, ⟨[709], 1, 0⟩)], []⟩),
   (419, ⟨1, 8, [(4, ⟨[996625831], 1, 0⟩), (6, ⟨[713406215047], 1, 0⟩)], []⟩),
   (547, ⟨1, 6, [(4, ⟨[208097431], 1, 0⟩)], []⟩),
   (739, ⟨0, 4, [], []⟩),
   (1123, ⟨0, 3, [], []⟩),
   (1187, ⟨0, 3, [], []⟩),
   (1571, ⟨0, 2, [], []⟩),
   (1699, ⟨1, 4, [], [(1301, 28)]⟩),
   (2083, ⟨0, 5, [(4, ⟨[28070044711], 1, 0⟩)], [(449, 40)]⟩),
   (2531, ⟨1, 6, [], [(107, 58)]⟩),
   (5347, ⟨0, 4, [], [(479, 36)]⟩),
   (15971, ⟨0, 6, [], [(443, 71)]⟩),
   (20241187, ⟨1, 7, [(4, ⟨[], 1120844070837654791899961, 69⟩)], [(97, 167)]⟩),
   (52379047267, ⟨0, 3, [], [(61, 98)]⟩),
   (465900166691, ⟨0, 3, [(2, ⟨[434995922491317607327], 1, 0⟩)], [(179, 91)]⟩),
   (555085255645420259, ⟨0, 3, [], [(113, 162)]⟩),
   (837197335075000483, ⟨0, 3, [], [(97, 144)]⟩),
   (3016442826067111579027810742400547, ⟨0, 1, [], [(5113, 8)]⟩)]

private def bucket36 : List (ℕ × Row) :=   []

private def bucket37 : List (ℕ × Row) :=   [(37, ⟨565, 29, [(4, ⟨[4271], 1, 0⟩), (6, ⟨[37140797], 1, 0⟩), (10, ⟨[1855860368209], 1, 0⟩), (12, ⟨[6765811783780036261], 1, 0⟩), (16, ⟨[], 20685514809952653407837, 64⟩), (18, ⟨[], 17359221971967836881896586927, 82⟩), (22, ⟨[], 692212272557557726349195515994581, 95⟩), (24, ⟨[4271], 1, 0⟩), (28, ⟨[], 358254435586854489522308696526647569025677, 120⟩)], []⟩),
   (101, ⟨105, 24, [(2, ⟨[10303], 1, 0⟩), (6, ⟨[15100497917], 1, 0⟩), (8, ⟨[10303], 1, 0⟩), (10, ⟨[1876403, 2585122674619], 1, 0⟩), (12, ⟨[60919, 2891083442729], 1, 0⟩), (16, ⟨[], 495524866683236613273561451103, 86⟩), (18, ⟨[], 170902383709652215219813338051451, 93⟩), (20, ⟨[10303], 1, 0⟩), (22, ⟨[], 2674814932656234398364682705905741356866709, 123⟩)], []⟩),
   (229, ⟨0, 16, [(4, ⟨[251101831], 1, 0⟩), (6, ⟨[215227848907], 1, 0⟩), (10, ⟨[398341412240537151131351], 1, 0⟩), (12, ⟨[], 20889421999306008742479178021, 82⟩)], [(53, 8)]⟩),
   (293, ⟨1, 11, [(2, ⟨[86143], 1, 0⟩), (4, ⟨[412891], 1, 0⟩), (6, ⟨[6718489], 1, 0⟩), (8, ⟨[86143], 1, 0⟩), (10, ⟨[210988204328838971959], 1, 0⟩)], []⟩),
   (421, ⟨0, 13, [(10, ⟨[], 175329003232435390152089111, 76⟩), (12, ⟨[], 99575709554055482701323787, 75⟩)], [(1394714501, 44)]⟩),
   (613, ⟨1, 5, [(4, ⟨[53551], 1, 0⟩)], []⟩),
   (677, ⟨0, 5, [(2, ⟨[459007], 1, 0⟩), (4, ⟨[193811], 1, 0⟩)], []⟩),
   (997, ⟨1, 6, [(4, ⟨[461955121], 1, 0⟩)], [(1301, 34)]⟩),
   (1061, ⟨0, 3, [], []⟩),
   (1381, ⟨0, 2, [], []⟩),
   (1637, ⟨0, 2, [], []⟩),
   (2213, ⟨0, 2, [], []⟩),
   (8933, ⟨0, 2, [], [(137, 23)]⟩),
   (19301, ⟨0, 9, [(6, ⟨[1782803049176515245950183], 1, 0⟩)], [(167, 126)]⟩),
   (88741, ⟨0, 3, [], [(17, 45)]⟩),
   (2426789, ⟨0, 2, [], [(31, 42)]⟩),
   (77053541, ⟨0, 1, [], [(577, 8)]⟩),
   (351837221, ⟨0, 2, [], [(709, 33)]⟩),
   (1445413861, ⟨0, 2, [], [(1723, 51)]⟩),
   (3158528101, ⟨0, 3, [], [(11, 83)]⟩),
   (11488911589, ⟨0, 2, [], [(233, 65)]⟩),
   (12936304421, ⟨0, 2, [], [(337, 48)]⟩),
   (18871143464293, ⟨0, 3, [], [(163, 116)]⟩),
   (6115909044841454629, ⟨0, 1, [], [(11, 62)]⟩),
   (6765811783780036261, ⟨0, 2, [], [(37, 85)]⟩),
   (2664128404134007786366568953129253, ⟨0, 1, [], [(109, 30)]⟩)]

private def bucket38 : List (ℕ × Row) :=   []

private def bucket39 : List (ℕ × Row) :=   [(103, ⟨57, 30, [(4, ⟨[10332211], 1, 0⟩), (6, ⟨[585604027], 1, 0⟩), (10, ⟨[24837228904511], 1, 0⟩), (12, ⟨[313], 4599804903375193615897, 62⟩), (16, ⟨[], 9531993265696373376448650946993, 90⟩), (18, ⟨[], 1719123581448138027562643544243028633, 105⟩), (22, ⟨[], 382096079363662483730835826588152283, 103⟩), (24, ⟨[10332211], 1, 0⟩), (28, ⟨[], 1493658648664006489393998788649990081056477, 122⟩)], []⟩),
   (167, ⟨1, 21, [(2, ⟨[28057], 1, 0⟩), (4, ⟨[19301], 1, 0⟩), (6, ⟨[31130721917], 1, 0⟩), (8, ⟨[28057], 1, 0⟩), (10, ⟨[1940599], 1, 0⟩), (12, ⟨[], 473375783427855652553947921, 77⟩), (14, ⟨[28057], 1, 0⟩), (16, ⟨[], 67575223230561311592283823, 75⟩), (18, ⟨[], 10268449314768133715916636356439123166297, 116⟩), (20, ⟨[28057], 1, 0⟩)], []⟩),
   (359, ⟨1, 9, [(4, ⟨[16656709681], 1, 0⟩), (6, ⟨[1303], 1, 0⟩)], []⟩),
   (487, ⟨0, 6, [(4, ⟨[2573621], 1, 0⟩)], []⟩),
   (743, ⟨0, 4, [(2, ⟨[552793], 1, 0⟩)], []⟩),
   (1063, ⟨1, 5, [(4, ⟨[1291], 1, 0⟩)], [(719, 17)]⟩),
   (1319, ⟨0, 2, [], []⟩),
   (1447, ⟨0, 2, [], []⟩),
   (1511, ⟨0, 2, [], []⟩),
   (1831, ⟨0, 2, [], []⟩),
   (2087, ⟨0, 2, [], []⟩),
   (2791, ⟨0, 3, [], [(5581, 22)]⟩),
   (4967, ⟨0, 4, [], [(307, 39)]⟩),
   (9511, ⟨0, 1, [], [(569, 9)]⟩),
   (126631, ⟨0, 2, [], [(389, 32)]⟩),
   (1395943, ⟨0, 1, [], [(1181, 2)]⟩),
   (996625831, ⟨0, 1, [], [(419, 27)]⟩),
   (28070044711, ⟨0, 1, [], [(2083, 9)]⟩),
   (1750258119644519, ⟨0, 3, [], [(79, 120)]⟩),
   (1940350890330343, ⟨0, 1, [], [(353, 23)]⟩),
   (47834644354838156839, ⟨0, 2, [], [(127, 87)]⟩),
   (1782803049176515245950183, ⟨0, 1, [], [(19301, 42)]⟩),
   (362759437743508955104646759, ⟨0, 1, [], [(61, 39)]⟩)]

private def bucket40 : List (ℕ × Row) :=   []

private def bucket41 : List (ℕ × Row) :=   [(41, ⟨481, 30, [(2, ⟨[1723], 1, 0⟩), (6, ⟨[113229229], 1, 0⟩), (8, ⟨[1723], 1, 0⟩), (10, ⟨[4499415031], 1, 0⟩), (12, ⟨[17615988547, 110969, 11831], 1, 0⟩), (16, ⟨[], 65353006687519380705093457, 75⟩), (18, ⟨[], 8759939737000245511941799, 72⟩), (20, ⟨[1723], 1, 0⟩), (22, ⟨[], 10919610054116823386575609431067, 90⟩), (26, ⟨[1723], 1, 0⟩), (28, ⟨[], 71613420061852753096102806653829320929859, 118⟩)], []⟩),
   (233, ⟨1, 15, [(4, ⟨[95483851], 1, 0⟩), (6, ⟨[11488911589], 1, 0⟩), (10, ⟨[], 20592037022359530080981, 64⟩), (12, ⟨[], 8906195099362022915492443, 72⟩)], []⟩),
   (617, ⟨1, 5, [(2, ⟨[3931], 1, 0⟩), (4, ⟨[145159381141], 1, 0⟩)], []⟩),
   (809, ⟨0, 4, [], []⟩),
   (937, ⟨1, 4, [], [(1259, 12)]⟩),
   (1129, ⟨0, 3, [], []⟩),
   (1193, ⟨1, 3, [(2, ⟨[1424443], 1, 0⟩)], []⟩),
   (1321, ⟨0, 2, [], []⟩),
   (2089, ⟨0, 2, [], []⟩),
   (2153, ⟨0, 2, [], []⟩),
   (2281, ⟨0, 2, [], []⟩),
   (2857, ⟨1, 5, [(4, ⟨[2837431], 1, 0⟩)], [(139, 39)]⟩),
   (4201, ⟨0, 4, [], [(353, 40)]⟩),
   (15401, ⟨0, 6, [], [(131, 76)]⟩),
   (140521, ⟨0, 6, [], [(39449441, 102)]⟩),
   (156841, ⟨0, 6, [], [(11411291417, 99)]⟩),
   (3500201, ⟨0, 9, [(6, ⟨[], 1838899655129319885229541111772954904207, 114⟩)], [(43, 174)]⟩),
   (87683177, ⟨1, 4, [(2, ⟨[2971], 1, 0⟩)], [(139, 106)]⟩),
   (201261481, ⟨0, 4, [], [(691, 88)]⟩),
   (534027881, ⟨0, 1, [], [(653, 2)]⟩),
   (2891083442729, ⟨0, 1, [], [(101, 12)]⟩),
   (73467869634582697, ⟨0, 1, [], [(647, 25)]⟩)]

private def bucket42 : List (ℕ × Row) :=   []

private def bucket43 : List (ℕ × Row) :=   [(43, ⟨417, 36, [(4, ⟨[3500201], 1, 0⟩), (10, ⟨[6038099], 1, 0⟩), (12, ⟨[40911050578149780601], 1, 0⟩), (16, ⟨[647], 216177342546567307679383, 67⟩), (18, ⟨[46399, 2699], 1, 0⟩), (22, ⟨[], 884148445987561332939645066201750893, 104⟩), (24, ⟨[3500201], 1, 0⟩), (28, ⟨[], 1017855896372638698662525606765955653113, 113⟩), (30, ⟨[], 1461890523671284075011765886003354761707899297, 131⟩)], []⟩),
   (107, ⟨99, 22, [(4, ⟨[627091], 1, 0⟩), (6, ⟨[1214826131], 1, 0⟩), (10, ⟨[2531, 715903], 1, 0⟩), (12, ⟨[], 17354493736051281660371, 64⟩), (16, ⟨[298001434996696772340986314384801], 1, 0⟩), (18, ⟨[], 1458367844971174212254357, 70⟩)], []⟩),
   (491, ⟨1, 6, [(2, ⟨[6529], 1, 0⟩)], []⟩),
   (619, ⟨0, 5, [(4, ⟨[212561], 1, 0⟩)], []⟩),
   (683, ⟨1, 4, [], []⟩),
   (811, ⟨0, 4, [], []⟩),
   (1259, ⟨1, 6, [(2, ⟨[1693, 937], 1, 0⟩), (4, ⟨[64012601], 1, 0⟩)], [(113, 35)]⟩),
   (1451, ⟨0, 2, [], []⟩),
   (1579, ⟨0, 2, [], []⟩),
   (2027, ⟨0, 2, [], []⟩),
   (3499, ⟨0, 1, [], [(223, 2)]⟩),
   (4651, ⟨0, 7, [(6, ⟨[], 10124449621171512510157, 63⟩)], [(30103, 73)]⟩),
   (95531, ⟨0, 8, [(6, ⟨[], 1805462172200657056568965897, 79⟩)], [(173, 117)]⟩),
   (192811, ⟨0, 4, [], [(673, 64)]⟩),
   (579883, ⟨0, 1, [], [(761, 15)]⟩),
   (93853931, ⟨1, 4, [(2, ⟨[628561], 1, 0⟩)], [(179, 106)]⟩),
   (150332843, ⟨1, 5, [(2, ⟨[840241], 1, 0⟩), (4, ⟨[], 510758361936547368035080662373801, 95⟩)], [(31, 129)]⟩),
   (188686763, ⟨0, 2, [], [(283, 42)]⟩),
   (13739597803, ⟨0, 1, [], [(317, 32)]⟩),
   (601479790507, ⟨0, 1, [], [(398137391, 12)]⟩),
   (805243954219, ⟨0, 1, [], [(59, 34)]⟩),
   (4242586390571, ⟨0, 2, [], [(61, 74)]⟩),
   (32528030679467, ⟨0, 3, [(2, ⟨[], 1058072779884378909726083557, 78⟩)], [(313, 101)]⟩),
   (61852291453291, ⟨0, 1, [], [(5107, 23)]⟩),
   (579189657172292026411, ⟨0, 2, [], [(163, 86)]⟩),
   (303309617049998388989376043, ⟨0, 1, [], [(11, 28)]⟩),
   (607127818287731321660577427051, ⟨0, 1, [], [(61, 27)]⟩)]

private def bucket44 : List (ℕ × Row) :=   []

private def bucket45 : List (ℕ × Row) :=   [(109, ⟨88, 23, [(4, ⟨[24061], 1, 0⟩), (6, ⟨[53306107], 1, 0⟩), (10, ⟨[9967, 23971944503021153], 1, 0⟩), (12, ⟨[], 2838707974206810175409941, 71⟩), (16, ⟨[400706797255068758036954693985521], 1, 0⟩), (18, ⟨[2664128404134007786366568953129253], 1, 0⟩), (22, ⟨[], 17292468164115937822775139251397028589, 108⟩)], []⟩),
   (173, ⟨5, 20, [(2, ⟨[30103], 1, 0⟩), (4, ⟨[95531], 1, 0⟩), (6, ⟨[3144079, 8576317], 1, 0⟩), (8, ⟨[30103], 1, 0⟩), (10, ⟨[1050148826719336195721], 1, 0⟩), (12, ⟨[], 4604380875173944579871833, 71⟩), (14, ⟨[30103], 1, 0⟩), (16, ⟨[576601210794774030777521445754267], 1, 0⟩), (18, ⟨[], 12135078677104344006949726606153368979, 107⟩)], []⟩),
   (557, ⟨1, 6, [(4, ⟨[96427561501], 1, 0⟩)], []⟩),
   (877, ⟨0, 4, [], []⟩),
   (941, ⟨0, 3, [(2, ⟨[1093], 1, 0⟩)], []⟩),
   (1069, ⟨0, 3, [], []⟩),
   (1453, ⟨0, 4, [], [(131, 24)]⟩),
   (1709, ⟨0, 4, [(2, ⟨[2922391], 1, 0⟩)], [(223, 25)]⟩),
   (1901, ⟨0, 2, [], []⟩),
   (2029, ⟨0, 2, [], []⟩),
   (2221, ⟨0, 2, [], [(599, 6)]⟩),
   (2861, ⟨1, 7, [(2, ⟨[430957], 1, 0⟩), (6, ⟨[548604002128702866067], 1, 0⟩)], [(149, 63)]⟩),
   (4013, ⟨0, 5, [(4, ⟨[23582627392631], 1, 0⟩)], [(53, 53)]⟩),
   (119981, ⟨1, 2, [], [(277, 34)]⟩),
   (430957, ⟨0, 3, [], [(2861, 49)]⟩),
   (3409261, ⟨0, 1, [], [(467, 20)]⟩),
   (56277101, ⟨0, 1, [], [(593, 7)]⟩),
   (113229229, ⟨0, 5, [(4, ⟨[], 14943128090790341631100983283831, 90⟩)], [(41, 129)]⟩),
   (5908670381, ⟨0, 3, [], [(277, 71)]⟩),
   (19408913261, ⟨0, 2, [], [(373, 36)]⟩),
   (126867415853933, ⟨1, 2, [], [(67, 94)]⟩),
   (54865148032607481054509, ⟨0, 1, [], [(257, 21)]⟩),
   (654310030787252914425733357, ⟨0, 1, [], [(277, 6)]⟩),
   (751410597400064602523400427092397, ⟨0, 1, [], [(67, 97)]⟩)]

private def bucket46 : List (ℕ × Row) :=   []

private def bucket47 : List (ℕ × Row) :=   [(47, ⟨548, 2, [], []⟩),
   (239, ⟨0, 16, [(2, ⟨[3019], 1, 0⟩), (4, ⟨[3276517921], 1, 0⟩), (8, ⟨[3019], 1, 0⟩), (10, ⟨[26550464126812634441687], 1, 0⟩), (12, ⟨[], 1505656684590852648797983, 70⟩), (14, ⟨[3019], 1, 0⟩)], [(367, 13)]⟩),
   (367, ⟨1, 31, [(4, ⟨[5885051], 1, 0⟩), (6, ⟨[92882357, 233437], 1, 0⟩), (10, ⟨[1783], 24928392738061853664119, 65⟩), (12, ⟨[112954068984392784784168156157], 1, 0⟩), (16, ⟨[239], 454406051013462760838522105594576896399, 112⟩), (18, ⟨[], 14627635688583596304904549227422284256181294097, 134⟩), (22, ⟨[], 265361792655217113569180781344050306870668083763495831857, 164⟩), (24, ⟨[5885051], 1, 0⟩), (28, ⟨[], 131492134527525779887434804052965417280162531909825653333340702499851, 198⟩), (30, ⟨[], 127863386520469286050296750921165585890430098572539918150756136031275240019, 215⟩)], [(83, 191)]⟩),
   (431, ⟨0, 7, [(6, ⟨[967, 1009], 1, 0⟩)], []⟩),
   (751, ⟨0, 5, [], [(6577, 10)]⟩),
   (1327, ⟨0, 2, [], []⟩),
   (1583, ⟨0, 2, [], []⟩),
   (2287, ⟨0, 2, [], []⟩),
   (3823, ⟨0, 4, [], [(24061, 39)]⟩),
   (4271, ⟨1, 11, [(2, ⟨[331, 277, 199], 1, 0⟩), (8, ⟨[331], 1, 0⟩), (10, ⟨[], 1580041359719490877472554303, 79⟩)], [(37, 127)]⟩),
   (9391, ⟨0, 1, [], [(983, 7)]⟩),
   (9967, ⟨1, 4, [], [(109, 51)]⟩),
   (11503, ⟨0, 3, [], [(467, 38)]⟩),
   (53551, ⟨0, 1, [], [(613, 5)]⟩),
   (398137391, ⟨0, 3, [(2, ⟨[601479790507], 1, 0⟩)], [(257, 69)]⟩),
   (3703062191, ⟨0, 1, [], [(449, 23)]⟩),
   (153436090543, ⟨0, 3, [], [(73, 102)]⟩),
   (3740221981231, ⟨0, 2, [], [(11, 48)]⟩),
   (1890149702927663, ⟨0, 3, [], [(67, 146)]⟩),
   (3693170746409441903, ⟨0, 1, [], [(211, 15)]⟩)]

private def bucket48 : List (ℕ × Row) :=   []

private def bucket49 : List (ℕ × Row) :=   [(113, ⟨2, 34, [(4, ⟨[59581, 251], 1, 0⟩), (10, ⟨[555085255645420259], 1, 0⟩), (12, ⟨[68147, 1951, 802198966531], 1, 0⟩), (16, ⟨[1259], 566356365970842946503877118579, 86⟩), (18, ⟨[], 9104841786285852222140180721263281123, 107⟩), (22, ⟨[], 1484520425576434196455942238665054573307722183, 131⟩), (24, ⟨[59581], 1, 0⟩), (28, ⟨[], 3090699901812715724400209560241181333420642869189106280381, 167⟩), (30, ⟨[], 126897578926837836285743652330288245808515076516642116058473, 171⟩)], []⟩),
   (241, ⟨1, 14, [(6, ⟨[3117376319], 1, 0⟩), (10, ⟨[13625956967612438879], 1, 0⟩), (12, ⟨[], 1698257678577380445298567, 70⟩)], []⟩),
   (433, ⟨1, 7, [(4, ⟨[1768661], 1, 0⟩), (6, ⟨[1706822489], 1, 0⟩)], []⟩),
   (881, ⟨0, 4, [(2, ⟨[40897], 1, 0⟩)], []⟩),
   (1009, ⟨0, 3, [], [(431, 2)]⟩),
   (1201, ⟨0, 3, [], []⟩),
   (1777, ⟨0, 2, [], []⟩),
   (2161, ⟨0, 4, [], [(593, 25)]⟩),
   (6449, ⟨0, 4, [], [(139, 38)]⟩),
   (6577, ⟨1, 5, [(4, ⟨[751], 1, 0⟩)], [(353, 57)]⟩),
   (262321, ⟨2, 11, [(1, ⟨[4231], 1, 0⟩), (6, ⟨[197], 2676575366958813839, 53⟩), (10, ⟨[], 920352797740949236348338921720525914292584563211, 139⟩)], [(97, 184)]⟩),
   (830833, ⟨0, 7, [(4, ⟨[], 1397336797170807890641, 61⟩), (6, ⟨[], 328914448003502041859441764822572343, 103⟩)], [(911, 136)]⟩),
   (840241, ⟨0, 4, [], [(150332843, 74)]⟩),
   (34770289, ⟨0, 3, [], [(443, 53)]⟩),
   (52274161, ⟨0, 1, [], [(463, 21)]⟩),
   (461955121, ⟨0, 1, [], [(997, 20)]⟩),
   (2662289521, ⟨0, 2, [], [(193, 59)]⟩),
   (4802611441, ⟨0, 3, [], [(263, 67)]⟩),
   (16656709681, ⟨0, 2, [], [(359, 38)]⟩),
   (171686630257, ⟨0, 1, [], [(1806113, 22)]⟩),
   (141451988078598368963321713, ⟨0, 2, [], [(151, 130)]⟩),
   (400706797255068758036954693985521, ⟨0, 1, [], [(109, 44)]⟩),
   (59416196556663663338167408436938801, ⟨0, 1, [], [(149, 59)]⟩)]

private def bucket50 : List (ℕ × Row) :=   []

private def bucket51 : List (ℕ × Row) :=   [(179, ⟨10, 19, [(4, ⟨[93853931], 1, 0⟩), (6, ⟨[465900166691], 1, 0⟩), (10, ⟨[], 1476506973452541937787, 61⟩), (12, ⟨[], 13773436437177678648842599, 73⟩), (16, ⟨[], 8614271778343053099690062630693, 89⟩), (18, ⟨[], 35792133474583554973841412894654212574781, 117⟩)], []⟩),
   (307, ⟨1, 17, [(4, ⟨[1051, 1621], 1, 0⟩), (6, ⟨[1274564409623], 1, 0⟩), (10, ⟨[], 12135499643725165489, 55⟩), (12, ⟨[4967], 1, 0⟩), (16, ⟨[], 22053675034602274485575902995876173, 99⟩)], [(17, 53)]⟩),
   (499, ⟨1, 6, [(4, ⟨[55918991], 1, 0⟩)], []⟩),
   (563, ⟨0, 6, [(2, ⟨[10243], 1, 0⟩), (4, ⟨[100648118041], 1, 0⟩)], []⟩),
   (691, ⟨1, 19, [(6, ⟨[201261481, 88523], 1, 0⟩), (10, ⟨[], 24854751785966517721989384461, 82⟩), (12, ⟨[], 11867671737515078848413213281823433, 99⟩), (16, ⟨[], 6107647843075281563923824418421953565086099, 124⟩), (18, ⟨[], 1291914609293426832775792841959712034923417907022909, 148⟩)], [(89, 56), (149, 83)]⟩),
   (883, ⟨1, 4, [], [(199, 10)]⟩),
   (947, ⟨0, 3, [], []⟩),
   (1459, ⟨0, 2, [], []⟩),
   (1523, ⟨0, 2, [], []⟩),
   (1907, ⟨0, 2, [], []⟩),
   (2099, ⟨0, 2, [], []⟩),
   (5107, ⟨0, 6, [(4, ⟨[61852291453291], 1, 0⟩)], [(311, 67)]⟩),
   (68147, ⟨1, 4, [], [(113, 64)]⟩),
   (319411, ⟨0, 8, [], [(137, 131)]⟩),
   (1876403, ⟨0, 4, [], [(101, 83)]⟩),
   (4534771, ⟨0, 1, [], [(2129, 1)]⟩),
   (10332211, ⟨0, 8, [], [(103, 170)]⟩),
   (160174771, ⟨0, 2, [], [(257, 53)]⟩),
   (15954977651, ⟨0, 2, [], [(647, 44)]⟩),
   (9619414659135667, ⟨0, 1, [], [(461, 3)]⟩),
   (30223862073379814571187, ⟨0, 2, [], [(5581, 102)]⟩)]

private def bucket52 : List (ℕ × Row) :=   []

private def bucket53 : List (ℕ × Row) :=   [(53, ⟨302, 34, [(4, ⟨[5581], 1, 0⟩), (6, ⟨[778986167], 1, 0⟩), (10, ⟨[178250690949465223], 1, 0⟩), (16, ⟨[4013], 121936356626073149, 49⟩), (18, ⟨[229], 48462152114082501880441639027, 83⟩), (22, ⟨[], 370555349068349587926562507, 77⟩), (24, ⟨[5581], 1, 0⟩), (28, ⟨[], 557561594627818128454615555736113703293876861, 130⟩), (30, ⟨[], 5451909197716512648567801549394409749475252856973123, 150⟩)], []⟩),
   (181, ⟨1, 23, [(6, ⟨[4338835663], 1, 0⟩), (10, ⟨[52198426022458982993], 1, 0⟩), (12, ⟨[], 1243222805588133145313080453, 78⟩), (16, ⟨[], 1334330052880007782765169510725896497, 105⟩), (18, ⟨[], 43713986862401934971169718340891095138399, 118⟩), (22, ⟨[], 101773284709396412846629241478530447963663365783, 136⟩)], [(59, 25)]⟩),
   (373, ⟨1, 9, [(4, ⟨[19408913261], 1, 0⟩), (6, ⟨[93115265278967], 1, 0⟩)], []⟩),
   (757, ⟨1, 8, [(4, ⟨[62081], 1, 0⟩)], [(59, 35)]⟩),
   (821, ⟨0, 4, [], []⟩),
   (1013, ⟨0, 3, [(2, ⟨[14071], 1, 0⟩)], []⟩),
   (1973, ⟨0, 2, [], []⟩),
   (2293, ⟨0, 2, [], []⟩),
   (10037, ⟨0, 2, [], [(48037081, 11)]⟩),
   (15797, ⟨0, 2, [], [(11, 26)]⟩),
   (2573621, ⟨0, 1, [], [(487, 18)]⟩),
   (62060021, ⟨0, 1, [], [(19, 2)]⟩),
   (92882357, ⟨1, 4, [], [(367, 106)]⟩),
   (133338869, ⟨1, 2, [], [(19, 54)]⟩),
   (192750517, ⟨0, 2, [], [(263, 51)]⟩),
   (1205476469, ⟨0, 2, [], [(157, 55)]⟩),
   (2919196853, ⟨0, 1, [], [(17, 12)]⟩),
   (41284013010997, ⟨0, 2, [], [(571, 60)]⟩)]

private def bucket54 : List (ℕ × Row) :=   []

private def bucket55 : List (ℕ × Row) :=   [(311, ⟨1, 10, [(2, ⟨[5107], 1, 0⟩), (6, ⟨[232096537], 1, 0⟩), (8, ⟨[5107], 1, 0⟩)], []⟩),
   (439, ⟨1, 7, [(4, ⟨[37226181521], 1, 0⟩), (6, ⟨[7883], 1, 0⟩)], []⟩),
   (503, ⟨0, 6, [(4, ⟨[64141071121], 1, 0⟩)], []⟩),
   (631, ⟨0, 8, [], [(587, 26)]⟩),
   (823, ⟨0, 4, [], []⟩),
   (887, ⟨0, 3, [], []⟩),
   (1399, ⟨0, 2, [], []⟩),
   (1783, ⟨1, 12, [(4, ⟨[67271], 1, 0⟩), (6, ⟨[32147832919817717593], 1, 0⟩), (10, ⟨[], 1766453229963965970785097323, 79⟩)], [(367, 112)]⟩),
   (1847, ⟨0, 2, [], []⟩),
   (2039, ⟨0, 2, [], []⟩),
   (2551, ⟨1, 6, [], [(3019, 58)]⟩),
   (3511, ⟨0, 3, [], [(3937230404603, 25)]⟩),
   (11831, ⟨1, 2, [], [(41, 25)]⟩),
   (14071, ⟨0, 1, [], [(1013, 6)]⟩),
   (60919, ⟨0, 4, [], [(101, 63)]⟩),
   (1940599, ⟨0, 4, [], [(167, 82)]⟩),
   (2837431, ⟨0, 1, [], [(2857, 2)]⟩),
   (778986167, ⟨0, 6, [(2, ⟨[606819449156338057], 1, 0⟩), (4, ⟨[], 33475440309245235533746923537320531, 100⟩)], [(53, 160)]⟩),
   (4499415031, ⟨0, 4, [], [(41, 107)]⟩),
   (4748492087, ⟨0, 2, [], [(29, 37)]⟩),
   (23582627392631, ⟨0, 1, [], [(4013, 12)]⟩),
   (93115265278967, ⟨0, 1, [], [(373, 18)]⟩),
   (27935336611728311, ⟨0, 1, [], [(45319, 42)]⟩),
   (210988204328838971959, ⟨0, 1, [], [(293, 7)]⟩),
   (32142180034067960734115528951, ⟨0, 1, [], [(709, 41)]⟩)]

private def bucket56 : List (ℕ × Row) :=   []

private def bucket57 : List (ℕ × Row) :=   [(313, ⟨1, 18, [(4, ⟨[875335231], 1, 0⟩), (6, ⟨[32528030679467], 1, 0⟩), (10, ⟨[199], 45496715226775242238997, 65⟩), (16, ⟨[], 8513323650861412285292940499857514436561, 116⟩)], [(103, 67)]⟩),
   (569, ⟨1, 5, [(4, ⟨[9511], 1, 0⟩)], []⟩),
   (761, ⟨1, 4, [(2, ⟨[579883], 1, 0⟩)], []⟩),
   (953, ⟨1, 3, [(2, ⟨[5023], 1, 0⟩)], []⟩),
   (1657, ⟨0, 2, [], []⟩),
   (1721, ⟨0, 2, [], []⟩),
   (1913, ⟨0, 2, [], []⟩),
   (2297, ⟨0, 2, [], []⟩),
   (5113, ⟨1, 11, [(4, ⟨[13080080081], 1, 0⟩), (6, ⟨[10768274427527], 1, 0⟩), (10, ⟨[3016442826067111579027810742400547], 1, 0⟩)], [(71, 126)]⟩),
   (11257, ⟨0, 4, [], [(3019, 46)]⟩),
   (70841, ⟨1, 8, [(2, ⟨[39103, 128341], 1, 0⟩)], [(19, 119)]⟩),
   (110969, ⟨0, 2, [], [(41, 33)]⟩),
   (222841, ⟨0, 6, [], [(709, 98)]⟩),
   (461561, ⟨0, 5, [], [(73, 77)]⟩),
   (704761, ⟨0, 1, [], [(839, 12)]⟩),
   (2180921, ⟨0, 3, [(2, ⟨[1478526139], 1, 0⟩)], [(331, 61)]⟩),
   (4113721, ⟨0, 2, [], [(233437, 34)]⟩),
   (64012601, ⟨0, 1, [], [(1259, 14)]⟩),
   (2666986681, ⟨0, 3, [], [(227, 83)]⟩),
   (15595887414521, ⟨0, 1, [], [(1987, 31)]⟩),
   (18944890940537, ⟨0, 3, [], [(29, 115)]⟩),
   (40911050578149780601, ⟨0, 2, [], [(43, 130)]⟩)]

private def bucket58 : List (ℕ × Row) :=   []

private def bucket59 : List (ℕ × Row) :=   [(59, ⟨352, 16, [(2, ⟨[3541], 1, 0⟩), (4, ⟨[151, 181], 1, 0⟩), (6, ⟨[757, 4691], 1, 0⟩), (8, ⟨[3541], 1, 0⟩), (10, ⟨[805243954219], 1, 0⟩), (12, ⟨[1809873235795386729241], 1, 0⟩), (14, ⟨[3541], 1, 0⟩)], []⟩),
   (251, ⟨1, 19, [(2, ⟨[1471], 1, 0⟩), (6, ⟨[251059142817757], 1, 0⟩), (8, ⟨[1471], 1, 0⟩), (10, ⟨[], 996485371546731729076261, 69⟩), (12, ⟨[62779574892815645663533519513], 1, 0⟩), (16, ⟨[], 249180043038801367302733789834105034017, 111⟩), (18, ⟨[], 1207214305487490710839975196313994249, 104⟩)], [(113, 45)]⟩),
   (379, ⟨1, 8, [(4, ⟨[45869891], 1, 0⟩)], []⟩),
   (443, ⟨0, 13, [(4, ⟨[15971], 1, 0⟩), (6, ⟨[34770289], 1, 0⟩), (10, ⟨[], 4648227196802681694379, 62⟩)], [(67, 47)]⟩),
   (571, ⟨1, 13, [(6, ⟨[41284013010997], 1, 0⟩), (10, ⟨[], 8808628862455349608700119, 72⟩), (12, ⟨[], 3309226438105732213448334229, 79⟩)], [(31, 31), (461, 39)]⟩),
   (827, ⟨1, 4, [(2, ⟨[684757], 1, 0⟩)], []⟩),
   (1019, ⟨0, 3, [], []⟩),
   (1531, ⟨0, 2, [], []⟩),
   (1723, ⟨1, 16, [(4, ⟨[6101, 1445413861], 1, 0⟩), (10, ⟨[], 1767667399325495343379133, 70⟩), (12, ⟨[], 55226652022619479793648525108175427, 100⟩)], [(41, 150)]⟩),
   (1787, ⟨0, 2, [], []⟩),
   (1979, ⟨0, 2, [], []⟩),
   (4091, ⟨0, 2, [], [(86143, 7)]⟩),
   (301627, ⟨0, 3, [], [(191, 45)]⟩),
   (517243, ⟨0, 1, [], [(227, 16)]⟩),
   (1424443, ⟨0, 1, [], [(1193, 1)]⟩),
   (5885051, ⟨0, 11, [(6, ⟨[], 1703364002236503286219207021380083513, 105⟩), (10, ⟨[], 2166579082116958155313646687912286804292154256965297713469662188707, 192⟩)], [(367, 228)]⟩),
   (53306107, ⟨0, 5, [(4, ⟨[], 8074355653340698936673238920201, 89⟩)], [(109, 112)]⟩),
   (585604027, ⟨0, 6, [(4, ⟨[], 44869290061550428223518235328061, 92⟩)], [(103, 157)]⟩),
   (1478526139, ⟨0, 1, [], [(2180921, 19)]⟩),
   (7960598843, ⟨1, 6, [(2, ⟨[63371133947133537493], 1, 0⟩), (4, ⟨[], 3159638565885970470399839957774658431, 106⟩)], [(151, 170)]⟩),
   (332144352187, ⟨0, 1, [], [(1274564409623, 8)]⟩),
   (2141993519227, ⟨0, 1, [], [(17, 21)]⟩),
   (2585122674619, ⟨0, 1, [], [(101, 5)]⟩),
   (3937230404603, ⟨1, 3, [(2, ⟨[3511], 1, 0⟩)], [(23, 109)]⟩)]

private def bucket60 : List (ℕ × Row) :=   []

private def bucket61 : List (ℕ × Row) :=   [(61, ⟨297, 23, [(6, ⟨[52379047267], 1, 0⟩), (10, ⟨[4242586390571], 1, 0⟩), (12, ⟨[], 2698588123869212594293, 62⟩), (16, ⟨[362759437743508955104646759], 1, 0⟩), (18, ⟨[607127818287731321660577427051], 1, 0⟩), (22, ⟨[], 40957844886377442763169709027626155549, 109⟩)], []⟩),
   (317, ⟨1, 10, [(4, ⟨[2961121], 1, 0⟩), (6, ⟨[13739597803], 1, 0⟩)], []⟩),
   (509, ⟨1, 6, [(2, ⟨[6037], 1, 0⟩), (4, ⟨[6114099671], 1, 0⟩)], []⟩),
   (701, ⟨0, 10, [(2, ⟨[492103], 1, 0⟩), (8, ⟨[492103], 1, 0⟩)], [(89, 57)]⟩),
   (829, ⟨0, 4, [], []⟩),
   (1021, ⟨0, 3, [], []⟩),
   (1213, ⟨0, 3, [], []⟩),
   (1277, ⟨0, 2, [], []⟩),
   (1597, ⟨0, 2, [], []⟩),
   (1789, ⟨0, 2, [], []⟩),
   (2237, ⟨0, 2, [], []⟩),
   (24061, ⟨0, 9, [(6, ⟨[3823], 1, 0⟩)], [(109, 125)]⟩),
   (59581, ⟨0, 10, [(6, ⟨[], 395890950235806084732638099, 77⟩)], [(113, 158)]⟩),
   (617341, ⟨0, 6, [], [(2017, 109)]⟩),
   (732541, ⟨0, 8, [(6, ⟨[], 154522673919080310634923725508989347, 102⟩)], [(29, 145)]⟩),
   (1977917, ⟨0, 4, [], [(29, 69)]⟩),
   (8576317, ⟨0, 1, [], [(173, 16)]⟩),
   (37140797, ⟨0, 5, [(2, ⟨[4831], 1, 0⟩), (4, ⟨[], 1902851459131659791479107331261, 88⟩)], [(37, 116)]⟩),
   (4097920381, ⟨0, 3, [], [(1087, 69)]⟩),
   (15100497917, ⟨1, 4, [(2, ⟨[228025037356421836807], 1, 0⟩)], [(101, 115)]⟩),
   (31130721917, ⟨0, 4, [], [(167, 112)]⟩),
   (232611722621, ⟨1, 2, [], [(17293, 76)]⟩),
   (112954068984392784784168156157, ⟨0, 2, [], [(367, 160)]⟩)]

private def bucket62 : List (ℕ × Row) :=   []

private def bucket63 : List (ℕ × Row) :=   [(127, ⟨49, 23, [(4, ⟨[262209281], 1, 0⟩), (10, ⟨[47834644354838156839], 1, 0⟩), (12, ⟨[], 17745074512381246528093441, 73⟩), (16, ⟨[], 4616286038541669433183364625464321, 97⟩), (18, ⟨[], 74456077515638586287814488044114033537, 110⟩), (22, ⟨[], 19369349555573971915591022666834837417546889857, 134⟩)], []⟩),
   (191, ⟨1, 18, [(6, ⟨[10627, 183569], 1, 0⟩), (10, ⟨[], 64955127378814706256961, 66⟩), (12, ⟨[301627], 1, 0⟩), (16, ⟨[], 3153651086937051299292748168322873857, 106⟩)], []⟩),
   (383, ⟨1, 8, [(2, ⟨[147073], 1, 0⟩), (4, ⟨[257351], 1, 0⟩), (6, ⟨[24918639887359], 1, 0⟩)], []⟩),
   (1087, ⟨1, 11, [(4, ⟨[4097920381], 1, 0⟩), (6, ⟨[1651113709150307137], 1, 0⟩), (10, ⟨[381890583129299203178561], 1, 0⟩)], [(257, 85)]⟩),
   (1151, ⟨1, 3, [(2, ⟨[3673], 1, 0⟩)], []⟩),
   (1279, ⟨0, 2, [], []⟩),
   (1471, ⟨0, 15, [(10, ⟨[2333, 4532707776990342372167053], 1, 0⟩), (12, ⟨[], 102718202448455962998021356542005747073, 110⟩)], [(251, 133)]⟩),
   (1663, ⟨0, 2, [], []⟩),
   (2111, ⟨0, 2, [], []⟩),
   (2239, ⟨0, 2, [], []⟩),
   (5503, ⟨0, 2, [], [(929, 8)]⟩),
   (10303, ⟨1, 11, [(4, ⟨[30241], 1, 0⟩), (6, ⟨[], 9419343444813078071359, 63⟩), (10, ⟨[], 13479666657447977494975605754806702753473, 116⟩)], [(101, 141)]⟩),
   (39103, ⟨0, 4, [], [(70841, 60)]⟩),
   (46399, ⟨0, 4, [], [(43, 61)]⟩),
   (86143, ⟨0, 5, [(4, ⟨[4091], 1, 0⟩)], [(293, 72)]⟩),
   (459007, ⟨0, 2, [], [(677, 20)]⟩),
   (715903, ⟨0, 2, [], [(107, 21)]⟩),
   (5064511, ⟨0, 5, [], [(283, 91)]⟩),
   (46753151, ⟨0, 2, [], [(347, 41)]⟩),
   (875335231, ⟨0, 4, [], [(313, 117)]⟩),
   (3117376319, ⟨0, 2, [], [(241, 60)]⟩),
   (502628805631, ⟨0, 3, [], [(89, 101)]⟩),
   (18145704541823, ⟨0, 4, [(2, ⟨[], 43651941312362985027271, 65⟩)], [(151, 145)]⟩),
   (24837228904511, ⟨0, 3, [], [(103, 130)]⟩),
   (24918639887359, ⟨0, 1, [], [(383, 16)]⟩),
   (369211100186859029135807, ⟨0, 1, [], [(311, 1)]⟩)]

def table : Table := #[bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9, bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19, bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29, bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39, bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49, bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59, bucket60, bucket61, bucket62, bucket63]

def known := lucasRows.map LucasRow.prime

def excluded := Nat.factorialBinarySplitting 32768 * (keys table).prod

lemma small_divides (p : ℕ) (hp : 0 < p) (hle : p ≤ 32768) : p ∣ excluded := by
  unfold excluded
  rw [← Nat.factorial_eq_factorialBinarySplitting]
  exact dvd_mul_of_dvd_left (Nat.dvd_factorial hp hle) _

lemma key_divides (p : ℕ) (hp : p ∈ keys table) : p ∣ excluded :=
  dvd_mul_of_dvd_right (List.dvd_prod hp) _

lemma checked_primes : chainOK [2] lucasRows = true := by decide +kernel

lemma known_prime : ∀ q ∈ known, Nat.Prime q :=
  chain_sound lucasRows [2] (by intro p hp; simpa using (List.mem_singleton.mp hp ▸ Nat.prime_two : p.Prime))
    checked_primes

lemma coverage : (List.range 2333).all (smallOK table 1365) = true := by decide +kernel

lemma checked_rows : (keys table).all (rowOK table known 1365 18000 143 excluded) = true := by decide +kernel

lemma checked_budget : ((keys table).map (weight table)).sum = 12287 := by decide +kernel

lemma final_inequality : (2:ℕ)^(12287+143)*10^1500 < 2^18000 := by
  rw [show 12287+143=12430 by decide, ← binpow 12430 (2:ℕ), ← binpow 1500 (10:ℕ), ← binpow 18000 (2:ℕ)]
  decide

theorem four_prime_divisor {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500) :
    ¬ n.Coprime 1365 := by
  apply cover_bound known_prime (by decide : Nat.Coprime 2 1365) (by decide : 2 ≤ 2333)
    _ coverage checked_rows (by decide : 2 ≤ 32768) _ small_divides key_divides
    checked_budget final_inequality ho hn hs
  · rw [← binpow 18000 (2333:ℕ), ← binpow 18000 (2333-1:ℕ)]
    decide
  · rw [show 8*18000=144000 by decide, ← binpow 144000 (32768:ℕ), ← binpow 144000 (32768-1:ℕ)]
    decide

end OddPerfectWith13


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

theorem forced_prime_powers {n : ℕ} (hn : n.Perfect) (hc : n.Coprime 105)
    (ha : ¬n.Coprime 1155) (hb : ¬n.Coprime 1365) : 11^6 * 13^4 ∣ n := by
  have h11 : 11 ∣ n := forced (F := 105) (by decide) hc ha
  have h13 : 13 ∣ n := forced (F := 105) (by decide) hc hb
  exact (by decide : Nat.Coprime (11^6) (13^4)).mul_dvd_of_dvd_of_dvd
    (valuation_lower hn (by decide) h11 hc (by decide) (by decide))
    (valuation_lower hn (by decide) h13 hc (by decide) (by decide))

end OddPerfectForcedPrimes


theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1.H3 := by
  intro n ho hn hs hc
  exact OddPerfectForcedPrimes.forced_prime_powers hn hc
    (OddPerfectFour.four_prime_divisor ho hn hs) (OddPerfectWith13.four_prime_divisor ho hn hs)
