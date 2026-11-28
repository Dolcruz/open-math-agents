import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! Every odd perfect number at most 10^1500 has a prime divisor at most 11.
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

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1.H3 :=
  fun _ ho hn hs => OddPerfectFour.four_prime_divisor ho hn hs
