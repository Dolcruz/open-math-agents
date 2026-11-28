import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! A hypothetical odd perfect number at most 10^1500 has a prime divisor at most 13.
The local estimates assign integer weights to prime-power components. A prime forced
by several component divisor sums can distribute its contribution among those components.
All primality certificates, divisibilities, inequalities, and sums are checked below. -/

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

namespace OddPerfectTransfers
lemma balanced_component {p e k a b : ℕ} (hp : p.Prime)
    (h : 2^a * p^k ≤ 2^b * p^e * (p-1)^k) :
    2^a * (sigma 1 (p^e))^k ≤ (2^b * p^e) * (p^e)^k := by
  have hs : sigma 1 (p^e) * (p-1) ≤ p^e * p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le, pow_succ]
    omega
  refine Nat.le_of_mul_le_mul_right (c := (p-1)^k) ?_ (pow_pos (by have := hp.two_le; omega) _)
  calc
    _ = 2^a * (sigma 1 (p^e) * (p-1))^k := by rw [mul_pow, mul_assoc]
    _ ≤ 2^a * (p^e * p)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs k)
    _ = (2^a * p^k) * (p^e)^k := by rw [mul_pow]; ring
    _ ≤ (2^b * p^e * (p-1)^k) * (p^e)^k := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

theorem balance {n k : ℕ} (hn : n ≠ 0) (w charge refund : ℕ → ℕ)
    (hbal : ∑ p ∈ n.primeFactors, charge p ≤ ∑ p ∈ n.primeFactors, refund p)
    (h : ∀ p ∈ n.primeFactors, 2^(refund p) * p^k ≤
      2^(w p + charge p) * p^n.factorization p * (p-1)^k) :
    (sigma 1 n)^k ≤ 2^(∑ p ∈ n.primeFactors, w p) * n * n^k := by
  have hsize : (∏ p ∈ n.primeFactors, p^n.factorization p) = n :=
    prod_factorization_pow_eq_self hn
  have hsig : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p) :=
    isMultiplicative_sigma.multiplicative_factorization _ hn
  have hprod := Finset.prod_le_prod' (s := n.primeFactors)
    (fun p hp => balanced_component (Nat.prime_of_mem_primeFactors hp) (h p hp))
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow,
    ← hsig, hsize, pow_add] at hprod
  apply Nat.le_of_mul_le_mul_left (c := 2^(∑ p ∈ n.primeFactors, charge p)) _ (by positivity)
  calc
    _ ≤ 2^(∑ p ∈ n.primeFactors, refund p) * (sigma 1 n)^k :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hbal)
    _ ≤ _ := hprod.trans_eq (by ac_rfl)

end OddPerfectTransfers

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

namespace FlowBound

open Nat ArithmeticFunction Finset SmallPrimeLedger OddPerfectTransfers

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



structure Row where
  weight : ℕ
  threshold : ℕ
  cases : List (ℕ × List ℕ)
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

def witnesses (r : Row) (e : ℕ) := ((r.cases.find? (fun a => a.1 == e)).map Prod.snd).getD []

def caseOK (t : Table) (known : List ℕ) (F k A p e : ℕ) : Bool :=
  let s := geometric p e
  if e = 0 ∨ ¬ s.Coprime F ∨ 4 ∣ s then true else
    let qs := witnesses (row t p) e
    qs.all (fun q => decide (q ∈ known ∧ 2 < q ∧ q ∣ s)) &&
      decide (npowBinRec (refund t p) 2 * npowBinRec k p ≤
        rhs k p ((weight t p + (if 2 ∣ s then A else 0)) +
          ∑ q ∈ qs.toFinset, PrimeFlow.share p (incoming t q)) e)

def rowOK (t : Table) (known : List ℕ) (F k A p : ℕ) : Bool :=
  decide (npowBinRec (refund t p) 2 * npowBinRec k p ≤ rhs k p (weight t p) (row t p).threshold) &&
    (List.range (row t p).threshold).all (caseOK t known F k A p)

lemma upgrade {p e a k w v h : ℕ} (hp : p.Prime) (bound : h ≤ 2^w * p^a * (p-1)^k)
    (hw : w ≤ v) (he : a ≤ e) : h ≤ 2^v * p^e * (p-1)^k :=
  bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hw)
      (Nat.pow_le_pow_right hp.pos he)))

theorem local_bound {t : Table} {known : List ℕ} {F k A T n p : ℕ}
    (primes : ∀ q ∈ known, Nat.Prime q) (hT : 2 ≤ T) (htail : T^k ≤ T*(T-1)^k)
    (cover : (List.range T).all (smallOK t F) = true)
    (rows : (keys t).all (rowOK t known F k A) = true)
    (hn : n.Perfect) (hp : p.Prime) (h2 : p ≠ 2) (hc : p.Coprime F) (he : 0 < n.factorization p)
    (hs : sigma 1 n = 2*n) (hcσ : (sigma 1 n).Coprime F) (h4 : ¬ 4 ∣ sigma 1 n) :
    2^(refund t p)*p^k ≤
      2^((weight t p + (if 2 ∣ sigma 1 (p^n.factorization p) then A else 0)) +
           PrimeFlow.charge n.primeFactors (incoming t) p) *
        p^n.factorization p * (p-1)^k := by
  by_cases hkey : p ∈ keys t
  · have hr := List.all_eq_true.mp rows p hkey
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, rhs, binpow] at hr
    by_cases hth : (row t p).threshold ≤ n.factorization p
    · exact upgrade hp hr.1 (by omega) hth
    have hh := List.all_eq_true.mp hr.2 _ (List.mem_range.mpr (not_le.mp hth))
    have hgeom : geometric p (n.factorization p) = sigma 1 (p^n.factorization p) :=
      (sigma_one_apply_prime_pow hp).symm
    have hdiv := factor_divisor_sum hn.2.ne' hp
    have good : ¬ (n.factorization p = 0 ∨ ¬ (sigma 1 (p^n.factorization p)).Coprime F ∨
        4 ∣ sigma 1 (p^n.factorization p)) :=
      not_or.mpr ⟨he.ne', not_or.mpr ⟨not_not_intro (hcσ.coprime_dvd_left hdiv),
        fun hd => h4 (hd.trans hdiv)⟩⟩
    simp only [caseOK, hgeom, if_neg good, Bool.and_eq_true, decide_eq_true_eq, rhs, binpow] at hh
    have hsub : (witnesses (row t p) (n.factorization p)).toFinset ⊆ n.primeFactors := by
      intro q hq
      obtain ⟨hknown, hbig, hf⟩ := of_decide_eq_true (List.all_eq_true.mp hh.1 q (List.mem_toFinset.mp hq))
      have hqp := primes q hknown
      have hq2 : q ∣ 2*n := hs ▸ (hf.trans hdiv)
      have hqn := (hqp.dvd_mul.mp hq2).resolve_left
        (fun h => not_le_of_gt hbig (Nat.le_of_dvd (by decide : 0 < 2) h))
      exact (Nat.mem_primeFactors_of_ne_zero hn.2.ne').mpr ⟨hqp,hqn⟩
    exact upgrade hp hh.2 (Nat.add_le_add_left (Finset.sum_le_sum_of_subset hsub) _) le_rfl
  · have ht : T ≤ p := by
      by_contra! hsmall
      have hv := List.all_eq_true.mp cover p (List.mem_range.mpr hsmall)
      have h3 : 2 < p := by have := hp.two_le; omega
      rw [smallOK, if_pos ⟨h3,sieve_prime hp,hc⟩] at hv
      cases hopt : found t p with
      | none => simp [hopt] at hv
      | some x => exact hkey (key_of_found hopt)
    have hz : refund t p = 0 := by simp [refund, incoming, missing hkey, emptyRow]
    rw [hz, pow_zero, one_mul]
    have hlow : p^k ≤ 2^0*p^1*(p-1)^k := by simpa using tail_bound hT ht htail
    exact upgrade hp hlow (by omega) he

theorem cover_bound {t : Table} {known : List ℕ} {F k A T W n : ℕ}
    (primes : ∀ q ∈ known, Nat.Prime q) (hodd : Nat.Coprime 2 F)
    (hT : 2 ≤ T) (htail : T^k ≤ T*(T-1)^k)
    (cover : (List.range T).all (smallOK t F) = true)
    (rows : (keys t).all (rowOK t known F k A) = true)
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
  have hall := balance hn0 (fun p => weight t p + bonus p) (PrimeFlow.charge n.primeFactors (incoming t))
    (refund t) (PrimeFlow.balanced _ _) hcomp
  rw [hs, mul_pow] at hall
  have hle := Nat.le_of_mul_le_mul_right hall (pow_pos hn.2 _)
  exact (not_le_of_gt limit) (hle.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hweights) hsize))

end FlowBound

namespace OddPerfectFive

open SmallPrimeLedger FlowBound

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
  ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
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
  ⟨631, 3, [2, 3, 3, 5, 7]⟩,
  ⟨641, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩,
  ⟨647, 5, [2, 17, 19]⟩,
  ⟨661, 2, [2, 2, 3, 5, 11]⟩,
  ⟨673, 5, [2, 2, 2, 2, 2, 3, 7]⟩,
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
  ⟨821, 2, [2, 2, 5, 41]⟩,
  ⟨823, 3, [2, 3, 137]⟩,
  ⟨827, 2, [2, 7, 59]⟩,
  ⟨829, 2, [2, 2, 3, 3, 23]⟩,
  ⟨839, 11, [2, 419]⟩,
  ⟨853, 2, [2, 2, 3, 71]⟩,
  ⟨857, 3, [2, 2, 2, 107]⟩,
  ⟨859, 2, [2, 3, 11, 13]⟩,
  ⟨863, 5, [2, 431]⟩,
  ⟨881, 3, [2, 2, 2, 2, 5, 11]⟩,
  ⟨887, 5, [2, 443]⟩,
  ⟨907, 2, [2, 3, 151]⟩,
  ⟨911, 17, [2, 5, 7, 13]⟩,
  ⟨937, 5, [2, 2, 2, 3, 3, 13]⟩,
  ⟨967, 5, [2, 3, 7, 23]⟩,
  ⟨983, 5, [2, 491]⟩,
  ⟨991, 6, [2, 3, 3, 5, 11]⟩,
  ⟨1009, 11, [2, 2, 2, 2, 3, 3, 7]⟩,
  ⟨1013, 3, [2, 2, 11, 23]⟩,
  ⟨1049, 3, [2, 2, 2, 131]⟩,
  ⟨1051, 7, [2, 3, 5, 5, 7]⟩,
  ⟨1063, 3, [2, 3, 3, 59]⟩,
  ⟨1087, 3, [2, 3, 181]⟩,
  ⟨1091, 2, [2, 5, 109]⟩,
  ⟨1093, 5, [2, 2, 3, 7, 13]⟩,
  ⟨1097, 3, [2, 2, 2, 137]⟩,
  ⟨1109, 2, [2, 2, 277]⟩,
  ⟨1117, 2, [2, 2, 3, 3, 31]⟩,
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
  ⟨1259, 2, [2, 17, 37]⟩,
  ⟨1277, 2, [2, 2, 11, 29]⟩,
  ⟨1279, 3, [2, 3, 3, 71]⟩,
  ⟨1289, 6, [2, 2, 2, 7, 23]⟩,
  ⟨1303, 6, [2, 3, 7, 31]⟩,
  ⟨1327, 3, [2, 3, 13, 17]⟩,
  ⟨1373, 2, [2, 2, 7, 7, 7]⟩,
  ⟨1423, 3, [2, 3, 3, 79]⟩,
  ⟨1427, 2, [2, 23, 31]⟩,
  ⟨1453, 2, [2, 2, 3, 11, 11]⟩,
  ⟨1459, 3, [2, 3, 3, 3, 3, 3, 3]⟩,
  ⟨1471, 6, [2, 3, 5, 7, 7]⟩,
  ⟨1493, 2, [2, 2, 373]⟩,
  ⟨1531, 2, [2, 3, 3, 5, 17]⟩,
  ⟨1553, 3, [2, 2, 2, 2, 97]⟩,
  ⟨1567, 3, [2, 3, 3, 3, 29]⟩,
  ⟨1583, 5, [2, 7, 113]⟩,
  ⟨1609, 7, [2, 2, 2, 3, 67]⟩,
  ⟨1613, 3, [2, 2, 13, 31]⟩,
  ⟨1693, 2, [2, 2, 3, 3, 47]⟩,
  ⟨1699, 3, [2, 3, 283]⟩,
  ⟨1709, 3, [2, 2, 7, 61]⟩,
  ⟨1723, 3, [2, 3, 7, 41]⟩,
  ⟨1733, 2, [2, 2, 433]⟩,
  ⟨1741, 2, [2, 2, 3, 5, 29]⟩,
  ⟨1759, 6, [2, 3, 293]⟩,
  ⟨1783, 10, [2, 3, 3, 3, 3, 11]⟩,
  ⟨1801, 11, [2, 2, 2, 3, 3, 5, 5]⟩,
  ⟨1879, 6, [2, 3, 313]⟩,
  ⟨1889, 3, [2, 2, 2, 2, 2, 59]⟩,
  ⟨1901, 2, [2, 2, 5, 5, 19]⟩,
  ⟨1913, 3, [2, 2, 2, 239]⟩,
  ⟨1987, 2, [2, 3, 331]⟩,
  ⟨2003, 5, [2, 7, 11, 13]⟩,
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
  ⟨2221, 2, [2, 2, 3, 5, 37]⟩,
  ⟨2243, 2, [2, 19, 59]⟩,
  ⟨2311, 3, [2, 3, 5, 7, 11]⟩,
  ⟨2341, 7, [2, 2, 3, 3, 5, 13]⟩,
  ⟨2531, 2, [2, 5, 11, 23]⟩,
  ⟨2557, 2, [2, 2, 3, 3, 71]⟩,
  ⟨2633, 3, [2, 2, 2, 7, 47]⟩,
  ⟨2689, 19, [2, 2, 2, 2, 2, 2, 2, 3, 7]⟩,
  ⟨2741, 2, [2, 2, 5, 137]⟩,
  ⟨2801, 3, [2, 2, 2, 2, 5, 5, 7]⟩,
  ⟨2837, 2, [2, 2, 709]⟩,
  ⟨2857, 11, [2, 2, 2, 3, 7, 17]⟩,
  ⟨2861, 2, [2, 2, 5, 11, 13]⟩,
  ⟨2897, 3, [2, 2, 2, 2, 181]⟩,
  ⟨2957, 2, [2, 2, 739]⟩,
  ⟨3019, 2, [2, 3, 503]⟩,
  ⟨3037, 2, [2, 2, 3, 11, 23]⟩,
  ⟨3049, 11, [2, 2, 2, 3, 127]⟩,
  ⟨3121, 7, [2, 2, 2, 2, 3, 5, 13]⟩,
  ⟨3167, 5, [2, 1583]⟩,
  ⟨3347, 2, [2, 7, 239]⟩,
  ⟨3461, 2, [2, 2, 5, 173]⟩,
  ⟨3467, 2, [2, 1733]⟩,
  ⟨3541, 7, [2, 2, 3, 5, 59]⟩,
  ⟨3583, 3, [2, 3, 3, 199]⟩,
  ⟨3637, 2, [2, 2, 3, 3, 101]⟩,
  ⟨3671, 13, [2, 5, 367]⟩,
  ⟨3673, 5, [2, 2, 2, 3, 3, 3, 17]⟩,
  ⟨3851, 2, [2, 5, 5, 7, 11]⟩,
  ⟨3911, 13, [2, 5, 17, 23]⟩,
  ⟨3931, 2, [2, 3, 5, 131]⟩,
  ⟨3967, 6, [2, 3, 661]⟩,
  ⟨4013, 2, [2, 2, 17, 59]⟩,
  ⟨4019, 2, [2, 7, 7, 41]⟩,
  ⟨4051, 10, [2, 3, 3, 3, 3, 5, 5]⟩,
  ⟨4091, 2, [2, 5, 409]⟩,
  ⟨4177, 5, [2, 2, 2, 2, 3, 3, 29]⟩,
  ⟨4219, 2, [2, 3, 19, 37]⟩,
  ⟨4231, 3, [2, 3, 3, 5, 47]⟩,
  ⟨4463, 5, [2, 23, 97]⟩,
  ⟨4549, 6, [2, 2, 3, 379]⟩,
  ⟨4567, 3, [2, 3, 761]⟩,
  ⟨4603, 2, [2, 3, 13, 59]⟩,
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
  ⟨5323, 5, [2, 3, 887]⟩,
  ⟨5347, 3, [2, 3, 3, 3, 3, 3, 11]⟩,
  ⟨5479, 3, [2, 3, 11, 83]⟩,
  ⟨5503, 3, [2, 3, 7, 131]⟩,
  ⟨5519, 13, [2, 31, 89]⟩,
  ⟨5581, 6, [2, 2, 3, 3, 5, 31]⟩,
  ⟨5591, 11, [2, 5, 13, 43]⟩,
  ⟨5659, 2, [2, 3, 23, 41]⟩,
  ⟨5741, 2, [2, 2, 5, 7, 41]⟩,
  ⟨6037, 5, [2, 2, 3, 503]⟩,
  ⟨6043, 5, [2, 3, 19, 53]⟩,
  ⟨6101, 2, [2, 2, 5, 5, 61]⟩,
  ⟨6211, 2, [2, 3, 3, 3, 5, 23]⟩,
  ⟨6263, 5, [2, 31, 101]⟩,
  ⟨6287, 7, [2, 7, 449]⟩,
  ⟨6379, 2, [2, 3, 1063]⟩,
  ⟨6449, 3, [2, 2, 2, 2, 13, 31]⟩,
  ⟨6529, 7, [2, 2, 2, 2, 2, 2, 2, 3, 17]⟩,
  ⟨6577, 5, [2, 2, 2, 2, 3, 137]⟩,
  ⟨6679, 7, [2, 3, 3, 7, 53]⟩,
  ⟨6823, 3, [2, 3, 3, 379]⟩,
  ⟨6917, 2, [2, 2, 7, 13, 19]⟩,
  ⟨7027, 2, [2, 3, 1171]⟩,
  ⟨7103, 5, [2, 53, 67]⟩,
  ⟨7193, 3, [2, 2, 2, 29, 31]⟩,
  ⟨7211, 2, [2, 5, 7, 103]⟩,
  ⟨7229, 2, [2, 2, 13, 139]⟩,
  ⟨7351, 6, [2, 3, 5, 5, 7, 7]⟩,
  ⟨7603, 2, [2, 3, 7, 181]⟩,
  ⟨7673, 3, [2, 2, 2, 7, 137]⟩,
  ⟨7741, 7, [2, 2, 3, 3, 5, 43]⟩,
  ⟨7867, 3, [2, 3, 3, 19, 23]⟩,
  ⟨8011, 14, [2, 3, 3, 5, 89]⟩,
  ⟨8527, 5, [2, 3, 7, 7, 29]⟩,
  ⟨8537, 3, [2, 2, 2, 11, 97]⟩,
  ⟨8539, 2, [2, 3, 1423]⟩,
  ⟨8663, 5, [2, 61, 71]⟩,
  ⟨8933, 2, [2, 2, 7, 11, 29]⟩,
  ⟨8971, 2, [2, 3, 5, 13, 23]⟩,
  ⟨9109, 10, [2, 2, 3, 3, 11, 23]⟩,
  ⟨9203, 2, [2, 43, 107]⟩,
  ⟨9209, 3, [2, 2, 2, 1151]⟩,
  ⟨9391, 3, [2, 3, 5, 313]⟩,
  ⟨9403, 3, [2, 3, 1567]⟩,
  ⟨9431, 7, [2, 5, 23, 41]⟩,
  ⟨9511, 3, [2, 3, 5, 317]⟩,
  ⟨9769, 13, [2, 2, 2, 3, 11, 37]⟩,
  ⟨9923, 2, [2, 11, 11, 41]⟩,
  ⟨9967, 3, [2, 3, 11, 151]⟩,
  ⟨10243, 7, [2, 3, 3, 569]⟩,
  ⟨10303, 3, [2, 3, 17, 101]⟩,
  ⟨10627, 5, [2, 3, 7, 11, 23]⟩,
  ⟨11243, 5, [2, 7, 11, 73]⟩,
  ⟨11399, 11, [2, 41, 139]⟩,
  ⟨11503, 3, [2, 3, 3, 3, 3, 71]⟩,
  ⟨11933, 2, [2, 2, 19, 157]⟩,
  ⟨11971, 10, [2, 3, 3, 5, 7, 19]⟩,
  ⟨11987, 2, [2, 13, 461]⟩,
  ⟨12073, 7, [2, 2, 2, 3, 503]⟩,
  ⟨12421, 7, [2, 2, 3, 3, 3, 5, 23]⟩,
  ⟨12503, 5, [2, 7, 19, 47]⟩,
  ⟨12791, 7, [2, 5, 1279]⟩,
  ⟨12959, 7, [2, 11, 19, 31]⟩,
  ⟨13093, 6, [2, 2, 3, 1091]⟩,
  ⟨13217, 3, [2, 2, 2, 2, 2, 7, 59]⟩,
  ⟨13309, 6, [2, 2, 3, 1109]⟩,
  ⟨13367, 5, [2, 41, 163]⟩,
  ⟨13567, 3, [2, 3, 7, 17, 19]⟩,
  ⟨13873, 5, [2, 2, 2, 2, 3, 17, 17]⟩,
  ⟨13913, 3, [2, 2, 2, 37, 47]⟩,
  ⟨14071, 7, [2, 3, 5, 7, 67]⟩,
  ⟨14281, 19, [2, 2, 2, 3, 5, 7, 17]⟩,
  ⟨14593, 5, [2, 2, 2, 2, 2, 2, 2, 2, 3, 19]⟩,
  ⟨14869, 2, [2, 2, 3, 3, 7, 59]⟩,
  ⟨15073, 5, [2, 2, 2, 2, 2, 3, 157]⟩,
  ⟨15401, 6, [2, 2, 2, 5, 5, 7, 11]⟩,
  ⟨15541, 6, [2, 2, 3, 5, 7, 37]⟩,
  ⟨15601, 23, [2, 2, 2, 2, 3, 5, 5, 13]⟩,
  ⟨15607, 3, [2, 3, 3, 3, 17, 17]⟩,
  ⟨15761, 3, [2, 2, 2, 2, 5, 197]⟩,
  ⟨17293, 7, [2, 2, 3, 11, 131]⟩,
  ⟨17327, 5, [2, 8663]⟩,
  ⟨17393, 3, [2, 2, 2, 2, 1087]⟩,
  ⟨17911, 3, [2, 3, 3, 5, 199]⟩,
  ⟨19301, 2, [2, 2, 5, 5, 193]⟩,
  ⟨19381, 7, [2, 2, 3, 5, 17, 19]⟩,
  ⟨19433, 3, [2, 2, 2, 7, 347]⟩,
  ⟨19853, 2, [2, 2, 7, 709]⟩,
  ⟨20129, 3, [2, 2, 2, 2, 2, 17, 37]⟩,
  ⟨20161, 13, [2, 2, 2, 2, 2, 2, 3, 3, 5, 7]⟩,
  ⟨20233, 5, [2, 2, 2, 3, 3, 281]⟩,
  ⟨20359, 11, [2, 3, 3, 3, 13, 29]⟩,
  ⟨20399, 7, [2, 7, 31, 47]⟩,
  ⟨20639, 11, [2, 17, 607]⟩,
  ⟨20903, 5, [2, 7, 1493]⟩,
  ⟨21617, 3, [2, 2, 2, 2, 7, 193]⟩,
  ⟨21929, 3, [2, 2, 2, 2741]⟩,
  ⟨22039, 6, [2, 3, 3673]⟩,
  ⟨22133, 2, [2, 2, 11, 503]⟩,
  ⟨23549, 2, [2, 2, 7, 29, 29]⟩,
  ⟨23869, 2, [2, 2, 3, 3, 3, 13, 17]⟩,
  ⟨24061, 10, [2, 2, 3, 5, 401]⟩,
  ⟨24967, 3, [2, 3, 3, 19, 73]⟩,
  ⟨25229, 2, [2, 2, 7, 17, 53]⟩,
  ⟨25301, 3, [2, 2, 5, 5, 11, 23]⟩,
  ⟨26029, 6, [2, 2, 3, 3, 3, 241]⟩,
  ⟨26371, 3, [2, 3, 3, 5, 293]⟩,
  ⟨26407, 5, [2, 3, 3, 3, 3, 163]⟩,
  ⟨26497, 5, [2, 2, 2, 2, 2, 2, 2, 3, 3, 23]⟩,
  ⟨26881, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7]⟩,
  ⟨26987, 2, [2, 103, 131]⟩,
  ⟨27259, 2, [2, 3, 7, 11, 59]⟩,
  ⟨27457, 7, [2, 2, 2, 2, 2, 2, 3, 11, 13]⟩,
  ⟨28057, 5, [2, 2, 2, 3, 7, 167]⟩,
  ⟨28349, 2, [2, 2, 19, 373]⟩,
  ⟨29453, 2, [2, 2, 37, 199]⟩,
  ⟨29851, 2, [2, 3, 5, 5, 199]⟩,
  ⟨29989, 2, [2, 2, 3, 3, 7, 7, 17]⟩,
  ⟨30103, 3, [2, 3, 29, 173]⟩,
  ⟨30223, 3, [2, 3, 3, 23, 73]⟩,
  ⟨30241, 11, [2, 2, 2, 2, 2, 3, 3, 3, 5, 7]⟩,
  ⟨31891, 2, [2, 3, 5, 1063]⟩,
  ⟨32099, 2, [2, 11, 1459]⟩,
  ⟨32429, 3, [2, 2, 11, 11, 67]⟩,
  ⟨34033, 7, [2, 2, 2, 2, 3, 709]⟩,
  ⟨36097, 5, [2, 2, 2, 2, 2, 2, 2, 2, 3, 47]⟩,
  ⟨37339, 3, [2, 3, 7, 7, 127]⟩,
  ⟨38069, 2, [2, 2, 31, 307]⟩,
  ⟨38867, 2, [2, 19433]⟩,
  ⟨38971, 2, [2, 3, 3, 5, 433]⟩,
  ⟨40897, 5, [2, 2, 2, 2, 2, 2, 3, 3, 71]⟩,
  ⟨40993, 5, [2, 2, 2, 2, 2, 3, 7, 61]⟩,
  ⟨41051, 2, [2, 5, 5, 821]⟩,
  ⟨43933, 2, [2, 2, 3, 7, 523]⟩,
  ⟨44267, 2, [2, 22133]⟩,
  ⟨47111, 7, [2, 5, 7, 673]⟩,
  ⟨47527, 3, [2, 3, 89, 89]⟩,
  ⟨52883, 2, [2, 137, 193]⟩,
  ⟨52951, 3, [2, 3, 5, 5, 353]⟩,
  ⟨53231, 23, [2, 5, 5323]⟩,
  ⟨55147, 5, [2, 3, 7, 13, 101]⟩,
  ⟨55219, 2, [2, 3, 9203]⟩,
  ⟨58193, 3, [2, 2, 2, 2, 3637]⟩,
  ⟨58907, 2, [2, 29453]⟩,
  ⟨60293, 2, [2, 2, 15073]⟩,
  ⟨60919, 3, [2, 3, 11, 13, 71]⟩,
  ⟨63113, 3, [2, 2, 2, 7, 7, 7, 23]⟩,
  ⟨63473, 3, [2, 2, 2, 2, 3967]⟩,
  ⟨65609, 3, [2, 2, 2, 59, 139]⟩,
  ⟨66571, 7, [2, 3, 5, 7, 317]⟩,
  ⟨66947, 2, [2, 11, 17, 179]⟩,
  ⟨67021, 7, [2, 2, 3, 5, 1117]⟩,
  ⟨67271, 14, [2, 5, 7, 31, 31]⟩,
  ⟨70687, 5, [2, 3, 3, 3, 7, 11, 17]⟩,
  ⟨70841, 3, [2, 2, 2, 5, 7, 11, 23]⟩,
  ⟨74887, 3, [2, 3, 7, 1783]⟩,
  ⟨76493, 2, [2, 2, 13, 1471]⟩,
  ⟨78787, 2, [2, 3, 3, 3, 1459]⟩,
  ⟨86143, 3, [2, 3, 7, 7, 293]⟩,
  ⟨91193, 3, [2, 2, 2, 11399]⟩,
  ⟨92569, 31, [2, 2, 2, 3, 7, 19, 29]⟩,
  ⟨93083, 2, [2, 11, 4231]⟩,
  ⟨93607, 3, [2, 3, 15601]⟩,
  ⟨94951, 6, [2, 3, 3, 5, 5, 211]⟩,
  ⟨98269, 2, [2, 2, 3, 19, 431]⟩,
  ⟨98519, 7, [2, 7, 31, 227]⟩,
  ⟨100411, 2, [2, 3, 5, 3347]⟩,
  ⟨102451, 3, [2, 3, 5, 5, 683]⟩,
  ⟨106681, 23, [2, 2, 2, 3, 5, 7, 127]⟩,
  ⟨109169, 3, [2, 2, 2, 2, 6823]⟩,
  ⟨110969, 6, [2, 2, 2, 11, 13, 97]⟩,
  ⟨117973, 5, [2, 2, 3, 3, 29, 113]⟩,
  ⟨120587, 2, [2, 60293]⟩,
  ⟨121453, 6, [2, 2, 3, 29, 349]⟩,
  ⟨127037, 2, [2, 2, 7, 13, 349]⟩,
  ⟨132947, 2, [2, 11, 6043]⟩,
  ⟨135743, 5, [2, 67, 1013]⟩,
  ⟨140521, 7, [2, 2, 2, 3, 5, 1171]⟩,
  ⟨141941, 2, [2, 2, 5, 47, 151]⟩,
  ⟨144061, 2, [2, 2, 3, 5, 7, 7, 7, 7]⟩,
  ⟨145931, 2, [2, 5, 14593]⟩,
  ⟨147073, 5, [2, 2, 2, 2, 2, 2, 2, 3, 383]⟩,
  ⟨148933, 6, [2, 2, 3, 3, 3, 7, 197]⟩,
  ⟨150721, 31, [2, 2, 2, 2, 2, 2, 3, 5, 157]⟩,
  ⟨156941, 2, [2, 2, 5, 7, 19, 59]⟩,
  ⟨161033, 3, [2, 2, 2, 20129]⟩,
  ⟨162457, 10, [2, 2, 2, 3, 7, 967]⟩,
  ⟨162821, 11, [2, 2, 5, 7, 1163]⟩,
  ⟨171043, 2, [2, 3, 29, 983]⟩,
  ⟨173707, 2, [2, 3, 13, 17, 131]⟩,
  ⟨193811, 2, [2, 5, 19381]⟩,
  ⟨206603, 2, [2, 11, 9391]⟩,
  ⟨211093, 14, [2, 2, 3, 7, 7, 359]⟩,
  ⟨214237, 2, [2, 2, 3, 3, 11, 541]⟩,
  ⟨223037, 2, [2, 2, 11, 37, 137]⟩,
  ⟨232189, 2, [2, 2, 3, 11, 1759]⟩,
  ⟨233437, 5, [2, 2, 3, 7, 7, 397]⟩,
  ⟨235789, 2, [2, 2, 3, 7, 7, 401]⟩,
  ⟨236377, 10, [2, 2, 2, 3, 3, 7, 7, 67]⟩,
  ⟨238267, 5, [2, 3, 3, 7, 31, 61]⟩,
  ⟨239597, 3, [2, 2, 7, 43, 199]⟩,
  ⟨246947, 2, [2, 7, 31, 569]⟩,
  ⟨248657, 3, [2, 2, 2, 2, 15541]⟩,
  ⟨263047, 3, [2, 3, 7, 6263]⟩,
  ⟨282091, 3, [2, 3, 5, 9403]⟩,
  ⟨292561, 7, [2, 2, 2, 2, 3, 5, 23, 53]⟩,
  ⟨319387, 2, [2, 3, 53231]⟩,
  ⟨319411, 2, [2, 3, 3, 3, 5, 7, 13, 13]⟩,
  ⟨322067, 2, [2, 161033]⟩,
  ⟨379721, 3, [2, 2, 2, 5, 11, 863]⟩,
  ⟨384481, 7, [2, 2, 2, 2, 2, 3, 3, 3, 5, 89]⟩,
  ⟨394817, 3, [2, 2, 2, 2, 2, 2, 31, 199]⟩,
  ⟨414767, 5, [2, 11, 17, 1109]⟩,
  ⟨430957, 2, [2, 2, 3, 3, 11971]⟩,
  ⟨459007, 3, [2, 3, 113, 677]⟩,
  ⟨461561, 3, [2, 2, 2, 5, 11, 1049]⟩,
  ⟨467531, 6, [2, 5, 7, 6679]⟩,
  ⟨492103, 23, [2, 3, 3, 3, 13, 701]⟩,
  ⟨493853, 2, [2, 2, 331, 373]⟩,
  ⟨510031, 7, [2, 3, 3, 3, 5, 1889]⟩,
  ⟨522061, 6, [2, 2, 3, 5, 7, 11, 113]⟩,
  ⟨552787, 5, [2, 3, 13, 19, 373]⟩,
  ⟨552793, 5, [2, 2, 2, 3, 31, 743]⟩,
  ⟨558499, 2, [2, 3, 93083]⟩,
  ⟨572183, 5, [2, 13, 59, 373]⟩,
  ⟨579883, 3, [2, 3, 127, 761]⟩,
  ⟨598303, 5, [2, 3, 3, 43, 773]⟩,
  ⟨627091, 2, [2, 3, 5, 20903]⟩,
  ⟨637841, 21, [2, 2, 2, 2, 5, 7, 17, 67]⟩,
  ⟨660449, 3, [2, 2, 2, 2, 2, 20639]⟩,
  ⟨665069, 2, [2, 2, 23, 7229]⟩,
  ⟨672901, 2, [2, 2, 3, 5, 5, 2243]⟩,
  ⟨683831, 13, [2, 5, 7, 9769]⟩,
  ⟨684757, 5, [2, 2, 3, 3, 23, 827]⟩,
  ⟨704761, 19, [2, 2, 2, 3, 5, 7, 839]⟩,
  ⟨732541, 10, [2, 2, 3, 5, 29, 421]⟩,
  ⟨735307, 5, [2, 3, 11, 13, 857]⟩,
  ⟨762737, 3, [2, 2, 2, 2, 13, 19, 193]⟩,
  ⟨763423, 3, [2, 3, 11, 43, 269]⟩,
  ⟨788173, 2, [2, 2, 3, 7, 11, 853]⟩,
  ⟨830833, 15, [2, 2, 2, 2, 3, 19, 911]⟩,
  ⟨851647, 3, [2, 3, 141941]⟩,
  ⟨866329, 11, [2, 2, 2, 3, 36097]⟩,
  ⟨888623, 5, [2, 7, 63473]⟩,
  ⟨931837, 2, [2, 2, 3, 19, 61, 67]⟩,
  ⟨935063, 5, [2, 467531]⟩,
  ⟨993821, 2, [2, 2, 5, 17, 37, 79]⟩,
  ⟨1080851, 2, [2, 5, 5, 21617]⟩,
  ⟨1084451, 2, [2, 5, 5, 23, 23, 41]⟩,
  ⟨1149457, 15, [2, 2, 2, 2, 3, 7, 11, 311]⟩,
  ⟨1167449, 3, [2, 2, 2, 145931]⟩,
  ⟨1171579, 2, [2, 3, 19, 43, 239]⟩,
  ⟨1191373, 6, [2, 2, 3, 7, 13, 1091]⟩,
  ⟨1195723, 2, [2, 3, 3, 3, 3, 11, 11, 61]⟩,
  ⟨1204507, 5, [2, 3, 3, 61, 1097]⟩,
  ⟨1205047, 3, [2, 3, 3, 66947]⟩,
  ⟨1269193, 10, [2, 2, 2, 3, 52883]⟩,
  ⟨1275683, 2, [2, 637841]⟩,
  ⟨1347967, 6, [2, 3, 3, 74887]⟩,
  ⟨1353733, 5, [2, 2, 3, 97, 1163]⟩,
  ⟨1366861, 6, [2, 2, 3, 5, 11, 19, 109]⟩,
  ⟨1383937, 5, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 53]⟩,
  ⟨1391323, 2, [2, 3, 67, 3461]⟩,
  ⟨1395943, 3, [2, 3, 197, 1181]⟩,
  ⟨1424443, 3, [2, 3, 199, 1193]⟩,
  ⟨1482307, 3, [2, 3, 7, 29, 1217]⟩,
  ⟨1535837, 2, [2, 2, 599, 641]⟩,
  ⟨1567117, 6, [2, 2, 3, 3, 101, 431]⟩,
  ⟨1571029, 2, [2, 2, 3, 89, 1471]⟩,
  ⟨1628917, 2, [2, 2, 3, 135743]⟩,
  ⟨1886503, 3, [2, 3, 229, 1373]⟩,
  ⟨1886513, 3, [2, 2, 2, 2, 157, 751]⟩,
  ⟨2037757, 13, [2, 2, 3, 7, 17, 1427]⟩,
  ⟨2454637, 5, [2, 2, 3, 59, 3467]⟩,
  ⟨2479237, 2, [2, 2, 3, 206603]⟩,
  ⟨2513123, 2, [2, 661, 1901]⟩,
  ⟨2529463, 3, [2, 3, 13, 32429]⟩,
  ⟨3044803, 5, [2, 3, 17, 29851]⟩,
  ⟨3264829, 2, [2, 2, 3, 7, 38867]⟩,
  ⟨3416953, 13, [2, 2, 2, 3, 7, 11, 43, 43]⟩,
  ⟨3482179, 7, [2, 3, 7, 17, 4877]⟩,
  ⟨3500201, 3, [2, 2, 2, 5, 5, 11, 37, 43]⟩,
  ⟨3706621, 2, [2, 2, 3, 5, 163, 379]⟩,
  ⟨3773027, 2, [2, 1886513]⟩,
  ⟨3989437, 2, [2, 2, 3, 11, 30223]⟩,
  ⟨4534771, 13, [2, 3, 5, 71, 2129]⟩,
  ⟨5064511, 11, [2, 3, 5, 11, 103, 149]⟩,
  ⟨5076443, 2, [2, 7, 479, 757]⟩,
  ⟨5117503, 19, [2, 3, 13, 65609]⟩,
  ⟨5306527, 5, [2, 3, 3, 3, 98269]⟩,
  ⟨5336717, 3, [2, 2, 7, 11, 17327]⟩,
  ⟨5535749, 2, [2, 2, 1383937]⟩,
  ⟨5778439, 3, [2, 3, 37, 26029]⟩,
  ⟨5926729, 11, [2, 2, 2, 3, 246947]⟩,
  ⟨6038099, 2, [2, 11, 23, 11933]⟩,
  ⟨6370543, 3, [2, 3, 3, 3, 117973]⟩,
  ⟨6718489, 19, [2, 2, 2, 3, 7, 7, 29, 197]⟩,
  ⟨7467671, 7, [2, 5, 7, 106681]⟩,
  ⟨7908811, 2, [2, 3, 5, 7, 13, 2897]⟩,
  ⟨8576317, 5, [2, 2, 3, 3, 7, 34033]⟩,
  ⟨8990239, 3, [2, 3, 151, 9923]⟩,
  ⟨9170197, 5, [2, 2, 3, 7, 109169]⟩,
  ⟨9170881, 19, [2, 2, 2, 2, 2, 2, 3, 5, 41, 233]⟩,
  ⟨11229013, 2, [2, 2, 3, 3, 379, 823]⟩,
  ⟨11510231, 13, [2, 5, 379, 3037]⟩,
  ⟨11552213, 2, [2, 2, 7, 31, 13309]⟩,
  ⟨14255627, 5, [2, 7, 11, 92569]⟩,
  ⟨14751887, 5, [2, 17, 137, 3167]⟩,
  ⟨14935343, 5, [2, 7467671]⟩,
  ⟨17396887, 6, [2, 3, 13, 223037]⟩,
  ⟨18263431, 3, [2, 3, 3, 5, 307, 661]⟩,
  ⟨20241187, 2, [2, 3, 7, 17, 28349]⟩,
  ⟨20740403, 2, [2, 1879, 5519]⟩,
  ⟨21472771, 13, [2, 3, 5, 11, 31, 2099]⟩,
  ⟨21869777, 3, [2, 2, 2, 2, 1366861]⟩,
  ⟨22199431, 7, [2, 3, 5, 11, 67271]⟩,
  ⟨28792661, 2, [2, 2, 5, 13, 37, 41, 73]⟩,
  ⟨34104923, 2, [2, 683, 24967]⟩,
  ⟨35864887, 3, [2, 3, 383, 15607]⟩,
  ⟨37140797, 5, [2, 2, 7, 11, 120587]⟩,
  ⟨39449441, 7, [2, 2, 2, 2, 2, 5, 79, 3121]⟩,
  ⟨39577763, 2, [2, 7, 31, 91193]⟩,
  ⟨39626941, 2, [2, 2, 3, 5, 660449]⟩,
  ⟨43052731, 2, [2, 3, 5, 7, 439, 467]⟩,
  ⟨44285993, 3, [2, 2, 2, 5535749]⟩,
  ⟨46574123, 5, [2, 7, 83, 149, 269]⟩,
  ⟨46753151, 7, [2, 5, 5, 935063]⟩,
  ⟨47047331, 2, [2, 5, 11, 17, 139, 181]⟩,
  ⟨47691619, 3, [2, 3, 13, 137, 4463]⟩,
  ⟨48037081, 17, [2, 2, 2, 3, 5, 7, 13, 53, 83]⟩,
  ⟨48063373, 5, [2, 2, 3, 7, 572183]⟩,
  ⟨51245141, 2, [2, 2, 5, 17, 150721]⟩,
  ⟨52274161, 17, [2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 2689]⟩,
  ⟨53257367, 5, [2, 1531, 17393]⟩,
  ⟨53306107, 3, [2, 3, 7, 1269193]⟩,
  ⟨56277101, 2, [2, 2, 5, 5, 11, 11, 4651]⟩,
  ⟨62060021, 2, [2, 2, 5, 11, 282091]⟩,
  ⟨71732389, 2, [2, 2, 3, 7, 13, 13, 31, 163]⟩,
  ⟨82059721, 17, [2, 2, 2, 3, 5, 683831]⟩,
  ⟨87683177, 3, [2, 2, 2, 7, 19, 23, 3583]⟩,
  ⟨89589673, 5, [2, 2, 2, 3, 3, 3, 414767]⟩,
  ⟨95483851, 12, [2, 3, 5, 5, 7, 7, 11, 1181]⟩,
  ⟨108365261, 2, [2, 2, 5, 227, 23869]⟩,
  ⟨111457937, 3, [2, 2, 2, 2, 577, 12073]⟩,
  ⟨113229229, 10, [2, 2, 3, 7, 1347967]⟩,
  ⟨127473943, 5, [2, 3, 317, 67021]⟩,
  ⟨130298323, 2, [2, 3, 7, 11, 139, 2029]⟩,
  ⟨133338869, 2, [2, 2, 13, 29, 29, 3049]⟩,
  ⟨136191721, 17, [2, 2, 2, 3, 5, 7, 73, 2221]⟩,
  ⟨141914947, 2, [2, 3, 17, 1391323]⟩,
  ⟨150332843, 2, [2, 11, 73, 93607]⟩,
  ⟨160174771, 3, [2, 3, 5, 7, 762737]⟩,
  ⟨160479461, 2, [2, 2, 5, 89, 89, 1013]⟩,
  ⟨182634311, 13, [2, 5, 18263431]⟩,
  ⟨189340631, 7, [2, 5, 109, 173707]⟩,
  ⟨201261481, 13, [2, 2, 2, 3, 5, 7, 239597]⟩,
  ⟨208097431, 6, [2, 3, 5, 131, 52951]⟩,
  ⟨217869037, 2, [2, 2, 3, 7, 11, 235789]⟩,
  ⟨221110919, 17, [2, 7, 97, 162821]⟩,
  ⟨232096537, 5, [2, 2, 2, 3, 3, 3, 7, 7, 21929]⟩,
  ⟨251101831, 6, [2, 3, 5, 7, 1195723]⟩,
  ⟨262209281, 3, [2, 2, 2, 2, 2, 2, 2, 2, 5, 127, 1613]⟩,
  ⟨312410911, 7, [2, 3, 5, 7, 29, 43, 1193]⟩,
  ⟨351837221, 2, [2, 2, 5, 7, 2513123]⟩,
  ⟨363858181, 6, [2, 2, 3, 5, 7, 866329]⟩,
  ⟨547620341, 10, [2, 2, 5, 23, 29, 41051]⟩,
  ⟨568614203, 2, [2, 13, 21869777]⟩,
  ⟨575832599, 11, [2, 11, 53, 493853]⟩,
  ⟨585604027, 2, [2, 3, 3, 3, 7, 61, 109, 233]⟩,
  ⟨604842197, 2, [2, 2, 7, 131, 269, 613]⟩,
  ⟨647251721, 3, [2, 2, 2, 5, 19, 851647]⟩,
  ⟨745603139, 2, [2, 7, 53257367]⟩,
  ⟨778986167, 5, [2, 7, 31, 607, 2957]⟩,
  ⟨917087137, 5, [2, 2, 2, 2, 2, 3, 7, 7, 19, 31, 331]⟩,
  ⟨934773179, 2, [2, 593, 788173]⟩,
  ⟨996625831, 12, [2, 3, 5, 139, 199, 1201]⟩,
  ⟨1205476469, 2, [2, 2, 7, 43052731]⟩,
  ⟨1214826131, 2, [2, 5, 7, 7, 2479237]⟩,
  ⟨1361917211, 2, [2, 5, 136191721]⟩,
  ⟨1394714501, 2, [2, 2, 5, 5, 5, 97, 149, 193]⟩,
  ⟨1635665747, 2, [2, 11, 13, 23, 248657]⟩,
  ⟨1706822489, 15, [2, 2, 2, 7, 7, 613, 7103]⟩,
  ⟨1708157531, 2, [2, 5, 109, 1567117]⟩,
  ⟨2229158741, 3, [2, 2, 5, 111457937]⟩,
  ⟨2666986681, 11, [2, 2, 2, 3, 5, 19, 227, 5153]⟩,
  ⟨2723834423, 5, [2, 1361917211]⟩,
  ⟨2848386899, 2, [2, 7, 199, 373, 2741]⟩,
  ⟨2886653113, 13, [2, 2, 2, 3, 7, 7, 2454637]⟩,
  ⟨3021473501, 3, [2, 2, 5, 5, 5, 79, 76493]⟩,
  ⟨3117376319, 7, [2, 7, 37, 223, 26987]⟩,
  ⟨3276517921, 19, [2, 2, 2, 2, 2, 3, 5, 13, 13, 13, 13, 239]⟩,
  ⟨3676071331, 3, [2, 3, 3, 3, 5, 17, 17, 47111]⟩,
  ⟨4032542611, 2, [2, 3, 3, 3, 5, 14935343]⟩,
  ⟨4338835663, 7, [2, 3, 7, 107, 263, 3671]⟩,
  ⟨4748492087, 5, [2, 13, 182634311]⟩,
  ⟨4802611441, 29, [2, 2, 2, 2, 3, 5, 11, 263, 6917]⟩,
  ⟨5908670381, 2, [2, 2, 5, 139, 277, 7673]⟩,
  ⟨7960598843, 2, [2, 7, 568614203]⟩,
  ⟨8492931131, 2, [2, 5, 1277, 665069]⟩,
  ⟨11488911589, 2, [2, 2, 3, 3, 3, 7, 11, 37, 37339]⟩,
  ⟨12936304421, 2, [2, 2, 5, 13, 13, 41, 277, 337]⟩,
  ⟨13598393089, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 2529463]⟩,
  ⟨13739597803, 2, [2, 3, 3, 7, 71, 1535837]⟩,
  ⟨15100497917, 2, [2, 2, 7, 31, 17396887]⟩,
  ⟨16656709681, 14, [2, 2, 2, 2, 3, 3, 5, 13, 359, 4957]⟩,
  ⟨16985862263, 5, [2, 8492931131]⟩,
  ⟨19408913261, 2, [2, 2, 5, 11, 17, 373, 13913]⟩,
  ⟨19481464031, 7, [2, 5, 7, 6287, 44267]⟩,
  ⟨24903325661, 2, [2, 2, 5, 199, 397, 15761]⟩,
  ⟨25085030513, 3, [2, 2, 2, 2, 1229, 1275683]⟩,
  ⟨31130721917, 3, [2, 2, 7, 31, 35864887]⟩,
  ⟨37226181521, 15, [2, 2, 2, 2, 5, 11, 173, 439, 557]⟩,
  ⟨38568967187, 2, [2, 53, 363858181]⟩,
  ⟨39168525373, 11, [2, 2, 3, 23, 141914947]⟩,
  ⟨43713558101, 2, [2, 2, 5, 5, 229, 457, 4177]⟩,
  ⟨47690229611, 10, [2, 5, 8539, 558499]⟩,
  ⟨52129070633, 3, [2, 2, 2, 107, 7741, 7867]⟩,
  ⟨52379047267, 2, [2, 3, 7, 13, 31, 61, 97, 523]⟩,
  ⟨52753304641, 19, [2, 2, 2, 2, 2, 2, 3, 5, 89, 479, 1289]⟩,
  ⟨64141071121, 17, [2, 2, 2, 2, 3, 3, 5, 7, 503, 25301]⟩,
  ⟨69438918701, 2, [2, 2, 5, 5, 109, 6370543]⟩,
  ⟨75137056459, 11, [2, 3, 43, 73, 3989437]⟩,
  ⟨96427561501, 2, [2, 2, 3, 3, 5, 5, 5, 17, 31, 73, 557]⟩,
  ⟨100648118041, 17, [2, 2, 2, 3, 5, 29, 47, 563, 1093]⟩,
  ⟨134911615231, 6, [2, 3, 3, 3, 5, 7, 7, 907, 11243]⟩,
  ⟨138877837403, 2, [2, 69438918701]⟩,
  ⟨145159381141, 2, [2, 2, 3, 5, 103, 617, 38069]⟩,
  ⟨153436090543, 3, [2, 3, 7, 37, 73, 751, 1801]⟩,
  ⟨197766983233, 10, [2, 2, 2, 2, 2, 2, 3, 3, 7, 13, 3773027]⟩,
  ⟨215227848907, 2, [2, 3, 3, 7, 1708157531]⟩,
  ⟨465900166691, 2, [2, 5, 7, 1123, 5926729]⟩,
  ⟨502628805631, 3, [2, 3, 3, 3, 5, 7, 89, 373, 8011]⟩,
  ⟨507307398127, 3, [2, 3, 101, 5153, 162457]⟩,
  ⟨713406215047, 3, [2, 3, 7, 16985862263]⟩,
  ⟨802198966531, 2, [2, 3, 5, 13, 61, 61, 552787]⟩,
  ⟨805243954219, 2, [2, 3, 11, 37, 101, 3264829]⟩,
  ⟨875296605041, 3, [2, 2, 2, 2, 5, 11, 11, 13, 967, 7193]⟩,
  ⟨1208179545301, 2, [2, 2, 3, 3, 5, 5, 7, 13, 14751887]⟩,
  ⟨1274564409623, 5, [2, 7, 102451, 888623]⟩,
  ⟨1855860368209, 19, [2, 2, 2, 2, 3, 7, 7, 11, 71732389]⟩,
  ⟨2157039208787, 2, [2, 7, 11, 12959, 1080851]⟩,
  ⟨2439757997191, 12, [2, 3, 3, 5, 29, 934773179]⟩,
  ⟨2585122674619, 3, [2, 3, 11, 39168525373]⟩,
  ⟨4242586390571, 6, [2, 5, 11, 38568967187]⟩,
  ⟨7506586171153, 5, [2, 2, 2, 2, 3, 3, 52129070633]⟩,
  ⟨8094696913861, 2, [2, 2, 3, 5, 134911615231]⟩,
  ⟨8893601686247, 5, [2, 100411, 44285993]⟩,
  ⟨11016462577051, 2, [2, 3, 3, 5, 5, 7, 31, 103, 149, 7351]⟩,
  ⟨15595887414521, 3, [2, 2, 2, 5, 7, 71, 1987, 394817]⟩,
  ⟨18145704541823, 5, [2, 11, 13, 29, 12791, 171043]⟩,
  ⟨18871143464293, 2, [2, 2, 3, 7, 19, 41, 67, 163, 26407]⟩,
  ⟨18944890940537, 3, [2, 2, 2, 11, 11, 109, 149, 1205047]⟩,
  ⟨24918639887359, 3, [2, 3, 3, 7, 197766983233]⟩,
  ⟨32528030679467, 2, [2, 7, 853, 2723834423]⟩,
  ⟨41284013010997, 15, [2, 2, 3, 7, 17, 211, 5171, 26497]⟩,
  ⟨93115265278967, 5, [2, 7, 499, 1187, 11229013]⟩,
  ⟨126867415853933, 2, [2, 2, 13, 2439757997191]⟩,
  ⟨251059142817757, 14, [2, 2, 3, 3, 3, 7, 13, 43, 251, 1471, 1609]⟩,
  ⟨695733826235449, 19, [2, 2, 2, 3, 7, 11, 13, 5659, 5117503]⟩,
  ⟨704888374953941, 2, [2, 2, 5, 47, 251, 563, 5306527]⟩,
  ⟨1132454163544897, 5, [2, 2, 2, 2, 2, 2, 3, 109, 373, 4549, 31891]⟩,
  ⟨1812169199976451, 19, [2, 3, 5, 5, 7, 19, 349, 2143, 121453]⟩,
  ⟨1940350890330343, 3, [2, 3, 3, 7, 19, 59, 61, 97, 353, 6577]⟩,
  ⟨4228269369065659, 3, [2, 3, 3, 3, 3, 3, 7, 13873, 89589673]⟩,
  ⟨5369774066233711, 3, [2, 3, 5, 7, 17, 373, 4032542611]⟩,
  ⟨9619414659135667, 7, [2, 3, 3, 7, 11, 373, 461, 571, 70687]⟩,
  ⟨20504128695797293, 6, [2, 2, 3, 7, 13, 43, 131, 523, 907, 7027]⟩,
  ⟨29785404613009501, 19, [2, 2, 3, 3, 5, 5, 5, 7, 7, 13, 6379, 1628917]⟩,
  ⟨73467869634582697, 10, [2, 2, 2, 3, 3, 3, 3, 3, 7, 13, 211, 647, 1531, 1987]⟩,
  ⟨143554218709131407, 5, [2, 11, 2557, 23549, 108365261]⟩,
  ⟨178250690949465223, 5, [2, 3, 3, 3, 11, 53, 131, 2011, 3851, 5581]⟩,
  ⟨555085255645420259, 2, [2, 11, 2837, 8893601686247]⟩,
  ⟨606819449156338057, 5, [2, 2, 2, 3, 19, 29, 58907, 778986167]⟩,
  ⟨837197335075000483, 3, [2, 3, 3, 11, 4228269369065659]⟩,
  ⟨967794128702071679, 7, [2, 7, 9209, 7506586171153]⟩,
  ⟨1132476710598889987, 2, [2, 3, 11, 11, 59, 6211, 13217, 322067]⟩,
  ⟨1651113709150307137, 5, [2, 2, 2, 2, 2, 2, 3, 7, 17, 73, 103, 157, 199, 283, 1087]⟩,
  ⟨3124914562747294549, 2, [2, 2, 3, 7, 11, 1171579, 2886653113]⟩,
  ⟨6765811783780036261, 10, [2, 2, 3, 5, 7, 13, 19, 31, 37, 43, 67, 137, 144061]⟩,
  ⟨13625956967612438879, 17, [2, 11, 13, 94951, 319387, 1571029]⟩,
  ⟨13627953404099290499, 2, [2, 11, 547, 1132454163544897]⟩,
  ⟨40911050578149780601, 7, [2, 2, 2, 3, 5, 5, 11, 13, 37, 43, 139, 631, 3416953]⟩,
  ⟨47834644354838156839, 3, [2, 3, 11, 739, 8527, 98519, 1167449]⟩,
  ⟨52198426022458982993, 3, [2, 2, 2, 2, 11, 17, 232189, 75137056459]⟩,
  ⟨52656294468230255461, 6, [2, 2, 3, 5, 7, 34104923, 3676071331]⟩,
  ⟨62246266355102810647, 3, [2, 3, 17, 79, 101, 179, 47527, 8990239]⟩,
  ⟨81042426245204504653, 2, [2, 2, 3, 11, 13, 67, 704888374953941]⟩,
  ⟨210988204328838971959, 3, [2, 3, 7, 11, 1913, 11510231, 20740403]⟩,
  ⟨579189657172292026411, 3, [2, 3, 5, 11, 23, 1553, 13367, 55219, 66571]⟩,
  ⟨1050148826719336195721, 3, [2, 2, 2, 5, 11, 53, 71, 4567, 138877837403]⟩,
  ⟨1809873235795386729241, 23, [2, 2, 2, 3, 3, 5, 7, 13, 59, 163, 1741, 3541, 931837]⟩,
  ⟨2346320474383711003267, 2, [2, 3, 11, 23, 71, 101, 137, 881, 5591, 319411]⟩,
  ⟨26550464126812634441687, 5, [2, 11, 29, 43, 967794128702071679]⟩,
  ⟨54865148032607481054509, 2, [2, 2, 11, 11, 137, 829, 8537, 20233, 5778439]⟩,
  ⟨109912203092239643840221, 10, [2, 2, 3, 3, 5, 7, 7, 7, 19, 127, 199, 523, 29989, 236377]⟩,
  ⟨369211100186859029135807, 5, [2, 7, 11, 29, 239, 307, 2221, 507307398127]⟩,
  ⟨381890583129299203178561, 3, [2, 2, 2, 2, 2, 2, 5, 11, 58193, 39626941, 47047331]⟩,
  ⟨398341412240537151131351, 11, [2, 5, 5, 11, 23, 229, 251101831, 547620341]⟩,
  ⟨751670559138758105956097, 3, [2, 2, 2, 2, 2, 2, 2, 2, 13, 17, 31, 37, 409, 1129, 25085030513]⟩]

def table : Table := #[
  [],
  [(193, ⟨74, 12, [(4, [1394714501]), (6, [1208179545301]), (10, [27259])], []⟩),
   (257, ⟨16, 14, [(2, [1087]), (6, [160174771]), (8, [1087]), (10, [54865148032607481054509]), (12, [1327])], []⟩),
   (449, ⟨1, 8, [(2, [2083])], []⟩),
   (577, ⟨1, 6, [], []⟩),
   (641, ⟨0, 6, [], []⟩),
   (769, ⟨0, 5, [(4, [647251721])], []⟩),
   (1153, ⟨0, 3, [], []⟩),
   (1217, ⟨0, 3, [(2, [1482307])], []⟩),
   (1409, ⟨0, 3, [], []⟩),
   (1601, ⟨0, 2, [], []⟩),
   (2113, ⟨0, 2, [], []⟩),
   (2689, ⟨0, 2, [], []⟩),
   (2753, ⟨0, 2, [], []⟩),
   (6529, ⟨1, 5, [(4, [82059721])], [(491, 47)]⟩),
   (20161, ⟨0, 2, [], [(613, 20)]⟩),
   (26881, ⟨0, 6, [], [(67, 85)]⟩),
   (27457, ⟨0, 1, [], [(103, 13)]⟩),
   (40897, ⟨0, 2, [], [(881, 16)]⟩),
   (147073, ⟨0, 4, [], [(383, 66)]⟩),
   (9170881, ⟨0, 4, [], [(139, 85)]⟩),
   (262209281, ⟨0, 3, [], [(127, 56)]⟩),
   (13598393089, ⟨0, 1, [], [(563, 2)]⟩),
   (52753304641, ⟨0, 1, [], [(479, 31)]⟩),
   (1651113709150307137, ⟨0, 2, [], [(1087, 61)]⟩),
   (381890583129299203178561, ⟨0, 1, [], [(1087, 20)]⟩),
   (751670559138758105956097, ⟨0, 1, [], [(31, 30)]⟩)],
  [],
  [(67, ⟨369, 18, [(4, [26881]), (6, [522061]), (12, [126867415853933]), (16, [443])], []⟩),
   (131, ⟨148, 14, [(2, [17293]), (6, [211093]), (8, [17293]), (10, [1453, 15401])], []⟩),
   (643, ⟨0, 6, [], []⟩),
   (1091, ⟨0, 3, [(2, [1191373])], []⟩),
   (1283, ⟨0, 3, [], []⟩),
   (1667, ⟨0, 2, [], []⟩),
   (1987, ⟨1, 8, [(4, [15595887414521]), (6, [5369774066233711])], [(647, 63)]⟩),
   (2179, ⟨0, 2, [], []⟩),
   (2243, ⟨0, 2, [], []⟩),
   (2371, ⟨0, 2, [], []⟩),
   (10243, ⟨0, 4, [], [(563, 38)]⟩),
   (10627, ⟨0, 3, [], [(191, 30)]⟩),
   (26371, ⟨0, 4, [], [(2053, 48)]⟩),
   (78787, ⟨0, 1, [], [(1223, 5)]⟩),
   (1482307, ⟨0, 1, [], [(1217, 6)]⟩),
   (3044803, ⟨0, 1, [], [(19, 12)]⟩),
   (3482179, ⟨0, 2, [], [(2053, 26)]⟩),
   (21472771, ⟨0, 2, [], [(523, 25)]⟩),
   (745603139, ⟨0, 2, [], [(137, 43)]⟩),
   (802198966531, ⟨0, 2, [], [(113, 41)]⟩),
   (1812169199976451, ⟨0, 1, [], [(349, 34)]⟩),
   (1132476710598889987, ⟨0, 1, [], [(269, 37)]⟩),
   (13627953404099290499, ⟨0, 1, [], [(139, 43)]⟩),
   (2346320474383711003267, ⟨0, 1, [], [(137, 14)]⟩)],
  [],
  [(197, ⟨71, 12, [(2, [2053]), (4, [991, 2311, 661]), (8, [2053]), (10, [9109])], []⟩),
   (389, ⟨1, 10, [(6, [148933])], []⟩),
   (709, ⟨1, 10, [(6, [351837221])], [(227, 50)]⟩),
   (773, ⟨0, 5, [(2, [598303])], []⟩),
   (1093, ⟨0, 3, [], []⟩),
   (1669, ⟨0, 2, [], []⟩),
   (1733, ⟨0, 2, [], []⟩),
   (1861, ⟨0, 2, [], []⟩),
   (2053, ⟨0, 9, [(4, [26371]), (6, [3482179])], [(197, 76)]⟩),
   (2309, ⟨0, 2, [], []⟩),
   (2437, ⟨0, 2, [], []⟩),
   (2693, ⟨0, 2, [], []⟩),
   (12421, ⟨0, 2, [], [(28057, 16)]⟩),
   (148933, ⟨0, 2, [], [(389, 30)]⟩),
   (672901, ⟨0, 1, [], [(787, 2)]⟩),
   (1353733, ⟨0, 1, [], [(1163, 7)]⟩),
   (1394714501, ⟨1, 2, [], [(193, 61)]⟩),
   (8094696913861, ⟨0, 1, [], [(5347, 5)]⟩)],
  [],
  [(71, ⟨377, 12, [(2, [5113]), (8, [5113]), (10, [143554218709131407])], []⟩),
   (199, ⟨69, 12, [(4, [22199431]), (6, [11552213])], []⟩),
   (263, ⟨1, 15, [(4, [4802611441]), (6, [7211]), (10, [3124914562747294549]), (12, [677])], []⟩),
   (647, ⟨1, 9, [(2, [1987]), (6, [73467869634582697]), (8, [1987])], [(43, 33)]⟩),
   (839, ⟨1, 4, [(2, [704761])], []⟩),
   (967, ⟨0, 5, [(4, [875296605041])], [(1109, 8)]⟩),
   (1031, ⟨0, 4, [], []⟩),
   (1223, ⟨1, 3, [(2, [78787])], []⟩),
   (1543, ⟨0, 2, [], []⟩),
   (1607, ⟨0, 2, [], []⟩),
   (2311, ⟨0, 4, [], [(197, 25)]⟩),
   (2503, ⟨0, 2, [], []⟩),
   (3911, ⟨0, 2, [], [(29, 10)]⟩),
   (4999, ⟨0, 3, [], [(227, 19)]⟩),
   (20359, ⟨0, 2, [], [(97, 26)]⟩),
   (263047, ⟨0, 2, [], [(401, 27)]⟩),
   (492103, ⟨0, 4, [], [(701, 62)]⟩),
   (22199431, ⟨0, 3, [], [(199, 61)]⟩),
   (221110919, ⟨0, 1, [], [(467, 15)]⟩),
   (713406215047, ⟨0, 1, [], [(419, 11)]⟩),
   (178250690949465223, ⟨0, 1, [], [(53, 46)]⟩)],
  [],
  [(73, ⟨364, 12, [(4, [28792661]), (6, [153436090543]), (10, [461561])], []⟩),
   (137, ⟨148, 12, [(6, [745603139]), (10, [2346320474383711003267])], []⟩),
   (457, ⟨1, 8, [(4, [43713558101]), (6, [5741])], []⟩),
   (521, ⟨43, 2, [], []⟩),
   (1033, ⟨0, 4, [], []⟩),
   (1097, ⟨0, 3, [(2, [1204507])], []⟩),
   (1289, ⟨1, 4, [(2, [13093])], [(23, 17)]⟩),
   (1481, ⟨0, 3, [], []⟩),
   (1609, ⟨0, 3, [], [(37140797, 7)]⟩),
   (1801, ⟨0, 2, [], []⟩),
   (1993, ⟨0, 2, [], []⟩),
   (2377, ⟨0, 2, [], []⟩),
   (2441, ⟨0, 2, [], []⟩),
   (2633, ⟨0, 2, [], [(269, 6)]⟩),
   (14281, ⟨0, 6, [], [(727, 71)]⟩),
   (63113, ⟨0, 2, [], [(241, 31)]⟩),
   (379721, ⟨0, 1, [], [(223, 16)]⟩),
   (82059721, ⟨0, 1, [], [(6529, 1)]⟩),
   (647251721, ⟨0, 1, [], [(769, 3)]⟩),
   (606819449156338057, ⟨0, 1, [], [(778986167, 10)]⟩),
   (1050148826719336195721, ⟨0, 1, [], [(173, 15)]⟩)],
  [],
  [(139, ⟨116, 16, [(4, [9170881]), (6, [87683177, 2857]), (10, [13627953404099290499]), (12, [6449])], []⟩),
   (331, ⟨0, 12, [(6, [604842197])], []⟩),
   (523, ⟨0, 7, [(4, [21472771]), (6, [20504128695797293])], []⟩),
   (587, ⟨0, 6, [(2, [631])], []⟩),
   (907, ⟨0, 4, [], []⟩),
   (971, ⟨0, 4, [], []⟩),
   (1163, ⟨0, 3, [(2, [1353733])], []⟩),
   (1291, ⟨0, 3, [], []⟩),
   (1483, ⟨0, 3, [], []⟩),
   (1867, ⟨0, 2, [], []⟩),
   (1931, ⟨0, 2, [], []⟩),
   (2251, ⟨0, 2, [], []⟩),
   (2699, ⟨0, 2, [], []⟩),
   (3019, ⟨1, 8, [(6, [43933])], [(239, 79)]⟩),
   (8011, ⟨1, 6, [], [(89, 74)]⟩),
   (8971, ⟨0, 4, [], [(409, 43)]⟩),
   (735307, ⟨0, 1, [], [(857, 18)]⟩),
   (7908811, ⟨0, 3, [], [(31, 50)]⟩),
   (14255627, ⟨0, 1, [], [(439, 20)]⟩),
   (95483851, ⟨0, 2, [], [(233, 47)]⟩),
   (215227848907, ⟨0, 2, [], [(229, 47)]⟩)],
  [],
  [(269, ⟨1, 15, [(6, [25229, 631, 2633]), (10, [1132476710598889987]), (12, [2003])], []⟩),
   (397, ⟨1, 10, [(4, [24903325661]), (6, [1149457])], []⟩),
   (461, ⟨1, 8, [(2, [571]), (6, [9619414659135667])], []⟩),
   (653, ⟨0, 6, [], []⟩),
   (1229, ⟨0, 3, [], []⟩),
   (1549, ⟨0, 2, [], []⟩),
   (1613, ⟨0, 2, [], []⟩),
   (1741, ⟨0, 2, [], []⟩),
   (1933, ⟨0, 2, [], []⟩),
   (1997, ⟨0, 2, [], []⟩),
   (2381, ⟨0, 2, [], []⟩),
   (17293, ⟨1, 6, [(4, [384481])], [(131, 83)]⟩),
   (19853, ⟨1, 2, [], [(311, 27)]⟩),
   (25229, ⟨0, 4, [], [(269, 57)]⟩),
   (156941, ⟨0, 2, [], [(487, 27)]⟩),
   (522061, ⟨0, 4, [], [(67, 73)]⟩),
   (1191373, ⟨0, 1, [], [(1091, 9)]⟩),
   (5336717, ⟨0, 4, [], [(23, 89)]⟩),
   (48063373, ⟨0, 2, [], [(409, 26)]⟩),
   (81042426245204504653, ⟨0, 1, [], [(149, 14)]⟩)],
  [],
  [(79, ⟨304, 16, [(4, [39449441]), (6, [2017]), (10, [5479])], []⟩),
   (271, ⟨37, 10, [(6, [9170197])], []⟩),
   (463, ⟨1, 8, [(4, [52274161])], []⟩),
   (719, ⟨1, 5, [(2, [487, 1063])], []⟩),
   (911, ⟨0, 10, [(2, [830833]), (8, [830833])], [(19, 63)]⟩),
   (1039, ⟨0, 4, [], []⟩),
   (1103, ⟨0, 3, [], []⟩),
   (1231, ⟨0, 3, [], []⟩),
   (1423, ⟨0, 3, [], []⟩),
   (1487, ⟨1, 2, [], []⟩),
   (1871, ⟨0, 2, [], []⟩),
   (1999, ⟨0, 2, [], []⟩),
   (2063, ⟨0, 2, [], []⟩),
   (2383, ⟨0, 2, [], []⟩),
   (2447, ⟨0, 2, [], []⟩),
   (2767, ⟨0, 2, [], []⟩),
   (510031, ⟨0, 3, [], [(349, 51)]⟩),
   (4338835663, ⟨0, 2, [], [(181, 45)]⟩),
   (143554218709131407, ⟨0, 1, [], [(71, 12)]⟩)],
  [],
  [(17, ⟨1909, 4, [(2, [307])], []⟩),
   (337, ⟨1, 12, [(4, [12936304421]), (10, [575832599])], []⟩),
   (401, ⟨1, 10, [(6, [263047])], []⟩),
   (593, ⟨1, 6, [(2, [2161]), (4, [56277101])], []⟩),
   (977, ⟨0, 4, [], []⟩),
   (1297, ⟨0, 3, [], []⟩),
   (1361, ⟨0, 3, [], []⟩),
   (1489, ⟨0, 3, [], []⟩),
   (1553, ⟨0, 2, [], []⟩),
   (1873, ⟨0, 2, [], []⟩),
   (2129, ⟨0, 5, [(2, [4534771]), (4, [47690229611])], [(23, 35)]⟩),
   (292561, ⟨0, 6, [], [(23, 98)]⟩),
   (1149457, ⟨0, 2, [], [(397, 28)]⟩),
   (37226181521, ⟨0, 2, [], [(439, 37)]⟩),
   (64141071121, ⟨0, 1, [], [(503, 27)]⟩),
   (1855860368209, ⟨0, 1, [], [(37, 37)]⟩),
   (52198426022458982993, ⟨0, 1, [], [(181, 15)]⟩)],
  [],
  [(19, ⟨1637, 19, [(4, [911]), (6, [70841, 701]), (10, [62060021]), (12, [133338869]), (16, [3044803]), (18, [109912203092239643840221])], []⟩),
   (83, ⟨357, 5, [(2, [367]), (4, [48037081])], []⟩),
   (211, ⟨59, 12, [(10, [2069])], []⟩),
   (467, ⟨1, 8, [(2, [11503]), (6, [221110919])], []⟩),
   (659, ⟨0, 6, [(4, [993821])], []⟩),
   (787, ⟨0, 5, [(4, [672901])], []⟩),
   (1171, ⟨0, 3, [], []⟩),
   (1427, ⟨1, 3, [(2, [2037757])], []⟩),
   (1619, ⟨0, 2, [], []⟩),
   (1747, ⟨0, 2, [], []⟩),
   (1811, ⟨0, 2, [], []⟩),
   (2003, ⟨0, 4, [(2, [38971])], [(269, 21)]⟩),
   (2131, ⟨0, 2, [], []⟩),
   (2579, ⟨0, 2, [], []⟩),
   (2707, ⟨0, 2, [], []⟩),
   (4051, ⟨0, 3, [], [(797, 21)]⟩),
   (4691, ⟨1, 2, [], [(59, 18)]⟩),
   (11987, ⟨0, 1, [], [(419, 6)]⟩),
   (132947, ⟨0, 2, [], [(41, 32)]⟩),
   (193811, ⟨0, 2, [], [(677, 34)]⟩),
   (627091, ⟨0, 3, [], [(107, 54)]⟩),
   (6038099, ⟨0, 3, [], [(43, 65)]⟩),
   (130298323, ⟨0, 2, [], [(277, 32)]⟩),
   (1214826131, ⟨0, 2, [], [(107, 40)]⟩),
   (1635665747, ⟨0, 1, [], [(107, 13)]⟩),
   (2848386899, ⟨0, 1, [], [(677, 15)]⟩),
   (2157039208787, ⟨0, 2, [], [(283, 49)]⟩)],
  [],
  [(149, ⟨128, 12, [(4, [2861]), (6, [11016462577051]), (10, [81042426245204504653])], []⟩),
   (277, ⟨35, 10, [(4, [5908670381]), (6, [130298323])], []⟩),
   (661, ⟨0, 6, [], [(197, 8)]⟩),
   (853, ⟨0, 4, [], []⟩),
   (1109, ⟨1, 3, [(2, [967])], []⟩),
   (1237, ⟨0, 3, [], []⟩),
   (1301, ⟨0, 3, [(2, [1699])], []⟩),
   (1429, ⟨0, 3, [], []⟩),
   (1493, ⟨0, 3, [], []⟩),
   (1621, ⟨0, 2, [], []⟩),
   (1877, ⟨0, 2, [], []⟩),
   (2069, ⟨0, 3, [], [(211, 15)]⟩),
   (2389, ⟨0, 2, [], []⟩),
   (3541, ⟨1, 6, [], [(59, 62)]⟩),
   (6037, ⟨0, 4, [], [(509, 44)]⟩),
   (6101, ⟨0, 5, [], [(1723, 50)]⟩),
   (9109, ⟨0, 2, [], [(197, 15)]⟩),
   (14869, ⟨0, 2, [], [(479, 13)]⟩),
   (211093, ⟨0, 4, [], [(131, 54)]⟩),
   (684757, ⟨0, 1, [], [(827, 19)]⟩),
   (9170197, ⟨0, 2, [], [(271, 32)]⟩),
   (11552213, ⟨0, 2, [], [(199, 46)]⟩),
   (28792661, ⟨0, 3, [], [(73, 50)]⟩),
   (51245141, ⟨0, 1, [], [(733, 5)]⟩),
   (604842197, ⟨0, 2, [], [(331, 46)]⟩),
   (2229158741, ⟨0, 1, [], [(607, 15)]⟩),
   (43713558101, ⟨0, 1, [], [(457, 34)]⟩),
   (145159381141, ⟨0, 1, [], [(617, 14)]⟩),
   (1208179545301, ⟨0, 2, [], [(193, 46)]⟩),
   (3124914562747294549, ⟨0, 1, [], [(263, 41)]⟩)],
  [],
  [(23, ⟨1295, 26, [(4, [292561]), (6, [5336717]), (12, [47691619]), (16, [62246266355102810647]), (18, [2129]), (22, [1289]), (24, [292561])], []⟩),
   (151, ⟨125, 12, [(6, [7960598843]), (10, [18145704541823])], []⟩),
   (599, ⟨0, 6, [], []⟩),
   (727, ⟨0, 12, [(4, [14281]), (6, [19481464031])], [(281, 65)]⟩),
   (919, ⟨0, 4, [], []⟩),
   (983, ⟨1, 4, [(2, [9391])], []⟩),
   (1303, ⟨0, 5, [], [(359, 22)]⟩),
   (1367, ⟨0, 3, [], []⟩),
   (1559, ⟨0, 2, [], []⟩),
   (1879, ⟨0, 2, [], []⟩),
   (2647, ⟨0, 2, [], []⟩),
   (2711, ⟨0, 2, [], []⟩),
   (9431, ⟨0, 5, [], [(173, 59)]⟩),
   (12503, ⟨1, 2, [], [(157, 25)]⟩),
   (22039, ⟨0, 1, [], [(1319, 3)]⟩),
   (30103, ⟨0, 6, [(4, [4651])], [(173, 74)]⟩),
   (127473943, ⟨0, 1, [], [(150332843, 5)]⟩),
   (189340631, ⟨0, 1, [], [(683, 9)]⟩),
   (208097431, ⟨0, 2, [], [(547, 32)]⟩),
   (575832599, ⟨0, 1, [], [(337, 10)]⟩),
   (1274564409623, ⟨0, 1, [], [(307, 33)]⟩),
   (62246266355102810647, ⟨0, 1, [], [(23, 44)]⟩),
   (26550464126812634441687, ⟨0, 1, [], [(239, 16)]⟩),
   (398341412240537151131351, ⟨0, 1, [], [(229, 16)]⟩)],
  [],
  [(89, ⟨272, 14, [(2, [8011]), (4, [691, 701]), (6, [502628805631]), (8, [8011]), (12, [29785404613009501])], []⟩),
   (281, ⟨32, 10, [(2, [727]), (8, [727])], []⟩),
   (409, ⟨0, 9, [(4, [8971]), (6, [48063373])], []⟩),
   (601, ⟨0, 6, [], []⟩),
   (857, ⟨0, 4, [(2, [735307])], []⟩),
   (1049, ⟨0, 4, [], []⟩),
   (1433, ⟨0, 3, [], []⟩),
   (1753, ⟨0, 2, [], []⟩),
   (2137, ⟨0, 2, [], []⟩),
   (2393, ⟨0, 2, [], []⟩),
   (2521, ⟨0, 2, [], []⟩),
   (2713, ⟨0, 2, [], []⟩),
   (3673, ⟨0, 2, [], [(1151, 7)]⟩),
   (28057, ⟨1, 6, [(4, [12421])], [(167, 74)]⟩),
   (552793, ⟨0, 2, [], [(743, 24)]⟩),
   (6718489, ⟨0, 3, [], [(293, 59)]⟩),
   (48037081, ⟨0, 1, [], [(83, 3)]⟩),
   (232096537, ⟨0, 1, [], [(311, 23)]⟩),
   (1706822489, ⟨0, 1, [], [(433, 21)]⟩),
   (100648118041, ⟨0, 1, [], [(563, 20)]⟩),
   (1809873235795386729241, ⟨0, 1, [], [(59, 3)]⟩)],
  [],
  [(283, ⟨15, 12, [(4, [5064511]), (6, [2157039208787]), (10, [214237])], []⟩),
   (347, ⟨1, 11, [(4, [46753151]), (6, [39577763]), (10, [763423])], []⟩),
   (859, ⟨0, 4, [], [(61, 2)]⟩),
   (1051, ⟨0, 8, [], [(307, 50)]⟩),
   (1307, ⟨0, 3, [(2, [55147])], []⟩),
   (1499, ⟨1, 2, [], []⟩),
   (1627, ⟨0, 2, [], []⟩),
   (2011, ⟨0, 2, [], []⟩),
   (2203, ⟨0, 2, [], []⟩),
   (2267, ⟨0, 2, [], []⟩),
   (2459, ⟨0, 2, [], []⟩),
   (3931, ⟨0, 4, [], [(617, 33)]⟩),
   (1204507, ⟨0, 1, [], [(1097, 9)]⟩),
   (5076443, ⟨0, 2, [], [(223, 44)]⟩),
   (11016462577051, ⟨0, 1, [], [(149, 43)]⟩)],
  [],
  [(29, ⟨1027, 18, [(4, [732541]), (10, [18944890940537]), (12, [4748492087]), (16, [3911])], []⟩),
   (157, ⟨131, 10, [(6, [12503, 1205476469])], []⟩),
   (349, ⟨7, 10, [(4, [510031]), (6, [1812169199976451])], []⟩),
   (541, ⟨1, 7, [(6, [46574123])], []⟩),
   (733, ⟨1, 5, [(4, [51245141])], []⟩),
   (797, ⟨0, 5, [(2, [4051])], []⟩),
   (1117, ⟨0, 3, [], []⟩),
   (1181, ⟨1, 3, [(2, [1395943])], []⟩),
   (1373, ⟨1, 3, [(2, [1886503])], []⟩),
   (1693, ⟨0, 3, [], [(1259, 13)]⟩),
   (1949, ⟨0, 2, [], []⟩),
   (2141, ⟨0, 2, [], []⟩),
   (2269, ⟨0, 2, [], []⟩),
   (2333, ⟨0, 2, [], []⟩),
   (43933, ⟨0, 2, [], [(3019, 20)]⟩),
   (214237, ⟨0, 1, [], [(283, 16)]⟩),
   (233437, ⟨0, 3, [], [(367, 51)]⟩),
   (993821, ⟨0, 1, [], [(659, 11)]⟩),
   (3021473501, ⟨0, 1, [], [(743, 5)]⟩),
   (24903325661, ⟨0, 2, [], [(397, 46)]⟩),
   (96427561501, ⟨0, 1, [], [(557, 21)]⟩),
   (251059142817757, ⟨0, 1, [], [(251, 32)]⟩),
   (29785404613009501, ⟨0, 1, [], [(89, 9)]⟩),
   (109912203092239643840221, ⟨0, 1, [], [(19, 4)]⟩)],
  [],
  [(31, ⟨933, 22, [(6, [917087137]), (10, [150332843]), (12, [7908811]), (16, [751670559138758105956097]), (18, [571])], []⟩),
   (223, ⟨50, 12, [(6, [5076443, 1709]), (10, [379721])], []⟩),
   (479, ⟨0, 8, [(2, [5347]), (4, [52753304641]), (6, [14869])], []⟩),
   (607, ⟨1, 6, [(4, [2229158741])], []⟩),
   (863, ⟨0, 4, [], []⟩),
   (991, ⟨1, 6, [], [(197, 28)]⟩),
   (1439, ⟨0, 3, [], []⟩),
   (1567, ⟨0, 2, [], []⟩),
   (1759, ⟨0, 2, [], []⟩),
   (1823, ⟨0, 2, [], []⟩),
   (1951, ⟨0, 2, [], []⟩),
   (2143, ⟨0, 2, [], []⟩),
   (2207, ⟨0, 2, [], []⟩),
   (2399, ⟨0, 2, [], []⟩),
   (2591, ⟨0, 2, [], []⟩),
   (2719, ⟨0, 2, [], []⟩),
   (5023, ⟨0, 2, [], [(953, 14)]⟩),
   (598303, ⟨0, 2, [], [(773, 22)]⟩),
   (763423, ⟨0, 1, [], [(347, 7)]⟩),
   (312410911, ⟨0, 1, [], [(613, 2)]⟩),
   (19481464031, ⟨0, 2, [], [(727, 52)]⟩),
   (13625956967612438879, ⟨0, 1, [], [(241, 16)]⟩)],
  [],
  [(97, ⟨224, 16, [(6, [20241187]), (10, [837197335075000483]), (12, [20359])], []⟩),
   (353, ⟨1, 11, [(2, [6577]), (4, [3706621]), (6, [1940350890330343]), (8, [6577])], []⟩),
   (673, ⟨0, 6, [(4, [2531])], []⟩),
   (929, ⟨1, 4, [(2, [5503])], []⟩),
   (1249, ⟨0, 3, [], []⟩),
   (1697, ⟨0, 2, [], []⟩),
   (1889, ⟨0, 2, [], []⟩),
   (2017, ⟨0, 8, [], [(79, 63)]⟩),
   (2081, ⟨0, 2, [], []⟩),
   (2273, ⟨0, 2, [], []⟩),
   (2593, ⟨0, 2, [], []⟩),
   (2657, ⟨0, 2, [], []⟩),
   (30241, ⟨0, 2, [], [(10303, 27)]⟩),
   (40993, ⟨0, 1, [], [(6577, 2)]⟩),
   (384481, ⟨0, 2, [], [(17293, 28)]⟩),
   (39449441, ⟨1, 3, [(2, [140521])], [(79, 76)]⟩),
   (917087137, ⟨0, 3, [], [(31, 79)]⟩),
   (3276517921, ⟨0, 2, [], [(239, 63)]⟩)],
  [],
  [(163, ⟨108, 12, [(6, [18871143464293]), (10, [579189657172292026411])], []⟩),
   (227, ⟨75, 9, [(2, [709]), (4, [2666986681]), (6, [4999]), (8, [709])], []⟩),
   (419, ⟨1, 13, [(4, [996625831]), (6, [7603, 713406215047]), (12, [11987])], [(571, 35)]⟩),
   (547, ⟨0, 8, [(4, [208097431])], [(293, 10)]⟩),
   (739, ⟨0, 5, [(4, [160479461])], []⟩),
   (1123, ⟨0, 3, [], []⟩),
   (1187, ⟨0, 3, [], []⟩),
   (1571, ⟨0, 2, [], []⟩),
   (1699, ⟨0, 3, [], [(1301, 4)]⟩),
   (2083, ⟨1, 7, [(6, [20399])], [(449, 53)]⟩),
   (2339, ⟨0, 2, [], []⟩),
   (2467, ⟨0, 2, [], []⟩),
   (2531, ⟨0, 2, [], [(673, 10)]⟩),
   (2659, ⟨0, 2, [], []⟩),
   (5347, ⟨1, 5, [(4, [8094696913861])], [(479, 49)]⟩),
   (32099, ⟨0, 2, [], [(167, 15)]⟩),
   (1084451, ⟨0, 2, [], [(6577, 27)]⟩),
   (20241187, ⟨0, 3, [], [(97, 66)]⟩),
   (39577763, ⟨0, 2, [], [(347, 41)]⟩),
   (47691619, ⟨0, 3, [], [(23, 62)]⟩),
   (52379047267, ⟨0, 2, [], [(61, 36)]⟩),
   (465900166691, ⟨0, 1, [], [(179, 30)]⟩),
   (555085255645420259, ⟨0, 1, [], [(113, 55)]⟩),
   (837197335075000483, ⟨0, 1, [], [(97, 40)]⟩)],
  [],
  [(37, ⟨782, 17, [(6, [37140797]), (10, [1855860368209]), (12, [6765811783780036261]), (16, [613])], []⟩),
   (101, ⟨226, 14, [(2, [10303]), (6, [15100497917]), (8, [10303]), (10, [2585122674619]), (12, [60919])], []⟩),
   (229, ⟨45, 12, [(6, [215227848907]), (10, [398341412240537151131351])], []⟩),
   (293, ⟨1, 14, [(2, [86143]), (4, [17911]), (6, [6718489]), (8, [86143]), (10, [210988204328838971959]), (12, [547])], []⟩),
   (421, ⟨0, 9, [], []⟩),
   (613, ⟨0, 7, [(4, [20161]), (6, [312410911])], [(37, 5)]⟩),
   (677, ⟨0, 8, [(2, [459007]), (4, [193811]), (6, [2848386899])], [(263, 24)]⟩),
   (997, ⟨0, 4, [], []⟩),
   (1061, ⟨0, 3, [], []⟩),
   (1381, ⟨0, 3, [], []⟩),
   (1637, ⟨0, 2, [], []⟩),
   (2213, ⟨0, 2, [], []⟩),
   (2341, ⟨0, 2, [], [(809, 1)]⟩),
   (8933, ⟨0, 1, [], [(359, 4)]⟩),
   (13093, ⟨0, 2, [], [(1289, 21)]⟩),
   (19301, ⟨0, 5, [], [(167, 59)]⟩),
   (160479461, ⟨0, 1, [], [(739, 5)]⟩),
   (351837221, ⟨0, 2, [], [(709, 38)]⟩),
   (11488911589, ⟨0, 1, [], [(233, 31)]⟩),
   (12936304421, ⟨0, 2, [], [(337, 61)]⟩),
   (18871143464293, ⟨0, 1, [], [(163, 44)]⟩),
   (6765811783780036261, ⟨0, 1, [], [(37, 26)]⟩),
   (52656294468230255461, ⟨0, 1, [], [(5107, 15)]⟩)],
  [],
  [(103, ⟨230, 12, [(6, [585604027]), (10, [27457])], []⟩),
   (167, ⟨103, 12, [(2, [28057]), (4, [19301]), (6, [31130721917]), (8, [28057]), (10, [32099])], []⟩),
   (359, ⟨0, 11, [(4, [16656709681]), (6, [1303, 4019]), (10, [8933])], []⟩),
   (487, ⟨0, 9, [(6, [156941])], [(719, 15)]⟩),
   (743, ⟨0, 5, [(2, [552793]), (4, [3021473501])], []⟩),
   (1063, ⟨0, 4, [], [(719, 10)]⟩),
   (1319, ⟨1, 3, [(2, [22039])], []⟩),
   (1447, ⟨0, 3, [], []⟩),
   (1511, ⟨0, 2, [], []⟩),
   (1831, ⟨0, 2, [], []⟩),
   (2087, ⟨0, 2, [], []⟩),
   (2663, ⟨0, 2, [], []⟩),
   (5479, ⟨0, 4, [], [(79, 38)]⟩),
   (9511, ⟨0, 1, [], [(569, 4)]⟩),
   (1395943, ⟨0, 1, [], [(1181, 6)]⟩),
   (1886503, ⟨0, 1, [], [(1373, 2)]⟩),
   (996625831, ⟨0, 3, [], [(419, 76)]⟩),
   (1940350890330343, ⟨0, 1, [], [(353, 39)]⟩),
   (47834644354838156839, ⟨0, 1, [], [(127, 14)]⟩)],
  [],
  [(41, ⟨699, 16, [(2, [1723]), (6, [113229229]), (8, [1723]), (10, [132947]), (12, [110969])], []⟩),
   (233, ⟨59, 10, [(4, [95483851]), (6, [11488911589])], []⟩),
   (617, ⟨1, 6, [(2, [3931]), (4, [145159381141])], []⟩),
   (809, ⟨0, 5, [(4, [2341])], []⟩),
   (937, ⟨1, 4, [], [(1259, 6)]⟩),
   (1129, ⟨0, 3, [], []⟩),
   (1193, ⟨1, 3, [(2, [1424443])], []⟩),
   (1321, ⟨0, 3, [], []⟩),
   (2089, ⟨0, 2, [], []⟩),
   (2153, ⟨0, 2, [], []⟩),
   (2281, ⟨0, 2, [], []⟩),
   (2473, ⟨0, 2, [], []⟩),
   (2729, ⟨0, 2, [], []⟩),
   (2857, ⟨0, 3, [], [(139, 18)]⟩),
   (15401, ⟨0, 1, [], [(131, 6)]⟩),
   (140521, ⟨0, 2, [], [(39449441, 25)]⟩),
   (3500201, ⟨0, 5, [], [(43, 98)]⟩),
   (87683177, ⟨1, 2, [], [(139, 53)]⟩),
   (201261481, ⟨0, 2, [], [(691, 38)]⟩),
   (73467869634582697, ⟨0, 1, [], [(647, 26)]⟩)],
  [],
  [(43, ⟨628, 22, [(4, [3500201]), (10, [6038099]), (12, [40911050578149780601]), (16, [647]), (18, [4219])], []⟩),
   (107, ⟨218, 12, [(4, [627091]), (6, [1214826131]), (10, [1635665747])], []⟩),
   (491, ⟨0, 8, [(2, [6529])], []⟩),
   (619, ⟨0, 6, [], []⟩),
   (683, ⟨0, 5, [(4, [189340631])], []⟩),
   (811, ⟨0, 6, [], [(941, 14)]⟩),
   (1259, ⟨0, 4, [(2, [1693, 937])], [(113, 14)]⟩),
   (1451, ⟨0, 3, [], []⟩),
   (1579, ⟨0, 2, [], []⟩),
   (2027, ⟨0, 2, [], []⟩),
   (2347, ⟨0, 2, [], []⟩),
   (2411, ⟨0, 2, [], []⟩),
   (2539, ⟨0, 2, [], []⟩),
   (2731, ⟨0, 2, [], []⟩),
   (4651, ⟨0, 2, [], [(30103, 16)]⟩),
   (6763, ⟨0, 1, [], [(569, 1)]⟩),
   (7211, ⟨0, 7, [], [(263, 73)]⟩),
   (55147, ⟨0, 1, [], [(1307, 4)]⟩),
   (579883, ⟨0, 2, [], [(761, 23)]⟩),
   (46574123, ⟨0, 1, [], [(541, 4)]⟩),
   (150332843, ⟨0, 3, [(2, [127473943])], [(31, 59)]⟩),
   (13739597803, ⟨0, 1, [], [(317, 33)]⟩),
   (47690229611, ⟨0, 1, [], [(2129, 6)]⟩),
   (805243954219, ⟨0, 1, [], [(59, 15)]⟩),
   (4242586390571, ⟨0, 1, [], [(61, 10)]⟩),
   (32528030679467, ⟨0, 1, [], [(313, 33)]⟩),
   (579189657172292026411, ⟨0, 1, [], [(163, 15)]⟩)],
  [],
  [(109, ⟨212, 12, [(4, [24061]), (6, [53306107]), (10, [9967])], []⟩),
   (173, ⟨96, 12, [(2, [30103]), (4, [9431]), (6, [8576317]), (8, [30103]), (10, [1050148826719336195721])], []⟩),
   (557, ⟨1, 7, [(4, [96427561501]), (6, [695733826235449])], []⟩),
   (877, ⟨0, 4, [], []⟩),
   (941, ⟨0, 4, [(2, [811])], []⟩),
   (1069, ⟨0, 3, [], []⟩),
   (1453, ⟨0, 4, [], [(131, 20)]⟩),
   (1709, ⟨1, 2, [], [(223, 3)]⟩),
   (1901, ⟨0, 2, [], []⟩),
   (2029, ⟨0, 2, [], []⟩),
   (2221, ⟨0, 2, [], []⟩),
   (2477, ⟨0, 2, [], []⟩),
   (2861, ⟨1, 6, [(2, [430957])], [(149, 58)]⟩),
   (4013, ⟨0, 2, [], [(53, 11)]⟩),
   (5741, ⟨0, 2, [], [(457, 17)]⟩),
   (430957, ⟨0, 3, [], [(2861, 46)]⟩),
   (56277101, ⟨0, 1, [], [(593, 17)]⟩),
   (113229229, ⟨0, 3, [], [(41, 54)]⟩),
   (217869037, ⟨0, 2, [], [(443, 31)]⟩),
   (5908670381, ⟨0, 2, [], [(277, 49)]⟩),
   (19408913261, ⟨0, 2, [], [(373, 51)]⟩),
   (126867415853933, ⟨0, 1, [], [(67, 36)]⟩),
   (20504128695797293, ⟨0, 1, [], [(523, 7)]⟩),
   (54865148032607481054509, ⟨0, 1, [], [(257, 28)]⟩)],
  [],
  [(47, ⟨672, 2, [], []⟩),
   (239, ⟨39, 12, [(2, [3019]), (4, [3276517921]), (8, [3019]), (10, [26550464126812634441687])], []⟩),
   (367, ⟨1, 12, [(6, [233437]), (10, [1783])], [(83, 16)]⟩),
   (431, ⟨1, 9, [(6, [238267, 1009])], []⟩),
   (751, ⟨0, 6, [], [(569, 15)]⟩),
   (1327, ⟨0, 4, [], [(257, 12)]⟩),
   (1583, ⟨0, 2, [], []⟩),
   (2287, ⟨0, 2, [], []⟩),
   (2351, ⟨0, 2, [], []⟩),
   (2543, ⟨0, 2, [], []⟩),
   (2671, ⟨0, 2, [], []⟩),
   (9391, ⟨0, 2, [], [(983, 12)]⟩),
   (9967, ⟨0, 2, [], [(109, 14)]⟩),
   (11503, ⟨0, 4, [], [(467, 50)]⟩),
   (20399, ⟨0, 1, [], [(2083, 2)]⟩),
   (153436090543, ⟨0, 1, [], [(73, 37)]⟩),
   (5369774066233711, ⟨0, 1, [], [(1987, 13)]⟩)],
  [],
  [(113, ⟨160, 18, [(10, [555085255645420259]), (12, [802198966531]), (16, [1259])], []⟩),
   (241, ⟨38, 12, [(6, [63113, 3117376319]), (10, [13625956967612438879])], []⟩),
   (433, ⟨0, 9, [(6, [1706822489])], []⟩),
   (881, ⟨1, 4, [(2, [40897])], []⟩),
   (1009, ⟨0, 4, [], [(431, 8)]⟩),
   (1201, ⟨0, 3, [], []⟩),
   (1777, ⟨0, 2, [], []⟩),
   (2161, ⟨0, 5, [], [(593, 35)]⟩),
   (2417, ⟨0, 2, [], []⟩),
   (2609, ⟨0, 2, [], []⟩),
   (2801, ⟨0, 2, [], [(509, 8)]⟩),
   (6449, ⟨0, 3, [], [(139, 28)]⟩),
   (6577, ⟨1, 7, [(4, [1084451]), (6, [40993])], [(353, 73)]⟩),
   (830833, ⟨0, 5, [], [(911, 79)]⟩),
   (52274161, ⟨0, 2, [], [(463, 33)]⟩),
   (4802611441, ⟨0, 3, [], [(263, 89)]⟩),
   (16656709681, ⟨0, 2, [], [(359, 55)]⟩),
   (875296605041, ⟨0, 1, [], [(967, 2)]⟩)],
  [],
  [(179, ⟨103, 10, [(6, [465900166691])], []⟩),
   (307, ⟨29, 10, [(4, [1051]), (6, [1274564409623])], [(17, 8)]⟩),
   (499, ⟨0, 8, [(6, [13567])], []⟩),
   (563, ⟨1, 7, [(2, [10243]), (4, [100648118041]), (6, [13598393089])], []⟩),
   (691, ⟨0, 10, [(6, [201261481])], [(89, 48)]⟩),
   (883, ⟨0, 4, [], []⟩),
   (947, ⟨0, 4, [], []⟩),
   (1459, ⟨0, 3, [], []⟩),
   (1523, ⟨0, 2, [], []⟩),
   (1907, ⟨0, 2, [], []⟩),
   (2099, ⟨0, 2, [], []⟩),
   (4019, ⟨0, 2, [], [(359, 16)]⟩),
   (5107, ⟨1, 8, [(6, [52656294468230255461])], [(311, 83)]⟩),
   (7603, ⟨0, 4, [], [(419, 47)]⟩),
   (4534771, ⟨0, 2, [], [(2129, 28)]⟩),
   (160174771, ⟨0, 3, [], [(257, 60)]⟩),
   (9619414659135667, ⟨0, 1, [], [(461, 16)]⟩)],
  [],
  [(53, ⟨502, 18, [(6, [778986167]), (10, [178250690949465223]), (16, [4013])], []⟩),
   (181, ⟨86, 12, [(6, [4338835663]), (10, [52198426022458982993])], []⟩),
   (373, ⟨1, 10, [(4, [19408913261]), (6, [93115265278967])], []⟩),
   (757, ⟨0, 7, [], [(59, 21)]⟩),
   (821, ⟨0, 4, [], []⟩),
   (1013, ⟨1, 4, [(2, [14071])], []⟩),
   (1973, ⟨0, 2, [], []⟩),
   (2293, ⟨0, 2, [], []⟩),
   (2357, ⟨0, 2, [], []⟩),
   (2549, ⟨0, 2, [], []⟩),
   (2677, ⟨0, 2, [], []⟩),
   (2741, ⟨0, 2, [], []⟩),
   (62060021, ⟨0, 2, [], [(19, 38)]⟩),
   (133338869, ⟨0, 2, [], [(19, 29)]⟩),
   (1205476469, ⟨0, 1, [], [(157, 4)]⟩),
   (41284013010997, ⟨0, 2, [], [(571, 72)]⟩)],
  [],
  [(311, ⟨3, 12, [(2, [5107]), (6, [19853, 232096537]), (8, [5107]), (10, [369211100186859029135807])], []⟩),
   (439, ⟨1, 9, [(4, [37226181521]), (6, [14255627])], []⟩),
   (503, ⟨1, 7, [(4, [64141071121]), (6, [127037])], []⟩),
   (631, ⟨1, 10, [], [(269, 7), (587, 36)]⟩),
   (823, ⟨0, 4, [], []⟩),
   (887, ⟨0, 4, [], []⟩),
   (1399, ⟨0, 3, [], []⟩),
   (1783, ⟨0, 4, [], [(367, 17)]⟩),
   (1847, ⟨0, 2, [], []⟩),
   (2039, ⟨0, 2, [], []⟩),
   (2423, ⟨0, 2, [], []⟩),
   (2551, ⟨0, 2, [], []⟩),
   (14071, ⟨0, 1, [], [(1013, 11)]⟩),
   (17911, ⟨0, 6, [], [(293, 76)]⟩),
   (60919, ⟨0, 1, [], [(101, 10)]⟩),
   (778986167, ⟨0, 3, [(2, [606819449156338057])], [(53, 69)]⟩),
   (4748492087, ⟨0, 1, [], [(29, 29)]⟩),
   (93115265278967, ⟨0, 1, [], [(373, 34)]⟩),
   (210988204328838971959, ⟨0, 1, [], [(293, 27)]⟩)],
  [],
  [(313, ⟨19, 10, [(6, [32528030679467])], []⟩),
   (569, ⟨1, 6, [(4, [751, 9511])], []⟩),
   (761, ⟨0, 5, [(2, [579883])], []⟩),
   (953, ⟨0, 4, [(2, [5023])], []⟩),
   (1657, ⟨0, 2, [], []⟩),
   (1721, ⟨0, 2, [], []⟩),
   (1913, ⟨0, 2, [], []⟩),
   (2297, ⟨0, 2, [], []⟩),
   (2617, ⟨0, 2, [], []⟩),
   (5113, ⟨0, 6, [], [(71, 61)]⟩),
   (70841, ⟨1, 2, [], [(19, 32)]⟩),
   (110969, ⟨0, 2, [], [(41, 21)]⟩),
   (461561, ⟨0, 1, [], [(73, 12)]⟩),
   (704761, ⟨0, 1, [], [(839, 18)]⟩),
   (2666986681, ⟨0, 2, [], [(227, 34)]⟩),
   (15595887414521, ⟨0, 1, [], [(1987, 35)]⟩),
   (18944890940537, ⟨0, 1, [], [(29, 39)]⟩),
   (695733826235449, ⟨0, 1, [], [(557, 2)]⟩),
   (40911050578149780601, ⟨0, 1, [], [(43, 54)]⟩)],
  [],
  [(59, ⟨469, 13, [(2, [3541]), (6, [757, 4691]), (8, [3541]), (10, [805243954219]), (12, [1809873235795386729241])], []⟩),
   (251, ⟨47, 10, [(2, [1471]), (6, [251059142817757]), (8, [1471])], []⟩),
   (379, ⟨0, 10, [], []⟩),
   (443, ⟨0, 10, [(6, [217869037])], [(67, 12)]⟩),
   (571, ⟨1, 14, [(6, [41284013010997]), (10, [419]), (12, [4603])], [(31, 20), (461, 51)]⟩),
   (827, ⟨1, 4, [(2, [684757])], []⟩),
   (1019, ⟨0, 4, [], []⟩),
   (1531, ⟨0, 2, [], []⟩),
   (1723, ⟨1, 9, [(4, [6101])], [(41, 75)]⟩),
   (1787, ⟨0, 2, [], []⟩),
   (1979, ⟨0, 2, [], []⟩),
   (2683, ⟨0, 2, [], []⟩),
   (4091, ⟨0, 3, [], [(86143, 27)]⟩),
   (4219, ⟨0, 3, [], [(43, 22)]⟩),
   (4603, ⟨0, 2, [], [(571, 17)]⟩),
   (27259, ⟨0, 2, [], [(193, 15)]⟩),
   (38971, ⟨0, 2, [], [(2003, 15)]⟩),
   (238267, ⟨0, 1, [], [(431, 13)]⟩),
   (1424443, ⟨0, 1, [], [(1193, 6)]⟩),
   (53306107, ⟨0, 2, [], [(109, 41)]⟩),
   (585604027, ⟨0, 2, [], [(103, 40)]⟩),
   (7960598843, ⟨0, 2, [], [(151, 43)]⟩),
   (2585122674619, ⟨0, 1, [], [(101, 24)]⟩)],
  [],
  [(61, ⟨454, 12, [(6, [52379047267]), (10, [4242586390571, 859])], []⟩),
   (317, ⟨18, 10, [(6, [13739597803])], []⟩),
   (509, ⟨1, 7, [(2, [6037]), (6, [2801])], []⟩),
   (701, ⟨1, 9, [(2, [492103]), (8, [492103])], [(19, 23), (89, 13)]⟩),
   (829, ⟨0, 4, [], []⟩),
   (1021, ⟨0, 4, [], []⟩),
   (1213, ⟨0, 3, [], []⟩),
   (1277, ⟨0, 3, [], []⟩),
   (1597, ⟨0, 2, [], []⟩),
   (1789, ⟨0, 2, [], []⟩),
   (2237, ⟨0, 2, [], []⟩),
   (2557, ⟨0, 2, [], []⟩),
   (2621, ⟨0, 2, [], []⟩),
   (2749, ⟨0, 2, [], []⟩),
   (24061, ⟨0, 4, [], [(109, 54)]⟩),
   (127037, ⟨0, 1, [], [(503, 9)]⟩),
   (732541, ⟨0, 4, [], [(29, 68)]⟩),
   (2037757, ⟨0, 1, [], [(1427, 1)]⟩),
   (3706621, ⟨0, 3, [], [(353, 56)]⟩),
   (8576317, ⟨0, 2, [], [(173, 45)]⟩),
   (37140797, ⟨0, 3, [(2, [1609])], [(37, 57)]⟩),
   (15100497917, ⟨0, 2, [], [(101, 50)]⟩),
   (31130721917, ⟨0, 2, [], [(167, 44)]⟩)],
  [],
  [(127, ⟨168, 12, [(4, [262209281]), (10, [47834644354838156839])], []⟩),
   (191, ⟨92, 10, [(6, [10627])], []⟩),
   (383, ⟨1, 10, [(2, [147073]), (6, [24918639887359]), (8, [147073])], []⟩),
   (1087, ⟨1, 12, [(6, [1651113709150307137]), (10, [381890583129299203178561])], [(257, 92)]⟩),
   (1151, ⟨1, 3, [(2, [3673])], []⟩),
   (1279, ⟨0, 3, [], []⟩),
   (1471, ⟨0, 9, [], [(251, 64)]⟩),
   (1663, ⟨0, 2, [], []⟩),
   (2111, ⟨0, 2, [], []⟩),
   (2239, ⟨0, 2, [], []⟩),
   (2687, ⟨0, 2, [], []⟩),
   (5503, ⟨0, 2, [], [(929, 14)]⟩),
   (10303, ⟨1, 6, [(4, [30241])], [(101, 77)]⟩),
   (13567, ⟨0, 1, [], [(499, 10)]⟩),
   (86143, ⟨0, 6, [(4, [4091])], [(293, 92)]⟩),
   (459007, ⟨0, 3, [], [(677, 53)]⟩),
   (5064511, ⟨0, 3, [], [(283, 65)]⟩),
   (46753151, ⟨0, 3, [], [(347, 58)]⟩),
   (3117376319, ⟨0, 1, [], [(241, 16)]⟩),
   (502628805631, ⟨0, 2, [], [(89, 48)]⟩),
   (18145704541823, ⟨0, 1, [], [(151, 14)]⟩),
   (24918639887359, ⟨0, 1, [], [(383, 31)]⟩),
   (369211100186859029135807, ⟨0, 1, [], [(311, 17)]⟩)]]

def known := lucasRows.map LucasRow.prime

lemma checked_primes : chainOK [2] lucasRows = true := by decide +kernel

lemma known_prime : ∀ q ∈ known, Nat.Prime q :=
  chain_sound lucasRows [2] (by intro p hp; simpa using (List.mem_singleton.mp hp ▸ Nat.prime_two : p.Prime))
    checked_primes

lemma coverage : (List.range 2777).all (smallOK table 15015) = true := by decide +kernel

lemma checked_rows : (keys table).all (rowOK table known 15015 22000 84) = true := by decide +kernel

lemma checked_budget : ((keys table).map (weight table)).sum = 16831 := by decide +kernel

lemma final_inequality : (2:ℕ)^(16831+84)*10^1500 < 2^22000 := by
  rw [show 16831+84=16915 by decide, ← binpow 16915 (2:ℕ), ← binpow 1500 (10:ℕ), ← binpow 22000 (2:ℕ)]
  decide

theorem five_prime_divisor {n : ℕ} (ho : Odd n) (hn : n.Perfect) (hs : n ≤ 10^1500) :
    ¬ n.Coprime 15015 := by
  apply cover_bound known_prime (by decide : Nat.Coprime 2 15015) (by decide : 2 ≤ 2777)
    _ coverage checked_rows checked_budget final_inequality ho hn hs
  · rw [← binpow 22000 (2777 : ℕ), ← binpow 22000 (2777-1 : ℕ)]
    decide

end OddPerfectFive

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1.H3 :=
  fun _ ho hn hs => OddPerfectFive.five_prime_divisor ho hn hs
