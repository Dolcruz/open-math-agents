import Mathlib

namespace Erdos396DyadicDilates

/-- Whether a cut carries is exactly the low bit of the doubled quotient. -/
theorem half_cut {n m : ℕ} (hm : 0 < m) :
    m ≤ 2*(n%m) ↔ (2*n/m)%2 = 1 := by
  have hr := Nat.mod_lt n hm
  have hq : 2*n/m = 2*(n/m) + (2*(n%m))/m := by
    calc
      2*n/m = (m*(2*(n/m)) + 2*(n%m))/m := by
        congr 1
        calc
          2*n = 2*(m*(n/m) + n%m) := by rw [Nat.div_add_mod]
          _ = _ := by ring
      _ = _ := Nat.mul_add_div hm _ _
  rw [hq]
  have hlt : 2*(n%m)/m < 2 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  have hge := Nat.le_div_iff_mul_le (x := 1) (y := 2*(n%m)) hm
  simp only [one_mul] at hge
  rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
  omega

/-- One dyadic cell of the phase records the cuts at all earlier doublings. -/
theorem cell_cut (n m e r : ℕ) (hm : 0 < m) (he : e < r) :
    m ≤ 2*((2^e*n)%m) ↔ ((2^r*n/m)/2^(r-(e+1)))%2=1 := by
  rw [half_cut hm, Nat.div_div_eq_div_mul]
  have hp : r = (r-(e+1))+(e+1) := by omega

  have heq : 2^r*n = 2^(r-(e+1))*(2*(2^e*n)) := by
    calc
      2^r*n = (2^(r-(e+1))*2^(e+1))*n := by rw [← pow_add, ← hp]
      _ = _ := by rw [pow_succ]; ring
  rw [heq, Nat.mul_comm m, Nat.mul_div_mul_left _ _ (by positivity)]

/-- One carrying prime-power cut suffices for the prime itself to divide B(n). -/
theorem prime_of_cut {p n j : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hc : p^j ≤ 2*(n % p^j)) : p ∣ n.centralBinom := by
  have hbound : p^j ≤ n+n := by have := Nat.mod_le n (p^j); omega
  have hlog := Nat.le_log_of_pow_le hp.one_lt hbound
  have one : 1 ≤ n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose hp (show n ≤ n+n by omega) (Nat.lt_succ_self _)]
    simp only [Nat.add_sub_cancel_left]
    apply Finset.card_pos.mpr
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, by omega⟩⟩
  simpa using (hp.pow_dvd_iff_le_factorization n.centralBinom_ne_zero).mpr one


-- Binary carry identity from the companion Erdos396WindowCapacity.lean.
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


theorem binary_dilate (n e : ℕ) (hn : 0<n) :
    (2^e*n).centralBinom.factorization 2 = (Nat.digits 2 n).sum := by
  rw [binary_supply, Nat.digits_base_pow_mul (by decide : 1<2) hn]
  simp

def base : ℕ := 2278585447323950534235359011015
def oddPrimes : List ℕ := [3,5,13,17,19,23,29,41,43,59,67,73,89,257,829,977,1361,
  1471,3541,18199,19087,65213,156511,260857]

def allCuts (p : ℕ) : Prop :=
  ∀ e : Fin 24, ∃ j : Fin 14, 0 < j.val ∧
    p^j.val ≤ 2*((2^e.val*base)%p^j.val)

private theorem checked_cuts : ∀ p ∈ oddPrimes, allCuts p := by
  simp only [oddPrimes, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  repeat' apply And.intro
  all_goals unfold allCuts
  all_goals decide +kernel

private theorem checked_primes : ∀ p ∈ oddPrimes, Nat.Prime p := by
  simp only [oddPrimes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  repeat' apply And.intro
  all_goals norm_num1

private theorem prod_parts {ps : List ℕ} {m : ℕ} (cop : ps.Pairwise Nat.Coprime)
    (each : ∀ p ∈ ps, p ∣ m) : ps.prod ∣ m := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons]
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp cop
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (each p (by simp)) (ih tail (by
      intro q hq; exact each q (by simp [hq])))
    exact (Nat.coprime_list_prod_right_iff).mpr first

/-- The same base works at exactly the first 24 doublings for the scaled pair. -/
theorem pair_iff (e : ℕ) :
    (2^e*base)*(2^e*(base-1)) ∣ (2^e*base).centralBinom ↔ e<24 := by
  have decomp : (2^e*base)*(2^e*(base-1)) = 2^(2*e+1)*oddPrimes.prod := by
    rw [pow_succ, Nat.mul_comm 2 e, pow_mul]
    have h : base*(base-1) = 2*oddPrimes.prod := by decide +kernel
    calc
      _ = (2^e)^2*(base*(base-1)) := by ring
      _ = _ := by rw [h]; ring
  rw [decomp]
  have supply : (2^e*base).centralBinom.factorization 2 = 47 := by
    rw [binary_dilate _ _ (by decide : 0<base)]
    decide +kernel
  constructor
  · intro h
    have d : 2^(2*e+1) ∣ (2^e*base).centralBinom := dvd_trans (dvd_mul_right _ _) h
    have hv := (Nat.prime_two.pow_dvd_iff_le_factorization
      (2^e*base).centralBinom_ne_zero).mp d
    omega
  · intro he
    have cop : Nat.Coprime 2 oddPrimes.prod := by decide +kernel
    apply (cop.pow_left _).mul_dvd_of_dvd_of_dvd
    · apply (Nat.prime_two.pow_dvd_iff_le_factorization (2^e*base).centralBinom_ne_zero).mpr
      omega
    · apply prod_parts (by decide +kernel : oddPrimes.Pairwise Nat.Coprime)
      intro p hp
      obtain ⟨j,hj,hcut⟩ := checked_cuts p hp ⟨e,he⟩
      exact prime_of_cut (checked_primes p hp) hj hcut

#print axioms half_cut
#print axioms cell_cut
#print axioms prime_of_cut
#print axioms binary_dilate
#print axioms pair_iff

end Erdos396DyadicDilates
