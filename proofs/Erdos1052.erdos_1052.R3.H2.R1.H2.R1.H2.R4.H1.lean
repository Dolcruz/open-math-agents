import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R4.H1`

From the unitary-divisor product identity `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`,
every unitary perfect number `n` with `5 ≤ n.primeFactors.card` must be even (otherwise `2 ^ 5 ∣ 2 * n`).
Factoring out the `p = 2` term gives
`(1 + 2 ^ a) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 ^ (a + 1) * ordCompl[2] n`,
where `a = padicValNat 2 n = n.factorization 2 ≥ 1`. Coprimality of `1 + 2 ^ a` and `2 ^ (a + 1)`
yields both `(1 + 2 ^ a) ∣ ordCompl[2] n` and
`2 ^ (a + 1) ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)`.
-/

open Finset
open scoped BigOperators

private lemma sum_unitary_divisors (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

private lemma unitary_prod_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hn : 0 < n := h.2
  have hprod_ne : ∀ T ⊆ n.primeFactors, (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
    fun T hT => Finset.prod_ne_zero_iff.2 fun _ hp =>
      pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero
  have hsum_eq : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [Finset.prod_one_add]
    symm
    refine Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro T hT
      rw [Finset.mem_powerset] at hT
      have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p) *
          (∏ p ∈ T, p ^ n.factorization p) = n := by
        rw [Finset.prod_sdiff hT]
        exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
      have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p := Nat.pos_of_ne_zero (hprod_ne T hT)
      have hdiv : n / (∏ p ∈ T, p ^ n.factorization p) =
          ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
        Nat.div_eq_of_eq_mul_left hd0 hn'.symm
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
      rw [hdiv]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      rw [Finset.mem_sdiff] at hq
      apply Nat.Coprime.pow
      rw [Nat.coprime_primes (Nat.mem_primeFactors.1 (hT hp)).1 (Nat.mem_primeFactors.1 hq.1).1]
      rintro rfl
      exact hq.2 hp
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Finset.mem_powerset]
      exact Nat.primeFactors_mono hd.1.1 hn.ne'
    · intro T hT
      rw [Finset.mem_powerset] at hT
      ext p
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hdvd, -⟩
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
        have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
        rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
        exact hq
      · intro hp
        have hpP := Nat.mem_primeFactors.1 (hT hp)
        have hpos : n.factorization p ≠ 0 :=
          (Nat.Prime.factorization_pos_of_dvd hpP.1 hpP.2.2 hpP.2.1).ne'
        refine ⟨hpP.1, dvd_trans (dvd_pow_self p hpos) (Finset.dvd_prod_of_mem _ hp), hprod_ne T hT⟩
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hd, -⟩, hc⟩ := hd
      have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
      conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp' := Nat.mem_primeFactors.1 hp
      have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
      have hz : (n / d).factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdiv
        have := Nat.dvd_gcd hp'.2.1 hdiv
        rw [Nat.Coprime.gcd_eq_one hc] at this
        exact hp'.1.not_dvd_one this
      have h2 : n.factorization p = d.factorization p := by
        conv_lhs => rw [hnd]
        rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
      rw [h2]
  rw [← hsum_eq, sum_unitary_divisors n hn, h.1]
  ring

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4.H1 := by
  intro n hn hc
  have hform := unitary_prod_formula n hn
  have hpos : 0 < n := hn.2
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra h2not
    have hpow2 : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      have h1 : (∏ _p ∈ n.primeFactors, (2 : ℕ)) ∣
          ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
        have hp_mem := Nat.mem_primeFactors.mp hp
        have hp_ne2 : p ≠ 2 := fun h => h2not (h ▸ hp)
        have hp_odd : Odd p := hp_mem.1.odd_of_ne_two hp_ne2
        have hpow_odd : Odd (p ^ n.factorization p) := hp_odd.pow
        rcases hpow_odd with ⟨m, hm⟩
        exact ⟨m + 1, by omega⟩
      simpa using h1
    rw [hform] at hpow2
    have h4 : 2 ^ 2 ∣ 2 * n := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2 ≤ n.primeFactors.card)) hpow2
    have h2n : 2 ∣ n := by
      rcases h4 with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    exact h2not (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hpos.ne'⟩)
  have hval_eq : padicValNat 2 n = n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
  have h2dvd : 2 ∣ n := (Nat.mem_primeFactors.mp h2mem).2.1
  have ha_pos : 1 ≤ padicValNat 2 n := by
    rw [hval_eq]
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hpos.ne' h2dvd
  have hsplit : (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← hform]
    exact Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
  have hdecomp : 2 * n = 2 ^ (n.factorization 2 + 1) * ordCompl[2] n := by
    have hord : 2 ^ n.factorization 2 * ordCompl[2] n = n := Nat.ordProj_mul_ordCompl_eq_self n 2
    calc 2 * n = 2 * (2 ^ n.factorization 2 * ordCompl[2] n) := congrArg (2 * ·) hord.symm
      _ = 2 ^ (n.factorization 2 + 1) * ordCompl[2] n := by rw [pow_succ']; ring
  rw [hdecomp] at hsplit
  have hodd_fac : Odd (1 + 2 ^ n.factorization 2) := by
    have h2div : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    rcases h2div with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 ^ (n.factorization 2 + 1)) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => by
      rcases hodd_fac with ⟨m, hm⟩
      rcases hd with ⟨k, hk⟩
      omega)).symm.pow_right _
  have hdvd_odd : (1 + 2 ^ n.factorization 2) ∣ ordCompl[2] n := by
    have h1 : (1 + 2 ^ n.factorization 2) ∣ 2 ^ (n.factorization 2 + 1) * ordCompl[2] n :=
      ⟨∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p), hsplit.symm⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hdvd_even : 2 ^ (n.factorization 2 + 1) ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    have h1 : 2 ^ (n.factorization 2 + 1) ∣
        (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
      ⟨ordCompl[2] n, hsplit⟩
    exact hcop.symm.dvd_of_dvd_mul_left h1
  rw [hval_eq]
  exact ⟨by rwa [← hval_eq], hdvd_odd, hdvd_even⟩
