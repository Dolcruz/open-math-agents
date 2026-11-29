import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R4.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R4.H2.R1
-- Credit: @Dolcruz

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R1.H1 := by
  intro c a S hc ha hp b u heq hval
  have h2dvd : 2 ∣ b := by
    refine dvd_mul_of_dvd_left ?_ c
    have hpow : 2 ^ 1 ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
    simpa using hpow
  have hp_odd : ∀ p ∈ S, p ≠ 2 := by
    intro p hpS h2
    subst h2
    exact (hp 2 hpS).2 h2dvd
  refine ⟨?_, ?_⟩
  · have hsum_ge : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
      calc S.card = ∑ _p ∈ S, 1 := by simp
        _ ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
          refine Finset.sum_le_sum fun p hpS => ?_
          have hpr : p.Prime := (hp p hpS).1
          have hne2 : p ≠ 2 := hp_odd p hpS
          have hodd : Odd p := hpr.odd_of_ne_two hne2
          have heven : 2 ∣ 1 + p := by
            rcases hodd with ⟨k, rfl⟩
            exact ⟨k + 1, by ring⟩
          exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp heven
    omega
  · intro p hpS
    have hpr : p.Prime := (hp p hpS).1
    have hne2 : p ≠ 2 := hp_odd p hpS
    have hdvd_rhs : p ∣ (2 * b) * (∏ r ∈ S, r) :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpS) (2 * b)
    have hdvd_lhs : p ∣ u * (∏ q ∈ S, (1 + q)) := heq ▸ hdvd_rhs
    rcases hpr.dvd_mul.mp hdvd_lhs with hpu | hpprod
    · exact Or.inl hpu
    · right
      rw [Prime.dvd_finsetProd_iff hpr.prime] at hpprod
      rcases hpprod with ⟨q, hqS, hpq⟩
      have hne : q ≠ p := by
        intro hqp
        rw [hqp] at hpq
        have h1 : p ∣ 1 := (Nat.dvd_add_left (dvd_refl p)).mp hpq
        exact hpr.not_dvd_one h1
      refine ⟨q, hqS, hne, ?_⟩
      have hcop : p.Coprime (2 ^ (1 + q).factorization 2) :=
        ((Nat.coprime_primes hpr Nat.prime_two).mpr hne2).pow_right _
      have hsplit : 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q :=
        Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
      rw [← hsplit] at hpq
      exact hcop.dvd_of_dvd_mul_left hpq

