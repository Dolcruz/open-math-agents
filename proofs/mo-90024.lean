import OMAStatements.S_mo_90024
import Mathlib

-- Disproof of mo-90024: no real analytic function on ℝ whose Taylor series at 0 has integer
-- coefficients can satisfy P(n) = p_n for all positive integers n.
-- Convergence at x = 1 forces the integer coefficients a_k → 0, hence a_k = 0 for all k ≥ N,
-- reducing P to an integer polynomial Q ∈ ℤ[X]. Then Q(1) = p_1 divides Q(1 + p_1) = p_{1 + p_1},
-- contradicting primality and strict monotonicity of n ↦ p_n.
-- Credit: @Dolcruz

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90024.main) := by
  rintro ⟨a, P, hsum, hprime⟩
  have h1 : HasSum (fun k : ℕ => (a k : ℝ)) (P 1) := by
    simpa using hsum 1
  have htend : Filter.Tendsto (fun k : ℕ => (a k : ℝ)) Filter.atTop (nhds 0) :=
    h1.summable.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  rcases htend (1 / 2) (by norm_num) with ⟨N, hN⟩
  have hzero : ∀ k : ℕ, N ≤ k → a k = 0 := by
    intro k hk
    have hlt : |(a k : ℝ)| < 1 / 2 := by
      simpa [Real.dist_eq] using hN k hk
    have hlt_abs : |(a k : ℝ)| < 1 := by linarith
    have hlt_int : |a k| < 1 := by exact_mod_cast hlt_abs
    exact Int.abs_lt_one_iff.mp hlt_int
  have hP_eq : ∀ x : ℝ, P x = ∑ k ∈ Finset.range N, (a k : ℝ) * x ^ k := by
    intro x
    have hfin : HasSum (fun k : ℕ => (a k : ℝ) * x ^ k)
        (∑ k ∈ Finset.range N, (a k : ℝ) * x ^ k) := by
      refine hasSum_sum_of_ne_finset_zero ?_
      intro k hk
      have hge : N ≤ k := by
        simpa [Finset.mem_range] using hk
      simp [hzero k hge]
    exact (hsum x).unique hfin
  let Q : ℤ → ℤ := fun m => ∑ k ∈ Finset.range N, a k * m ^ k
  have hQ : ∀ n : ℕ, Q ((n + 1 : ℕ) : ℤ) = (Nat.nth Nat.Prime n : ℤ) := by
    intro n
    have hreal : (Q ((n + 1 : ℕ) : ℤ) : ℝ) = (Nat.nth Nat.Prime n : ℝ) := by
      rw [← hprime n, hP_eq ((n + 1 : ℕ) : ℝ)]
      simp [Q]
    exact_mod_cast hreal
  let p : ℕ := Nat.nth Nat.Prime 0
  have hp : Nat.Prime p := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0
  have hp_pos : 0 < p := hp.pos
  have hp2 : Nat.Prime (Nat.nth Nat.Prime p) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime p
  have hlt_p : p < Nat.nth Nat.Prime p :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime hp_pos
  have hQ0 : Q 1 = (p : ℤ) := by
    simpa [p] using hQ 0
  have hQp : Q (1 + (p : ℤ)) = (Nat.nth Nat.Prime p : ℤ) := by
    have := hQ p
    simpa [add_comm] using this
  have hdvd_diff : (p : ℤ) ∣ Q (1 + (p : ℤ)) - Q 1 := by
    have hsub : Q (1 + (p : ℤ)) - Q 1 =
        ∑ k ∈ Finset.range N, a k * ((1 + (p : ℤ)) ^ k - 1 ^ k) := by
      simp only [Q, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hsub]
    refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ?_ (a k)
    have hmod : (1 + (p : ℤ)) ≡ 1 [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-1, by ring⟩
    have hpow := hmod.pow k
    rw [Int.modEq_iff_dvd] at hpow
    simpa [dvd_neg] using (dvd_neg.mpr hpow)
  have hdvd_Qp : (p : ℤ) ∣ Q (1 + (p : ℤ)) := by
    have h1 : (p : ℤ) ∣ Q 1 := by rw [hQ0]
    have hadd := dvd_add hdvd_diff h1
    simpa using hadd
  rw [hQp] at hdvd_Qp
  have hdvd_nat : p ∣ Nat.nth Nat.Prime p := by exact_mod_cast hdvd_Qp
  have heq : p = Nat.nth Nat.Prime p := (Nat.prime_dvd_prime_iff_eq hp hp2).mp hdvd_nat
  omega
