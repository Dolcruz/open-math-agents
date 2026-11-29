import OMAStatements.S_mse_3626667

theorem OMA.solution : type_of% @OMA.S_mse_3626667.main := by
  intro q k n i hq hqn hprod hdiv hk
  subst hk
  have hs : ArithmeticFunction.sigma 1 (q ^ 1) = q + 1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
    simp [Finset.sum_range_succ, add_comm]
  rw [hs] at hprod hdiv
  have hile : i ≤ q + 1 := Nat.le_of_dvd (by omega) hdiv
  have h1 : i * (q + 1) ≤ (q + 1) * (q + 1) := Nat.mul_le_mul_right _ hile
  have h2 : (q + 1) * (q + 1) ≤ n * n := Nat.mul_le_mul hqn hqn
  nlinarith
