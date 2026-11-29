import OMAStatements.S_mse_1971626

theorem OMA.solution : type_of% @OMA.S_mse_1971626.main := by
  intro n hn hu
  by_contra h4
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | hodd
  · have hk2 : n = 2 * k := by omega
    have hkodd : Odd k := by
      rcases Nat.even_or_odd k with ⟨j, hj⟩ | h
      · exact absurd ⟨j, by omega⟩ h4
      · exact h
    have hcop : Nat.Coprime 2 k := Nat.coprime_two_left.mpr hkodd
    have htot : k.totient = n.totient := by
      rw [hk2, Nat.totient_mul hcop, Nat.totient_two, one_mul]
    have := hu k htot
    omega
  · have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
    have htot : (2 * n).totient = n.totient := by
      rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
    have := hu (2 * n) htot
    omega
