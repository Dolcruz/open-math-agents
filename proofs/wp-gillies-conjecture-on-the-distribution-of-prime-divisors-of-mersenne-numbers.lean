import OMAStatements.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers

theorem OMA.solution : type_of% @OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers.main := by
  intro p q hp hpo hq hd
  have := Fact.mk hq
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have h2p : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
  have hq2 : q ≠ 2 := by
    rintro rfl
    unfold mersenne at hd
    omega
  have hpow : (2 : ZMod q) ^ p = 1 := by
    have h0 : ((mersenne p : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    unfold mersenne at h0
    rw [Nat.cast_sub h1] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hne1 : (2 : ZMod q) ≠ 1 := by
    intro h
    have h3 : (2 : ZMod q) - 1 = 0 := sub_eq_zero.mpr h
    norm_num at h3
  have hne0 : (2 : ZMod q) ≠ 0 := by
    intro h
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this
    exact hq2 this
  have := Fact.mk hp
  have hord : orderOf (2 : ZMod q) = p := orderOf_eq_prime hpow hne1
  have hferm : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne0
  have hpd : p ∣ q - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hferm
  have hodd : Odd q := hq.eq_two_or_odd'.resolve_left hq2
  have h2d : 2 ∣ q - 1 := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have hcop : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (hp.eq_two_or_odd'.resolve_left hpo)
  have hdvd : 2 * p ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h2d hpd
  refine ⟨hdvd, ?_⟩
  have hq1 : 0 < q - 1 := by have := hq.two_le; omega
  have := Nat.le_of_dvd hq1 hdvd
  omega
