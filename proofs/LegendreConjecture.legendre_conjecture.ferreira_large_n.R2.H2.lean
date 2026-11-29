import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R2

/-! Proper prime powers between consecutive squares are separated by exponent. -/

namespace OMA.LegendrePrimePowerCount

lemma pow_gap_two (p k : ℕ) :
    p ^ (k + 2) + 2 * p ^ (k + 1) + 1 ≤ (p + 1) ^ (k + 2) := by
  induction k with
  | zero => simp only [zero_add, pow_one]; nlinarith
  | succ k ih =>
    have hmul := Nat.mul_le_mul_left p ih
    have hpos : 1 ≤ (p + 1) ^ (k + 2) := one_le_pow₀ (by omega)
    change p ^ (k + 2 + 1) + 2 * p ^ (k + 2) + 1 ≤ (p + 1) ^ (k + 2 + 1)
    have hpow : p ^ (k + 2) = p ^ (k + 1) * p := pow_succ p (k + 1)
    rw [pow_succ p (k + 2), pow_succ (p + 1) (k + 2)]
    nlinarith

lemma pow_square_interval_not_lt {n p q k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k)
    (hpl : n ^ 2 < p ^ k) (hqu : q ^ k < (n + 1) ^ 2) : ¬ p < q := by
  intro hpq
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + j = j + 2 by omega] at hpl hqu
  have hgap := pow_gap_two p j
  have hbase : (p + 1) ^ (j + 2) ≤ q ^ (j + 2) :=
    Nat.pow_le_pow_left (by omega) _
  have hpow : p ^ (j + 2) ≤ (p ^ (j + 1)) ^ 2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hn : n < p ^ (j + 1) :=
    (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (hpl.trans_le hpow)
  nlinarith

lemma prime_power_square_interval_unique {n p q k : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hpl : n ^ 2 < p ^ k) (hpu : p ^ k < (n + 1) ^ 2)
    (hql : n ^ 2 < q ^ k) (hqu : q ^ k < (n + 1) ^ 2) : p = q := by
  have hnpq := pow_square_interval_not_lt hp hk hpl hqu
  have hnqp := pow_square_interval_not_lt hq hk hql hpu
  omega

open Finset

theorem proper_prime_power_card_bound
    (spacing : ∀ {n p q k : ℕ}, 2 ≤ p → 2 ≤ q → 2 ≤ k →
      n ^ 2 < p ^ k → p ^ k < (n + 1) ^ 2 →
      n ^ 2 < q ^ k → q ^ k < (n + 1) ^ 2 → p = q)
    (n : ℕ) :
    (((Ioo (n ^ 2) ((n + 1) ^ 2)).filter
      (fun m => IsPrimePow m ∧ ¬m.Prime)).card) ≤
      Nat.log 2 ((n + 1) ^ 2) := by
  classical
  let S := (Ioo (n ^ 2) ((n + 1) ^ 2)).filter
    (fun m => IsPrimePow m ∧ ¬m.Prime)
  let L := Nat.log 2 ((n + 1) ^ 2)
  have repr : ∀ m : S, ∃ k : ℕ, 2 ≤ k ∧ k ≤ L ∧
      ∃ p : ℕ, p.Prime ∧ (m : ℕ) = p ^ k := by
    intro m
    obtain ⟨hmI, hpow, hnot⟩ := Finset.mem_filter.mp m.property
    obtain ⟨p, k, hp, hk, heq⟩ := (isPrimePow_nat_iff (m : ℕ)).mp hpow
    have hk2 : 2 ≤ k := by
      by_contra h
      have hk1 : k = 1 := by omega
      subst k
      simp only [pow_one] at heq
      exact hnot (heq ▸ hp)
    refine ⟨k, hk2, ?_, p, hp, heq.symm⟩
    apply Nat.le_log_of_pow_le (by decide)
    have hu := (Finset.mem_Ioo.mp hmI).2
    exact (Nat.pow_le_pow_left hp.two_le k).trans (heq ▸ hu.le)
  choose k hk hkL p hp heq using repr
  let f : S → Fin L := fun m => ⟨k m - 1, by
    have := hk m
    have := hkL m
    omega⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hval := congrArg Fin.val hab
    have hka := hk a
    have hkb := hk b
    have hkeq : k a = k b := by
      dsimp [f] at hval
      omega
    have ha := Finset.mem_Ioo.mp (Finset.mem_filter.mp a.property).1
    have hb := Finset.mem_Ioo.mp (Finset.mem_filter.mp b.property).1
    have hpeq : p a = p b := spacing (hp a).two_le (hp b).two_le hka
      (by simpa only [heq a] using ha.1)
      (by simpa only [heq a] using ha.2)
      (by simpa only [heq b, hkeq] using hb.1)
      (by simpa only [heq b, hkeq] using hb.2)
    apply Subtype.ext
    rw [heq a, heq b, hpeq, hkeq]
  have hcard := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe, Fintype.card_fin] using hcard

end OMA.LegendrePrimePowerCount

theorem OMA.solution :
    OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R2.H2 := by
  exact OMA.LegendrePrimePowerCount.proper_prime_power_card_bound
    OMA.LegendrePrimePowerCount.prime_power_square_interval_unique
