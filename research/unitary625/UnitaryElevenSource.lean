import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

namespace UnitaryElevenSource

theorem negative_factor (n : ℕ) : n % 3 = 2 → ∃ p, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => intro h; omega
  | one => intro h; omega
  | prime p hp => exact fun h => ⟨p, hp, dvd_refl _, h⟩
  | mul a b ha hb =>
    intro h
    rw [Nat.mul_mod] at h
    have ha3 := Nat.mod_lt a (by decide : 0 < 3)
    have hb3 := Nat.mod_lt b (by decide : 0 < 3)
    have hor : a % 3 = 2 ∨ b % 3 = 2 := by
      by_contra! bad
      rcases (show a % 3 = 0 ∨ a % 3 = 1 by omega) with h0 | h0 <;>
        rcases (show b % 3 = 0 ∨ b % 3 = 1 by omega) with h1 | h1 <;>
        simp [h0,h1] at h
    rcases hor with h | h
    · obtain ⟨p,hp,hd,hm⟩ := ha h
      exact ⟨p,hp,dvd_mul_of_dvd_left hd _,hm⟩
    · obtain ⟨p,hp,hd,hm⟩ := hb h
      exact ⟨p,hp,dvd_mul_of_dvd_right hd _,hm⟩

private theorem incompatible {p k d : ℕ} (hp : 2 < p) (hd : Odd d)
    (ho : (2:ℕ)^(128*d) ≡ 1 [MOD p]) (h : p ∣ 2^(128*k)+1) : False := by
  have h1 : (2 : ZMod p)^(128*k) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr h
  have h2 : (2 : ZMod p)^(128*d) = 1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr ho
  have e : ((2 : ZMod p)^(128*k))^d = ((2 : ZMod p)^(128*d))^k := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [h1,h2,one_pow,hd.neg_one_pow] at e
  have hz : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -e
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp)
    ((ZMod.natCast_eq_zero_iff _ _).mp hz)

theorem binary_source {a : ℕ} (ha : 128 ∣ a) (hpos : 0 < a) :
    ∃ p, p.Prime ∧ p ∣ 2^a+1 ∧ p % 3 = 2 ∧ 11777 ≤ p := by
  obtain ⟨k,rfl⟩ := ha
  have e : (2:ℕ)^(128*k) ≡ 1 [MOD 3] := by
    simpa [pow_mul] using (show (2:ℕ)^128 ≡ 1 [MOD 3] by decide).pow k
  obtain ⟨p,hp,hd,hm⟩ := negative_factor _ (show (2^(128*k)+1) % 3 = 2 by
    rw [Nat.add_mod]; change (2^(128*k) % 3 + 1) % 3 = 2
    rw [show 2^(128*k) % 3 = 1 from e])
  have hodd : p ≠ 2 := by
    intro h
    subst p
    have hpow : 2 ∣ (2:ℕ)^(128*k) := dvd_pow_self _ (by omega)
    have := Nat.dvd_sub hd hpow
    simp at this
  have hd' : p ∣ (2^k)^(2^7)+1 := by simpa [← pow_mul,Nat.mul_comm] using hd
  obtain ⟨v,hv⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hodd hd'
  norm_num at hv
  refine ⟨p,hp,hd,hm,?_⟩
  by_contra! small
  obtain ⟨t, ht⟩ : ∃ t, v = 3*t+1 := ⟨v/3, by omega⟩
  have tv : t ≤ 14 := by omega
  subst v
  interval_cases t <;> norm_num at hv <;> subst p
  · exact incompatible (p := 257) (d := 1) (by decide) (by decide) (by decide) hd
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 5 ∣ 1025) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 11 ∣ 1793) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 13 ∣ 2561) (by decide) (by decide) hp
  · apply incompatible (p := 3329) (d := 13) (by decide) (by decide) _ hd
    rw [pow_mul]
    exact ((show (2:ℕ)^128 ≡ 3095 [MOD 3329] by decide).pow 13).trans (by decide)
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 17 ∣ 4097) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 5 ∣ 4865) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 43 ∣ 5633) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 37 ∣ 6401) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 67 ∣ 7169) (by decide) (by decide) hp
  · apply incompatible (p := 7937) (d := 31) (by decide) (by decide) _ hd
    rw [pow_mul]
    exact ((show (2:ℕ)^128 ≡ 1352 [MOD 7937] by decide).pow 31).trans (by decide)
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 5 ∣ 8705) (by decide) (by decide) hp
  · apply incompatible (p := 9473) (d := 37) (by decide) (by decide) _ hd
    rw [pow_mul]
    exact ((show (2:ℕ)^128 ≡ 266 [MOD 9473] by decide).pow 37).trans (by decide)
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 7 ∣ 10241) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 101 ∣ 11009) (by decide) (by decide) hp

end UnitaryElevenSource
