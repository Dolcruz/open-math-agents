import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic

/-! Cancellation of factors forced by an odd multiple in the binary exponent. -/

namespace UnitaryElevenOddSeeds

theorem odd_index_factor {a d : ℕ} (h : a % (2*d) = d) : 2^d+1 ∣ 2^a+1 := by
  let k := a / (2*d)
  have e : a = d*(2*k+1) := by
    calc
      a = a % (2*d) + (2*d)*k := (Nat.mod_add_div a (2*d)).symm
      _ = _ := by rw [h]; ring
  rw [e, pow_mul]
  simpa only [one_pow] using (Odd.nat_add_dvd_pow_add_pow ((2:ℕ)^d) 1 (n:=2*k+1) ⟨k,rfl⟩)

theorem cancellation {a X Y B C T : ℕ} (hBC : 0 < B*C)
    (hd : B*C ∣ 2^a+1) (H : (2^a+1)*8192*X = 2^(a+1)*(B*T)*(C*Y)) :
    X ∣ 2^(a+1)*T*Y := by
  obtain ⟨k,hk⟩ := hd
  have eq : (B*C)*(k*8192*X) = (B*C)*(2^(a+1)*T*Y) := by
    calc
      _ = ((B*C)*k)*8192*X := by ring
      _ = 2^(a+1)*(B*T)*(C*Y) := by rw [← hk, H]
      _ = _ := by ring
  have short := Nat.eq_of_mul_eq_mul_left hBC eq
  exact ⟨k*8192, by rw [← short]; ring⟩

theorem three_seeds {a : ℕ} :
    (a % 18 = 9 → 27*19 ∣ 2^a+1) ∧
    (a % 22 = 11 → 3*683 ∣ 2^a+1) ∧
    (a % 26 = 13 → 3*2731 ∣ 2^a+1) :=
  ⟨fun h => odd_index_factor (d:=9) h, fun h => odd_index_factor (d:=11) h,
   fun h => odd_index_factor (d:=13) h⟩

/-- A completed prefix in the normalized balance must have deficit exactly one. -/
theorem terminal_deficit {a k L : ℕ} (ha : 0 < a) (hL : Odd L)
    (balance : 2^k * (2^a+1) = L * 2^a) : k = a ∧ L = 2^k+1 := by
  have evenA : 2 ∣ (2:ℕ)^a := dvd_pow_self _ ha.ne'
  have oddA : ¬2 ∣ (2:ℕ)^a+1 := by omega
  have oddL : ¬2 ∣ L := by obtain ⟨u, hu⟩ := hL; omega
  have exp : ∀ s : ℕ, ((2:ℕ)^s).factorization 2 = s := by
    intro s
    simp [Nat.factorization_pow, Nat.Prime.factorization_self Nat.prime_two]
  have val := congrArg (fun x : ℕ => x.factorization 2) balance
  change (2^k * (2^a+1)).factorization 2 = (L * 2^a).factorization 2 at val
  rw [Nat.factorization_mul (by positivity) (by omega),
    Nat.factorization_mul (by omega) (by positivity)] at val
  have eq : k = a := by
    simpa [exp, Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd oddA,
      Nat.factorization_eq_zero_of_not_dvd oddL] using val
  subst a
  rw [mul_comm L] at balance
  exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left (by positivity) balance).symm⟩

end UnitaryElevenOddSeeds
