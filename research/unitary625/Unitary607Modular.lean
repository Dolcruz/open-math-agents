import Mathlib.Data.ZMod.Basic

namespace Unitary607Modular

def power (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k+1, e =>
    let r := power m a k (e/2)
    (r*r*(if e%2=0 then 1 else a)) % m

theorem power_correct (m a k e : ℕ) (he : e < 2^k) :
    (power m a k e : ZMod m) = (a : ZMod m)^e := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [power,h]
  | succ k ih =>
    have half : e/2 < 2^k := by rw [pow_succ] at he; omega
    have tail := ih (e/2) half
    by_cases parity : e%2 = 0
    · have de : e/2*2=e := by omega
      simp only [power, parity, if_true, mul_one, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, de]
    · have de : e/2*2+1=e := by omega
      simp only [power, parity, if_false, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, ← pow_succ, de]

theorem power_cert {m a k e v : ℕ} (hk : e < 2^k) (hv : power m a k e = v) :
    (a : ZMod m)^e = (v : ZMod m) := by
  rw [← power_correct m a k e hk, hv]

end Unitary607Modular
