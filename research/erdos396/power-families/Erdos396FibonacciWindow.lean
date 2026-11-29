import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Tactic

namespace Erdos396FibonacciWindow
open Polynomial
open scoped goldenRatio

private theorem inner (x y : ℝ) (h : x*y=1) :
    (x+y+2)*(x+y+1)*(x+y)*(x+y-1)*(x+y-2) =
      (x^2-y^2)*(x^3-y^3) := by
  linear_combination (5*x^3+11*x^2*y+11*x*y^2-4*x+5*y^3-4*y)*h

private theorem outer (a b u v : ℝ) (h : a*b=1) :
    (a*u+b*v-(u+v))*(a*u+b*v+(u+v)) =
      (a-b)*(a*u^2-b*v^2) := by
  linear_combination ((u+v)^2)*h

/-- For m=k+1 the whole seven-term product is a product of four Fibonacci numbers. -/
theorem seven_row_identity (k : ℕ) :
    let m := k+1
    let s := (dickson 1 (1 : ℝ) m).eval 3
    (s+3)*(s+2)*(s+1)*s*(s-1)*(s-2)*(s-3) =
      25 * (Nat.fib (4*m) : ℝ) * Nat.fib (6*m) * Nat.fib (2*k) * Nat.fib (2*(k+2)) := by
  dsimp only
  let u := φ^2
  let v := ψ^2
  have hu : u+v=3 := by
    dsimp [u,v]
    rw [Real.goldenRatio_sq, Real.goldenConj_sq]
    linarith [Real.goldenRatio_add_goldenConj]
  have hv : u*v=1 := by
    dsimp [u,v]
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
    norm_num
  have huv (j : ℕ) : u^j*v^j=1 := by rw [← mul_pow,hv,one_pow]
  have hF (j : ℕ) : Real.sqrt 5*(Nat.fib (2*j) : ℝ) = u^j-v^j := by
    rw [Real.coe_fib_eq]
    dsimp [u,v]
    rw [← pow_mul, ← pow_mul]
    field_simp
  let m := k+1
  let t := u^m+v^m
  have hs : (dickson 1 (1 : ℝ) m).eval 3 = t := by
    rw [← hu, dickson_one_one_eval_add_inv _ _ hv]
  have hi : (t+2)*(t+1)*t*(t-1)*(t-2) =
      (Real.sqrt 5*(Nat.fib (4*m) : ℝ))*(Real.sqrt 5*(Nat.fib (6*m) : ℝ)) := by
    rw [show 4*m=2*(m*2) by omega, show 6*m=2*(m*3) by omega, hF, hF]
    simpa only [t,pow_mul] using inner (u^m) (v^m) (huv m)
  have ho : (t-3)*(t+3) =
      (Real.sqrt 5*(Nat.fib (2*k) : ℝ))*(Real.sqrt 5*(Nat.fib (2*(k+2)) : ℝ)) := by
    rw [hF,hF,← hu]
    simpa only [t,m,pow_succ u k,pow_succ v k,pow_add] using outer (u^k) (v^k) u v (huv k)
  change ( (dickson 1 (1 : ℝ) m).eval 3 + 3) * _ * _ * _ * _ * _ * _ = _
  rw [hs]
  calc
    _ = ((t+2)*(t+1)*t*(t-1)*(t-2))*((t-3)*(t+3)) := by ring
    _ = _ := by
      rw [hi,ho]
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      linear_combination ((Real.sqrt 5 ^ 2 + 5) * (Nat.fib (4*m) : ℝ) * Nat.fib (6*m) *
        Nat.fib (2*k) * Nat.fib (2*(k+2))) * h5

/-- Every rank below the smallest new prime factor already divides the seed index. -/
theorem rank_descends {d a v : ℕ} (h : d ∣ a*v)
    (hrough : ∀ q : ℕ, q.Prime → q ∣ v → d < q) (hd : 0 < d) : d ∣ a := by
  have hc : d.Coprime v := Nat.coprime_of_dvd' fun q hq hqd hqv =>
    ((Nat.not_lt_of_ge (Nat.le_of_dvd hd hqd)) (hrough q hq hqv)).elim
  exact hc.dvd_of_dvd_mul_right h

#print axioms seven_row_identity
#print axioms rank_descends
end Erdos396FibonacciWindow
