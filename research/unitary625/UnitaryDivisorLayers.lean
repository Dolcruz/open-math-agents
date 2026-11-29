import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Rational separation of a normalized cyclotomic factor from a product of Mersenne chains. -/

namespace UnitaryDivisorLayers

/-- The correction from all possible exponents at least three.
The truncation bound S*(1-x) <= x^3 is the full geometric-series bound. -/
theorem correction_lower {x S D : ℚ} (hx : 0<x) (small : x≤1/4)
    (tail : S*(1-x)≤x^3) (bound : (1+x)*(1-S)≤D) :
    1+7*x/8 ≤ D := by
  have x2 : x*x ≤ x/4 := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr small)]
  have x3 : x^3 ≤ x/16 := by
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr x2)]
  by_cases hs : 0≤S
  · have xs : x*S ≤ S/4 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr small)]
    nlinarith
  · nlinarith [mul_nonneg hx.le (show 0 ≤ -S by linarith)]

/-- For odd thresholds at least three, even the weaker Graham bound from PR 52757
is strictly below the corrected cyclotomic value. -/
theorem odd_gap {x A D : ℚ} (hx : 0<x) (small : x≤1/8)
    (tree : A*(1-3*x/4)≤1) (layer : 1+7*x/8≤D) : A<D := by
  by_contra! h
  have cmp : 0≤(A-(1+7*x/8))*(1-3*x/4) :=
    mul_nonneg (by linarith) (by linarith)
  have x2 := mul_nonneg hx.le (sub_nonneg.mpr small)
  nlinarith

/-- At an even threshold, absence of the first Mersenne leaf leaves a smaller tail. -/
theorem even_gap {x A D : ℚ} (hx : 0<x) (small : x≤1/4)
    (tree : A*(1-x/3)≤1) (layer : 1+7*x/8≤D) : A<D := by
  by_contra! h
  have cmp : 0≤(A-(1+7*x/8))*(1-x/3) :=
    mul_nonneg (by linarith) (by linarith)
  have x2 := mul_nonneg hx.le (sub_nonneg.mpr small)
  nlinarith

/-- A positive normalized correction costs an abundance greater than eight fifths
when no repeated odd prime is available. -/
theorem positive_gap {x A D : ℚ} (small : x≤1/4) (positive : 0<D)
    (upper : D<1+x) (dyadic : 2≤A*D) : 8/5<A := by
  by_contra! h
  have cmp := mul_nonneg (sub_nonneg.mpr h) positive.le
  nlinarith

end UnitaryDivisorLayers
