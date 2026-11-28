import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DenseIntervalCover.HalfPrice

/-- Two levels of source clipping can be interpolated because the
corresponding target hinge is affine between successive integer thresholds. -/
theorem hinge_convex (x y t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    max ((1-t)*x+t*y) 0 ≤ (1-t)*max x 0 + t*max y 0 := by
  have h := mul_le_mul_of_nonneg_left (le_max_left x 0) (sub_nonneg.mpr ht')
  have h' := mul_le_mul_of_nonneg_left (le_max_left y 0) ht
  exact max_le (add_le_add h h') (add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht') (le_max_right _ _))
    (mul_nonneg ht (le_max_right _ _)))

/-- Increment of the excess on adding a last weight of at most one,
when at most two earlier weights are present. -/
theorem triple_charge (v w c : ℚ) (hv : v ≤ 1) (hw : w ≤ 1) :
    max (v+w+c-2) 0 ≤ min (max (v+c-1) 0) (max (w+c-1) 0) := by
  apply le_min
  · exact max_le_max_right 0 (by linarith)
  · exact max_le_max_right 0 (by linarith)

theorem one_fixed_hit (t a : ℚ) (ht : 0 ≤ t) (cap : t ≤ 6/5) (ha : a ≤ t) :
    a*t/2-a^2/3 ≤ 1-a/2 := by
  have hsq := sq_nonneg (a-3*t/4)
  have hs := mul_nonneg ht (sub_nonneg.mpr cap)
  nlinarith

/-- Integer representation of the rational rectangle lower bound,
in units of one six-billionth. -/
def cell (j h : Nat) : Int :=
  let k : Int := (j : Int) + 1
  let b : Int := h
  let g := if k ≤ 100 then 600000 - 4000*k
    else if k ≤ 200 then 300000 - 1000*k else 180000 - 400*k
  let d := g - min (5*k*k) (min (500*k) 100000)
    - min (20*k*b) (min (2000*b) (2000*k)) - min (30*b*b) 96000
  min ((j:Int)*j*d) (k*k*d)

/-- One row provides all prefix minima for that time interval. -/
def lateRow (i : Nat) : List Int :=
  ((List.range (i+1)).map (fun j => cell j (min 110 (i+1-j)))).scanl min 0 |>.drop 1

def bounds : Array Int := Id.run do
  let mut values := ((List.range 220).map (fun i => cell i 0)).scanl (· + ·) 0 |>.toArray
  for i in [:220] do
    let row := (lateRow i).toArray
    for j in [:i+1] do
      values := values.set! j (values[j]! + row[j]!)
  return values

#guard (bounds.extract 50 221).toList.min? == some 4641664100

#print axioms hinge_convex
#print axioms triple_charge
#print axioms one_fixed_hit

end DenseIntervalCover.HalfPrice
