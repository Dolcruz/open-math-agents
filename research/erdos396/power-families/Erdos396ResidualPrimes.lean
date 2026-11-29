import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Erdos396ResidualPrimes

/-- Test a rational phase at a half-integer cut, retaining the sign at a boundary. -/
def passes (residue scale correction : ℤ) : Prop :=
  scale < 2*residue ∨ (scale = 2*residue ∧ 0 ≤ correction) ∨ (residue = 0 ∧ correction < 0)

theorem stable_cut {n b M S R : ℤ} (hb : 0 < b) (hM : 0 < M)
    (he : M*n = b*S+R) (lo : -b < 2*R) (hi : 2*R < b) :
    b ≤ 2*(n%b) ↔ passes (S%M) M R := by
  let d := S-M*(n/b)
  let y := n%b
  have hy : 0 ≤ y := Int.emod_nonneg _ (by omega)
  have hy' : y < b := Int.emod_lt_of_pos _ hb
  have eq : M*y = b*d+R := by
    dsimp [d,y]
    linear_combination he - M*(Int.emod_add_mul_ediv n b).symm
  have hd : 0 ≤ d := by
    by_contra! h
    have hh : d ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_left hh hb.le
    nlinarith [mul_nonneg hM.le hy]
  have hd' : d ≤ M := by
    by_contra! h
    have hh : M+1 ≤ d := by omega
    have := mul_le_mul_of_nonneg_left hh hb.le
    nlinarith [mul_lt_mul_of_pos_left hy' hM]
  have res : S%M = d%M := by simp [d, Int.sub_emod]
  change b ≤ 2*y ↔ _
  rw [res]
  by_cases edge : d = M
  · rw [edge, Int.emod_self]
    have hr : R < 0 := by rw [edge] at eq; nlinarith [mul_lt_mul_of_pos_left hy' hM]
    have hit : b ≤ 2*y := by
      by_contra! h
      rw [edge] at eq
      have hMb : b ≤ M*b := by nlinarith [mul_nonneg (show 0 ≤ M-1 by omega) hb.le]
      nlinarith [mul_lt_mul_of_pos_left h hM]
    exact iff_of_true hit (Or.inr (Or.inr ⟨rfl,hr⟩))
  rw [Int.emod_eq_of_lt hd (by omega)]
  unfold passes
  by_cases greater : M < 2*d
  · have hh : M+1 ≤ 2*d := by omega
    have : M*b ≤ M*(2*y) := by nlinarith [mul_le_mul_of_nonneg_left hh hb.le]
    exact iff_of_true ((mul_le_mul_iff_right₀ hM).mp this) (Or.inl greater)
  by_cases equal : M = 2*d
  · have hsign : b ≤ 2*y ↔ 0 ≤ R := by
      rw [← mul_le_mul_iff_right₀ hM]
      constructor <;> intro h <;> nlinarith [congrArg (fun z : ℤ => z*b) equal]
    rw [hsign]
    have : 0 < d := by omega
    omega
  · have hh : 2*d ≤ M-1 := by omega
    have miss : 2*y < b := by
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left hh hb.le,mul_le_mul_of_nonneg_left h hM.le]
    have hz : d = 0 → 0 ≤ R := by
      intro hz
      rw [hz] at eq
      nlinarith [mul_nonneg hM.le hy]
    omega

def numerator (t : ℤ) := (t^2-3961)^3-61*240^2*(t^2-3961)+180*240^3
def quadratic (a b t : ℤ) := t^2+a*t+b
def quotient₂ (a b t : ℤ) := t^2-2*a*t-3*3961+3*a^2-2*b
def remainder₂ (a b t : ℤ) :=
  (-4*a^3+6*a*b+6*3961*a)*t^3 +
  (-3*a^4+3*3961*a^2+3*b^2+6*3961*b+3*3961^2-61*240^2)*t^2 +
  (-6*a^3*b+6*a*b^2+6*3961*a*b)*t +
  (-3961^3+61*240^2*3961+180*240^3-b^2*(-3*3961+3*a^2-2*b))

theorem division_two (a b t : ℤ) :
    numerator t = (quadratic a b t)^2 * quotient₂ a b t + remainder₂ a b t := by
  unfold numerator quadratic quotient₂ remainder₂
  ring

theorem inverse_phase {M p e c q n R : ℤ} {j : ℕ} (hp : 0 < p) (hM : 0 < M)
    (hinv : p*e ≡ 1 [ZMOD M]) (he : M*n = (p*c)^j*q+R)
    (lo : -(p^j) < 2*R) (hi : 2*R < p^j) :
    p^j ≤ 2*(n%(p^j)) ↔ passes (((p*c)^j*q*e^j)%M) M R := by
  have mod : (p*c)^j*q*e^j ≡ c^j*q [ZMOD M] := by
    calc (p*c)^j*q*e^j = (p*e)^j*(c^j*q) := by ring
         _ ≡ 1^j*(c^j*q) [ZMOD M] := (hinv.pow j).mul_right _
         _ = c^j*q := by simp
  rw [show ((p*c)^j*q*e^j)%M = (c^j*q)%M from mod]
  apply stable_cut (pow_pos hp _) hM _ lo hi
  simpa [mul_pow, mul_assoc] using he

structure Branch where
  a : ℤ
  b : ℤ
  den : ℕ
  second : ℕ
  positive₂ : Bool
  third : ℕ
  positive₃ : Bool
  bad : ℕ
  units : ℕ
  deriving DecidableEq

def branches : List Branch := [
  ⟨0,-5161,6,5,true,2,true,0,2⟩, ⟨0,-4921,120,83,false,71,true,0,32⟩,
  ⟨0,-1801,5,3,true,1,false,1,4⟩, ⟨0,-4201,30,23,false,26,true,0,8⟩,
  ⟨0,-6121,10,9,true,8,true,1,4⟩, ⟨0,-3001,120,67,false,79,false,8,32⟩,
  ⟨0,-2761,3,2,true,2,false,0,2⟩, ⟨120,3359,1,0,false,0,false,0,1⟩,
  ⟨-120,3359,120,103,true,91,true,8,32⟩, ⟨30,-3631,3,2,false,2,false,0,2⟩,
  ⟨-30,-3631,2560,641,true,777,true,256,1024⟩]

private def hit (u e j m : ℕ) (positive : Bool) : Bool :=
  let z := u*e^j%m
  decide (m<2*z) || (decide (m=2*z) && positive) || (decide (z=0) && !positive)

private def correct (v : Branch) : Bool := Id.run do
  let m : ℤ := 1658880000
  let w : ℤ := 18269
  let f := quadratic v.a v.b w
  let q := quotient₂ v.a v.b w
  let u := (List.range v.den).filter (fun i => decide (i.Coprime v.den))
  let bad := u.filter (fun i => !(hit v.second i 2 v.den v.positive₂ ||
                                 hit v.third i 3 v.den v.positive₃))
  let s₂ := if v.a = 0 then 3*v.b^2+6*3961*v.b+3*3961^2-61*240^2
               else -4*v.a^3+6*v.a*v.b+6*3961*v.a
  let s₃ := if v.a = 0 then -3*(3961+v.b) else -3*v.a
  return decide (v.den*(f^2*q%m) = m*v.second) &&
         decide (v.den*(f^3%m) = m*v.third) &&
         decide (s₂ ≠ 0 ∧ s₃ ≠ 0) && (decide (s₂>0) == v.positive₂) &&
         (decide (s₃>0) == v.positive₃) &&
         decide (u.length=v.units ∧ bad.length=v.bad)

theorem table_checks : branches.all correct = true := by decide +kernel

theorem sieve_margin :
    1-(24977:ℝ)/100000-(5/2)*Real.log (4/3) > 30/1000 := by
  have h : Real.log (4/3) ≤ (288:ℝ)/1000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h' := Real.sum_le_exp_of_nonneg (show 0 ≤ (288:ℝ)/1000 by norm_num) 5
    apply le_trans _ h'
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

#print axioms stable_cut
#print axioms division_two
#print axioms inverse_phase
#print axioms table_checks
#print axioms sieve_margin
end Erdos396ResidualPrimes
