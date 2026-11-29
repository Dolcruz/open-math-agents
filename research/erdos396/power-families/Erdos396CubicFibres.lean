import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

namespace Erdos396CubicFibres

def cubic (t : ℤ) := t^3 - 49*t + 120

theorem three_fibres (t : ℤ) :
    cubic t = (t-3)*(t-5)*(t+8) ∧
    cubic t-120 = t*(t-7)*(t+7) ∧
    cubic t-240 = (t+3)*(t+5)*(t-8) := by
  unfold cubic
  refine ⟨?_,?_,?_⟩ <;> ring

theorem cubic_progression (k : ℤ) :
    cubic (83+120*k) = 120*(14400*k^3+29880*k^2+20618*k+4732) := by
  unfold cubic
  ring

/-- The elliptic equation used to test rational fibres at symmetric levels. -/
theorem elliptic_model (l x y : ℚ) (h : (x-l)*y^2 = 4*x^3-3*x-l) (hne : x ≠ l) :
    let A := 4*l*(l^2-1)
    let X := A/(x-l)
    (X*y)^2 = X^3+(12*l^2-3)*X^2+12*l*A*X+4*A^2 := by
  dsimp only
  field_simp [sub_ne_zero.mpr hne]
  linear_combination (l^2*(l^2-1)^2)*h

theorem cubic_discriminant (r s : ℚ) :
    4*(r^2+r*s+s^2)^3 - 27*(r*s*(r+s))^2 =
    ((r-s)*(2*r+s)*(r+2*s))^2 := by ring

theorem three_square_model (s c m d f : ℚ) (hc : c ≠ 0)
    (hd : d^2 = 4*s^6-27*c^2) (hf : f^2 = 4*s^6-27*(m*c)^2) :
    let X := (2*s^3/(3*c))^2
    let Y := (2*s^3/(3*c))*(d/(3*c))*(f/(3*c))
    Y^2 = X*(X-3)*(X-3*m^2) := by
  dsimp only
  have hd' : (d/(3*c))^2 = (2*s^3/(3*c))^2-3 := by
    field_simp [hc]
    linear_combination hd
  have hf' : (f/(3*c))^2 = (2*s^3/(3*c))^2-3*m^2 := by
    field_simp [hc]
    linear_combination hf
  simp only [mul_pow, hd', hf']

def sextic (t : ℤ) := (t^2-3961)^3-61*240^2*(t^2-3961)+180*240^3
def scale : ℤ := 120*240^3

theorem four_fibres (t : ℤ) :
    sextic t = (t^2-5161)*(t^2-4921)*(t^2-1801) ∧
    sextic t-scale = (t^2-4201)*(t^2-120*t+3359)*(t^2+120*t+3359) ∧
    sextic t-2*scale = (t-61)*(t+61)*(t^2-30*t-3631)*(t^2+30*t-3631) ∧
    sextic t-3*scale = (t^2-6121)*(t^2-3001)*(t^2-2761) := by
  unfold sextic scale
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem sextic_progression (k : ℤ) :
    let y := 2*k*(14400*k+19)
    sextic (19+28800*k) = scale*(14400*y^3-5400*y^2+614*y-19) := by
  dsimp [sextic, scale]
  ring

private def value (b : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e)::xs => p^(b*e)*value b xs

private def primeFactors : List (ℕ × ℕ) → Prop
  | [] => True
  | (p,_)::xs => p.Prime ∧ primeFactors xs

private def enough (n b : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,e)::xs => decide ((p^(b*e)).Coprime (value b xs)) &&
      decide (b*e ≤ ((Finset.Ico 1 (Nat.log p (n+n)+1)).filter
          (fun j => p^j ≤ n%p^j+n%p^j)).card) && enough n b xs

private theorem certificate (n b : ℕ) (f : List (ℕ × ℕ)) :
    primeFactors f → enough n b f = true → value b f ∣ n.centralBinom := by
  induction f with
  | nil => simp [value]
  | cons pair xs ih =>
    obtain ⟨p,e⟩ := pair
    simp only [enough, Bool.and_eq_true, decide_eq_true_eq, value]
    rintro ⟨hp,hps⟩ ⟨⟨hcop,hcnt⟩,ht⟩
    apply hcop.mul_dvd_of_dvd_of_dvd _ (ih hps ht)
    apply (hp.pow_dvd_iff_le_factorization n.centralBinom_ne_zero).mpr
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose hp (show n ≤ n+n by omega) (Nat.lt_succ_self _)]
    simpa using hcnt

private def factors : List (ℕ × ℕ) := [
  (2,4),(3,3),(5,1),(7,2),(11,1),(17,1),(29,1),(47,1),(59,1),(89,1),(167,1),
  (191,1),(199,1),(227,1),(229,1),(277,1),(283,1),(1301,1),(1777,1),(2063,1),
  (2389,1),(4861,1),(7297,1),(9613,1),(23269,1),(40927,1),(70853,1),
  (376297,1),(3132119,1),(9061453,1)]

def N : ℕ := 10063994188654570658760

theorem example_parameter : sextic 159869 = scale*(N : ℤ) := by norm_num [sextic,scale,N]

theorem four_squared_and_cubed :
    (N.descFactorial 4)^2 ∣ N.centralBinom ∧ (N.descFactorial 4)^3 ∣ (N-4).centralBinom := by
  have ps : primeFactors factors := by norm_num [primeFactors, factors]
  constructor
  · rw [show (N.descFactorial 4)^2 = value 2 factors by decide +kernel]
    exact certificate N 2 factors ps (by decide +kernel)
  · rw [show (N.descFactorial 4)^3 = value 3 factors by decide +kernel]
    exact certificate (N-4) 3 factors ps (by decide +kernel)

#print axioms three_fibres
#print axioms cubic_progression
#print axioms elliptic_model
#print axioms cubic_discriminant
#print axioms three_square_model
#print axioms four_fibres
#print axioms sextic_progression
#print axioms example_parameter
#print axioms four_squared_and_cubed
end Erdos396CubicFibres
