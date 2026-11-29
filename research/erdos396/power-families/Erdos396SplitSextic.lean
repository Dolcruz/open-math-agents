import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

namespace Erdos396SplitSextic

def numerator (t : ℤ) := t^6 - 182*t^4 + 8281*t^2 - 8100

theorem split_rows (t : ℤ) :
    numerator t = (t-1)*(t+1)*(t-9)*(t+9)*(t-10)*(t+10) ∧
    numerator t - 100800 = (t-5)*(t+5)*(t-6)*(t+6)*(t-11)*(t+11) := by
  unfold numerator
  constructor <;> ring

theorem progression_integral (k : ℤ) : (100800 : ℤ) ∣ numerator (76966+100800*k) := by
  let t := 76966+100800*k
  refine ⟨2062210306839181696440595 + k*(t+76966)*
    (t^4+t^2*76966^2+76966^4-182*(t^2+76966^2)+8281),?_⟩
  dsimp [numerator,t]
  ring

private theorem pow_difference (a b c e : ℕ) : ∃ k, (a+b*c)^e = a^e + b*k := by
  induction e with
  | zero => exact ⟨0,by simp⟩
  | succ e ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨a^e*c+k*(a+b*c),by rw [pow_succ,hk,pow_succ]; ring⟩

theorem two_step (m : ℕ) :
    ((m+1)*(m+2))*(m+2).centralBinom =
      ((2*m+1)*(2*m+3))*(4*m.centralBinom) := by
  have h := Nat.succ_mul_centralBinom_succ m
  have h' := Nat.succ_mul_centralBinom_succ (m+1)
  linear_combination (m+1)*h' + (2*(2*m+3))*h

theorem backward_power (m b : ℕ)
    (h : ((m+1)*(m+2))^b ∣ (m+2).centralBinom) :
    ((m+1)*(m+2))^(b+1) ∣ 3^(b+1)*(4*m.centralBinom) := by
  let H := (m+1)*(m+2)
  let U := (2*m+1)*(2*m+3)
  let K := 4*m.centralBinom
  let e := b+1
  change H^e ∣ 3^e*K
  obtain ⟨z,hz⟩ := h
  have hUK : H^e ∣ U*K := by
    refine ⟨z,?_⟩
    calc U*K = H*(m+2).centralBinom := (two_step m).symm
         _ = H^(b+1)*z := by rw [hz,pow_succ]; dsimp [H]; ring
  have bez : H*(16*m+12) = 3+U*(4*m+7) := by dsimp [H,U]; ring
  obtain ⟨a,ha⟩ := pow_difference 3 U (4*m+7) e
  have hall : H^e ∣ (3^e+U*a)*K := by
    rw [← ha,← bez,mul_pow H (16*m+12) e]
    exact ⟨(16*m+12)^e*K,by ring⟩
  rw [add_mul,show U*a*K = (U*K)*a by ring] at hall
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hUK a)).mpr hall

private def factors : List (ℕ × ℕ) := [(2,1),(3,2),(5,1),(11,3),(13,1),(17,1),
  (37,1),(41,1),(53,1),(283,1),(733,1),(1877,1),(2749,1),(2851,1),(3079,1),
  (6997,1),(15391,1),(25657,1),(76961,1)]

private def value (b : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,a)::xs => p^(a*b)*value b xs

private def checks (n b : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (p,a)::xs => p.Prime ∧ (p^(a*b)).Coprime (value b xs) ∧
      a*b ≤ ((Finset.Ico 1 (Nat.log p (n+n)+1)).filter
        (fun j => p^j ≤ n%p^j + n%p^j)).card ∧ checks n b xs

private theorem certified (n b : ℕ) (xs : List (ℕ × ℕ))
    (h : checks n b xs) : value b xs ∣ n.centralBinom := by
  induction xs with
  | nil => simp [value]
  | cons entry xs ih =>
    obtain ⟨p,a⟩ := entry
    obtain ⟨hp,hcop,hcnt,htail⟩ := h
    apply hcop.mul_dvd_of_dvd_of_dvd _ (ih htail)
    apply (hp.pow_dvd_iff_le_factorization n.centralBinom_ne_zero).mpr
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
      Nat.factorization_choose hp (show n ≤ n+n by omega) (Nat.lt_succ_self _)]
    simpa using hcnt

def N : ℕ := 2062210306839181696440595

theorem first_endpoint : numerator 76966 = 100800*(N : ℤ) := by norm_num [numerator,N]

theorem square_and_cube : (N*(N-1))^2 ∣ N.centralBinom ∧
    (N*(N-1))^3 ∣ (N-2).centralBinom := by
  constructor
  · rw [show (N*(N-1))^2 = value 2 factors by decide +kernel]
    apply certified
    simp only [checks,factors]
    repeat' apply And.intro
    all_goals first | (solve | norm_num1) | decide +kernel
  · rw [show (N*(N-1))^3 = value 3 factors by decide +kernel]
    apply certified
    simp only [checks,factors]
    repeat' apply And.intro
    all_goals first | (solve | norm_num1) | decide +kernel

#print axioms split_rows
#print axioms progression_integral
#print axioms two_step
#print axioms backward_power
#print axioms first_endpoint
#print axioms square_and_cube
end Erdos396SplitSextic

