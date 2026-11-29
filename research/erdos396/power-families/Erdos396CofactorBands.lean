import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Erdos396CofactorBands

def t (v : ℕ) := 288*v+23
def f (v : ℕ) := 1152*v^2+136*v+3
def g (v : ℕ) := 432*v^2+87*v+4
def N (v : ℕ) := 4*f v*g v+3

theorem identities (v : ℕ) :
    8*g v = 3*f v+t v ∧ 2*N v = 3*(f v)^2+t v*f v+6 ∧
    3*N v+4*t v*g v = 32*(g v)^2+9 := by
  unfold N f g t
  constructor
  · ring
  constructor <;> ring

theorem quartic (v : ℕ) :
    3456*N v+218*(t v)^2 = (t v)^4+11737 := by
  unfold N f g t
  ring

theorem second_phase_f {v p h : ℕ} (hp : 0<p) (he : f v=p*h) :
    (N v : ℚ)/p^2 = (3:ℚ)/2*h^2 + h^2*((t v : ℚ)/(2*f v)+3/(f v : ℚ)^2) := by
  have id : 2*(N v : ℚ) = 3*(f v : ℚ)^2+t v*f v+6 := by exact_mod_cast (identities v).2.1
  have eq : (f v : ℚ) = p*(h : ℚ) := by exact_mod_cast he
  have fpos : 0 < f v := by unfold f; omega
  have p0 : (p : ℚ) ≠ 0 := by positivity
  have f0 : (f v : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination (f v : ℚ)^2*id + (3*(f v : ℚ)^2+t v*f v+6)*((f v : ℚ)+p*h)*eq

theorem second_phase_g {v p h : ℕ} (hp : 0<p) (he : g v=p*h) :
    (N v : ℚ)/p^2 = (32:ℚ)/3*h^2 + h^2*(-4*(t v : ℚ)/(3*g v)+3/(g v : ℚ)^2) := by
  have id : 3*(N v : ℚ)+4*t v*g v = 32*(g v : ℚ)^2+9 := by exact_mod_cast (identities v).2.2
  have eq : (g v : ℚ) = p*(h : ℚ) := by exact_mod_cast he
  have gpos : 0 < g v := by unfold g; omega
  have p0 : (p : ℚ) ≠ 0 := by positivity
  have g0 : (g v : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination (g v : ℚ)^2*id + (32*(g v : ℚ)^2-4*t v*g v+9)*((g v : ℚ)+p*h)*eq

open Finset

theorem two_cuts {n p : ℕ} (hp : p.Prime) (low : 2*(n%p)<p) (top : 2*n<p^4) :
    p ∣ n.centralBinom ↔ p^2 ≤ 2*(n%p^2) ∨ p^3 ≤ 2*(n%p^3) := by
  have witness : p ∣ n.centralBinom ↔ ∃ j : ℕ, 0<j ∧ p^j ≤ 2*(n%p^j) := by
    calc
      p ∣ n.centralBinom ↔ p^1 ∣ n.centralBinom := by simp
      _ ↔ 1 ≤ n.centralBinom.factorization p := hp.pow_dvd_iff_le_factorization n.centralBinom_ne_zero
      _ ↔ _ := by
        rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
          Nat.factorization_choose hp (show n≤n+n by omega) (Nat.lt_succ_self _)]
        simp only [Nat.add_sub_cancel_left]
        constructor
        · intro h
          obtain ⟨j,hj⟩ := card_pos.mp (show 0<_ by exact h)
          obtain ⟨bounds,cut⟩ := mem_filter.mp hj
          exact ⟨j,(mem_Ico.mp bounds).1,by simpa [two_mul] using cut⟩
        · rintro ⟨j,hj,cut⟩
          apply card_pos.mpr
          have hn : p^j≤n+n := by have := Nat.mod_le n (p^j); omega
          exact ⟨j,mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,Nat.lt_succ_of_le
            (Nat.le_log_of_pow_le hp.one_lt hn)⟩,by simpa [two_mul] using cut⟩⟩
  rw [witness]
  constructor
  · rintro ⟨j,hj,cut⟩
    have small : j<4 := by
      by_contra! h
      have large : p^4≤p^j := Nat.pow_le_pow_right hp.pos h
      have := Nat.mod_le n (p^j)
      omega
    interval_cases j <;> simp_all
    omega
  · rintro (h|h)
    · exact ⟨2,by decide,h⟩
    · exact ⟨3,by decide,h⟩

private def bits (n p : ℕ) := (decide (p^2 ≤ 2*(n%p^2)),decide (p^3 ≤ 2*(n%p^3)))

private def samples : List (ℕ × ℕ × ℕ × Bool × Bool × Bool) := [
  (15,29027,9,true,false,false),(122,94823,181,true,false,true),
  (1,1291,1,true,true,false),(254,210643,353,true,true,true),
  (3,4153,1,false,false,false),(127,88339,79,false,false,true),
  (11,53233,1,false,true,false),(97,60793,67,false,true,true)]

theorem sample_cases : ∀ s ∈ samples,
    (if s.2.2.2.1 then f s.1 else g s.1) = s.2.1*s.2.2.1 ∧
    s.2.1.Prime ∧ 2*(N s.1 % s.2.1)<s.2.1 ∧ 2*N s.1<s.2.1^4 ∧
    bits (N s.1) s.2.1 = s.2.2.2.2 := by
  simp only [samples,List.mem_cons,List.not_mem_nil,or_false]
  intro s hs
  rcases hs with h|h|h|h|h|h|h|h <;> subst s <;> norm_num [bits,N,f,g]

theorem density_margin :
    (3362:ℝ)/100000 - 2*Real.log (125/123) > 135/100000 := by
  let y : ℝ := 16131/1000000
  have hlog : Real.log (125/123) ≤ y := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    apply le_trans _ (Real.quadratic_le_exp_of_nonneg (show 0≤y by norm_num [y]))
    norm_num [y]
  dsimp [y] at hlog
  linarith

#print axioms density_margin
#print axioms identities
#print axioms quartic
#print axioms second_phase_f
#print axioms second_phase_g
#print axioms two_cuts
#print axioms sample_cases

end Erdos396CofactorBands
