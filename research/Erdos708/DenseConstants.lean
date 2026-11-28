import Mathlib

namespace DenseIntervalCover

/-- The heavy incidence estimate bounds the reciprocal mass of a family
that would enter the union estimate. -/
theorem incidence_mass {S ε X : ℝ} (lo : 0.9 ≤ S) (err : ε ≤ 0.0001)
    (incidence : (1-1/63)*(S-ε) ≤ X) (second : 2*X^2 ≤ S+S^2) : S < 1.07 := by
  have first : 0.984*S ≤ X := by linarith
  have hsq : (0.984*S)^2 ≤ X^2 := by
    apply pow_le_pow_left₀ (by linarith) first
  by_contra! h
  nlinarith [mul_pos (show 0 < S by linarith) (show 0 < (2*0.984^2-1)*S-1 by linarith)]

private def tails : List ℕ := [694,539,406,288,183,88,0]

private def cum (j i : ℕ) := 890 - 10*j - tails[i]!
private def weight (j i : ℕ) := cum j i - (if i = 0 then 0 else cum j (i-1))
private def triple (j : ℕ) : ℕ :=
  ((List.range 7).map fun i => ((List.range (7-i)).map fun k =>
    ((List.range (7-i-k)).map fun l => weight j i * weight j k * weight j l).sum).sum).sum

/-- Tail mass in thousandths; b is separated into cells of width 0.01.
After division by 10^11 the certified lower bound is 0.02217. -/
theorem band_certificate : ∀ j : Fin 22,
    2217000000 ≤ 5000000*j.val^2 + 12*triple j.val := by decide +kernel

/-- The seven Mertens tail caps follow from log(12/(6+i)) < tails[i]/1000
for i<6, using a positive Taylor lower bound for the exponential. -/
theorem band_tail_numbers : ∀ i : Fin 6,
    (12 : ℚ) / (6 + (i.val : ℚ)) <
      ∑ k ∈ Finset.range 11, ((tails[i.val]! : ℚ)/1000)^k / k.factorial := by decide +kernel

theorem union_gap {S b T e₃ e₄ F U ε : ℝ}
    (lo : 0.9 ≤ S) (hi : S ≤ 1.07) (t₀ : 0 ≤ T) (e₀ : 0 ≤ e₃)
    (quad : 4*e₄ ≤ S*e₃) (cube : F ≤ 6*e₃+3*S*T)
    (bands : 0.02217 ≤ b^2/2 + 0.12*F)
    (ie : S-S^2/2 + (b^2+T)/2 + e₃-e₄-ε ≤ U)
    (err : ε ≤ 0.00005) : 0.5171 < U := by
  have third : 0.12*F ≤ e₃-e₄+T/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) e₀,mul_nonneg (sub_nonneg.mpr hi) t₀]
  have base : 0.495 ≤ S-S^2/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ 1.1-S by linarith)]
  linarith

theorem dense_cost {M n N F S : ℚ} (ratio : M ≤ 2.0031*n)
    (rows : 30000*(F+1) ≤ M) (F₀ : 0 ≤ F) (mass : S ≤ 0.9*M+F)
    (cost : N ≤ M - (1/63)*(M-S) + F+1) : N ≤ 2*n := by
  linarith

private def basePrimes : Finset ℕ := {2,3,5,7}
private def periodInputs : Finset ℕ := (Finset.Icc 1 210).filter
  (fun a => 2 ≤ (basePrimes.filter (fun p => p ∣ a)).card)
private def onPrime (p : ℕ) := (periodInputs.filter (fun a => p ∣ a)).card
private def hit (P : Finset ℕ) := ((Finset.Icc 1 210).filter (fun a => ∃ p ∈ P, p ∣ a)).card

theorem period_counts :
    periodInputs.card = 70 ∧ onPrime 2 = 57 ∧ onPrime 3 = 46 ∧ onPrime 5 = 30 ∧
    onPrime 7 = 22 ∧ hit {2,3,5,7} = 162 ∧ hit {3,5,7} = 114 ∧
    hit {5,7} = 66 ∧ hit {7} = 30 := by decide +kernel

/-- The uniform two-rate rule costs at least 154 per full period even
if constraints from primes outside the displayed four are discarded. -/
theorem period_obstruction (β : ℚ) (hb : 0 ≤ β) :
    154 ≤ if β < 19/35 then 162+48*β else
          if β < 23/35 then 114+96*β else
          if β < 5/7 then 66+144*β else
          if β < 11/15 then 30+180*β else 210*β := by
  split_ifs <;> linarith

end DenseIntervalCover

#print axioms DenseIntervalCover.incidence_mass
#print axioms DenseIntervalCover.union_gap
#print axioms DenseIntervalCover.band_certificate
#print axioms DenseIntervalCover.band_tail_numbers
#print axioms DenseIntervalCover.dense_cost
#print axioms DenseIntervalCover.period_counts
#print axioms DenseIntervalCover.period_obstruction
