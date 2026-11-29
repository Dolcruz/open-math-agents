import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination

/-! External supply of prime powers congruent to seven modulo eight. -/

namespace UnitarySevenSupply

open Finset

/-- The part of a positive integer supported on the prime set S. -/
def part (S : Finset ℕ) (x : ℕ) : ℕ := ∏ p ∈ S, p ^ x.factorization p

/-- An odd exponent retains the two-part of the prime's successor minus one.
An even exponent retains the entire prime power. -/
def weight (p e : ℕ) : ℕ :=
  if Odd e then 2 ^ (p+1).factorization 2 - 1 else p ^ e

theorem seven_le_weight {p e : ℕ} (hp : p % 8 = 7) (he : 0 < e) : 7 ≤ weight p e := by
  unfold weight
  split_ifs
  · have hd : 2^3 ∣ p+1 := by change 8 ∣ p+1; omega
    have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp hd
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hv
    change 8 ≤ 2 ^ (p+1).factorization 2 at h
    omega
  · have h := Nat.pow_le_pow_right (by omega : 0 < p) (show 1 ≤ e by omega)
    simp only [pow_one] at h
    omega

private theorem part_mul (S : Finset ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    part S (x*y) = part S x * part S y := by
  simp [part, Nat.factorization_mul hx hy, pow_add, Finset.prod_mul_distrib]

private theorem part_prod {ι : Type*} (S : Finset ℕ) (T : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ T, f i ≠ 0) : part S (∏ i ∈ T, f i) = ∏ i ∈ T, part S (f i) := by
  simp only [part, Nat.factorization_prod_apply hf, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm

private theorem part_dvd {S : Finset ℕ} {x : ℕ} (hx : x ≠ 0)
    (hp : ∀ p ∈ S, Nat.Prime p) : part S x ∣ x := by
  have trim : part (S ∩ x.primeFactors) x = part S x := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hS h
    have nd : ¬p ∣ x := fun hd => h (Finset.mem_inter.mpr
      ⟨hS, Nat.mem_primeFactors.mpr ⟨hp p hS, hd, hx⟩⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd nd]
  rw [← trim]
  have sub := Finset.prod_dvd_prod_of_subset (S ∩ x.primeFactors) x.primeFactors
    (fun p => p ^ x.factorization p) Finset.inter_subset_right
  exact sub.trans (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hx).symm)

private theorem part_one_of_no_factor {S : Finset ℕ} {x : ℕ}
    (h : ∀ p ∈ S, ¬p ∣ x) : part S x = 1 := by
  exact Finset.prod_eq_one (fun p hp => by simp [Nat.factorization_eq_zero_of_not_dvd (h p hp)])

theorem no_factor_of_square {p b e : ℕ} (hp : p.Prime) (hc : p % 8 = 7)
    (hs : IsSquare ((b : ZMod p)^e)) : ¬p ∣ 1+b^e := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro hd
  have zero : (1 : ZMod p)+(b : ZMod p)^e = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have neg : (b : ZMod p)^e = -1 := by linear_combination zero
  rw [neg] at hs
  exact ZMod.exists_sq_eq_neg_one_iff.mp hs (by omega)

theorem source_restriction {p b e : ℕ} (hp : p.Prime) (hc : p % 8 = 7)
    (hd : p ∣ 1+b^e) : b ≠ 2 ∧ Odd e := by
  let _ : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro rfl
    have sq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inr hc)
    exact no_factor_of_square hp hc (by simpa using sq.pow e) hd
  · rcases Nat.even_or_odd e with he | he
    · exact (no_factor_of_square hp hc (he.isSquare_pow _) hd).elim
    · exact he

private theorem row_bound {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ p % 8 = 7)
    {q e : ℕ} : weight q e * part S (1+q^e) ≤ q^e := by
  by_cases odd : Odd e
  · rw [weight, if_pos odd]
    let z := part S (1+q^e)
    let t := 2 ^ (q+1).factorization 2
    have cop : Nat.Coprime z 2 := by
      apply Nat.coprime_prod_left_iff.mpr
      intro p hp
      have hc : Nat.Coprime p 2 := (hs p hp).1.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) (by have := (hs p hp).2; omega))
      exact hc.pow_left _
    have da : t ∣ 1+q^e := by
      rw [add_comm]
      exact (Nat.ordProj_dvd (q+1) 2).trans
        (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow q 1)
    have both : z*t ∣ 1+q^e := (cop.pow_right _).mul_dvd_of_dvd_of_dvd
      (part_dvd (by omega) (fun p hp => (hs p hp).1)) da
    have le := Nat.le_of_dvd (by omega : 0 < 1+q^e) both
    have pos : 0 < z := Finset.prod_pos (fun p hp => pow_pos (hs p hp).1.pos _)
    change (t-1)*z ≤ q^e
    rw [Nat.sub_mul, one_mul, mul_comm t z]
    omega
  · rw [weight, if_neg odd, part_one_of_no_factor (fun p hp hd =>
      odd (source_restriction (hs p hp).1 (hs p hp).2 hd).2), mul_one]

/-- Every set of prime divisors congruent to seven modulo eight requires this
much supply from odd-exponent prime powers outside the set. -/
theorem external_supply {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (sub : S ⊆ n.primeFactors) (seven : ∀ p ∈ S, p % 8 = 7) : by
  classical
  exact
    (∏ q ∈ S, weight q (n.factorization q)) ≤
      ∏ p ∈ (n.primeFactors \ S).filter (fun p => p ≠ 2 ∧ Odd (n.factorization p) ∧
        ∃ q ∈ S, ¬ IsSquare (p : ZMod q)),
        part S (1+p^n.factorization p) := by
  classical
  let f (p : ℕ) := 1+p^n.factorization p
  let g (p : ℕ) := part S (f p)
  let w (p : ℕ) := weight p (n.factorization p)
  have hs : ∀ p ∈ S, p.Prime ∧ p % 8 = 7 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (sub hp), seven p hp⟩
  have two : part S 2 = 1 := part_one_of_no_factor (fun p hp =>
    Nat.not_dvd_of_pos_of_lt (by decide) (by have := seven p hp; omega))
  have eq : ∏ p ∈ n.primeFactors, g p = part S n := by
    rw [show (∏ p ∈ n.primeFactors, g p) = part S (∏ p ∈ n.primeFactors, f p) from
      (part_prod S _ f (fun p _ => by dsimp [f]; omega)).symm]
    rw [show (∏ p ∈ n.primeFactors, f p) = 2*n from
      OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, part_mul S (by decide) hn.2.ne', two, one_mul]
  have budget : (∏ p ∈ S, w p) * (∏ p ∈ S, g p) ≤ part S n := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro p hp
    exact row_bound hs
  have inside : 0 < ∏ p ∈ S, g p := Finset.prod_pos (fun p _ =>
    Finset.prod_pos (fun q hq => pow_pos (hs q hq).1.pos _))
  rw [← eq, ← Finset.prod_sdiff sub] at budget
  have only := Nat.le_of_mul_le_mul_right budget inside
  change (∏ p ∈ S, w p) ≤ ∏ p ∈ (n.primeFactors \ S).filter _, g p
  rw [Finset.prod_filter]
  refine only.trans (le_of_eq (Finset.prod_congr rfl ?_))
  intro p _
  split_ifs with h
  · rfl
  · apply part_one_of_no_factor
    intro q hq hd
    have src := source_restriction (hs q hq).1 (hs q hq).2 hd
    exact h ⟨src.1, src.2, q, hq, fun sq =>
      no_factor_of_square (hs q hq).1 (hs q hq).2 (sq.pow _) hd⟩

end UnitarySevenSupply
