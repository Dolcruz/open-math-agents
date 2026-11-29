import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

/-! A congruence progression of composite Mersenne exponents cannot fit
in the finite repeated-prime valuation budget of the divisor-layer argument. -/

namespace UnitaryFermatSieve

/-- Each distinct composite exponent from a prime-power layer costs a unit. -/
def Budget (B q e h : ℕ) : Prop :=
  ∀ I : Finset ℕ, (∀ j ∈ I, j < e ∧ ¬(B*q^j+1).Prime) → I.card ≤ h

theorem periodic_bound {B q e h L start period : ℕ}
    (budget : Budget B q e h) (pos : 0 < period) (modulus : 1 < L)
    (seed : L ∣ B*q^start+1) (proper : L < B*q^start+1)
    (cycle : q^period ≡ 1 [MOD L]) (base : 0 < q) :
    e ≤ start+period*h := by
  classical
  by_contra! large
  let f (t : ℕ) := start+period*t
  have inject : Function.Injective f := by
    intro t u eq
    apply Nat.eq_of_mul_eq_mul_left pos
    exact Nat.add_left_cancel eq
  let I := (Finset.range (h+1)).image f
  have cardI : I.card=h+1 := by
    dsimp [I]
    rw [Finset.card_image_of_injective _ inject,Finset.card_range]
  have caps := budget I (by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
    have t_le : t≤h := by have := Finset.mem_range.mp ht; omega
    have bounded := Nat.mul_le_mul_left period t_le
    refine ⟨by dsimp [f]; omega,?_⟩
    have modpow : q^(period*t) ≡ 1 [MOD L] := by
      simpa only [pow_mul,one_pow] using cycle.pow t
    have md : B*q^(f t)+1 ≡ B*q^start+1 [MOD L] := by
      dsimp [f]; rw [pow_add,←mul_assoc]
      simpa only [mul_one] using (modpow.mul_left (B*q^start)).add_right 1
    have divides : L ∣ B*q^(f t)+1 := (Nat.modEq_zero_iff_dvd.mp
      (md.trans (Nat.modEq_zero_iff_dvd.mpr seed)))
    have monotone := Nat.mul_le_mul_left B (Nat.pow_le_pow_right base (show start ≤ f t by
      dsimp [f]; omega))
    intro prime
    rcases (Nat.dvd_prime prime).mp divides with equal | equal <;> omega)
  omega

/-- In a field the unique nontrivial square root of one is minus one. -/
private theorem negative_power {K : Type*} [Field K] {x : K} (nontrivial : x ≠ 1)
    (k : ℕ) (closes : x^(2^k)=1) : ∃ j < 2^k, x^j = -1 := by
  induction k with
  | zero => exact False.elim (nontrivial (by simpa using closes))
  | succ k ih =>
    rw [pow_succ,pow_mul] at closes
    rcases sq_eq_one_iff.mp closes with again | negative
    · obtain ⟨j,lt,eq⟩ := ih again
      exact ⟨j,lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),eq⟩
    · refine ⟨2^k,?_,negative⟩
      rw [pow_succ]
      have := Nat.one_le_two_pow (n:=k)
      omega

/-- For any prime modulus, high multiplicity forces q into a subgroup
of order dividing w, after removing a power of two from p-1. -/
theorem subgroup_residue {B q e h p k w : ℕ} (budget : Budget B q e h)
    (prime : p.Prime) (group_size : p-1=w*2^k) (small : p < B)
    (binary : B ≡ 1 [MOD p]) (base : 0 < q)
    (many : (h+1)*(p-1) ≤ e) : p ∣ q ∨ q^w ≡ 1 [MOD p] := by
  let _ : Fact p.Prime := ⟨prime⟩
  by_cases zero : p ∣ q
  · exact Or.inl zero
  right
  by_contra different
  have nz : (q : ZMod p) ≠ 0 := fun eq => zero ((ZMod.natCast_eq_zero_iff _ _).mp eq)
  have ne : (q : ZMod p)^w ≠ 1 := fun eq => different
    ((ZMod.natCast_eq_natCast_iff (q^w) 1 p).mp (by simpa only [Nat.cast_pow,Nat.cast_one] using eq))
  have cycle := ZMod.pow_card_sub_one_eq_one nz
  have closes : ((q:ZMod p)^w)^(2^k)=1 := by rw [←pow_mul,←group_size]; exact cycle
  obtain ⟨i,lt,minus⟩ := negative_power ne k closes
  let j := w*i
  have wp : 0<w := by
    by_contra! h
    rw [show w=0 by omega,zero_mul] at group_size
    have := prime.two_le
    omega
  have lowj : j<p-1 := by rw [group_size]; exact Nat.mul_lt_mul_of_pos_left lt wp
  have power : (q:ZMod p)^j = -1 := by simpa [j,pow_mul] using minus
  have castB : (B : ZMod p)=1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff B 1 p).mpr binary
  have seed : p ∣ B*q^j+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast
    rw [castB,power]
    simp)
  have periodic : q^(p-1) ≡ 1 [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact cycle)
  have proper : p < B*q^j+1 := by
    have lo := Nat.mul_le_mul_left B (Nat.one_le_pow j q base)
    omega
  have bound := periodic_bound budget (by have := prime.two_le; omega : 0<p-1)
    prime.one_lt seed proper periodic base
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm h (p-1)] at many
  omega

/-- For a Fermat prime the subgroup has only one element. -/
theorem fermat_residue {B q e h p k : ℕ} (budget : Budget B q e h)
    (prime : p.Prime) (fermat : p-1=2^k) (small : p < B)
    (binary : B ≡ 1 [MOD p]) (base : 0 < q)
    (many : (h+1)*(p-1) ≤ e) : p ∣ q ∨ q ≡ 1 [MOD p] := by
  simpa using subgroup_residue budget prime (w:=1) (k:=k)
    (by simpa using fermat) small binary base many

/-- The five Fermat primes through 65537 account for a modulus of 2^32-1.
An odd prime in the unit class first occurs at 22 times that modulus plus one. -/
theorem least_unit_prime {q : ℕ} (prime : q.Prime) (cong : q % 4294967295 = 1) :
    94489280491 ≤ q := by
  have divide := Nat.mod_add_div q 4294967295
  rw [cong] at divide
  by_contra! small
  let k := q/4294967295
  have eq : q=1+4294967295*k := by dsimp [k]; omega
  have bound : k≤21 := by omega
  have cover : ∀ t ∈ Finset.range 22, t=0 ∨
      ∃ d ∈ ([2,7,5113,37,13,31,83,62549,11,43] : List ℕ),
        1<d ∧ d<1+4294967295*t ∧ (1+4294967295*t)%d=0 := by
    decide +kernel
  rcases cover k (Finset.mem_range.mpr (by omega)) with zero | ⟨d,_,lo,hi,modulo⟩
  · have qone : q=1 := by omega
    have := prime.two_le
    omega
  · rw [←eq] at hi modulo
    rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero modulo) with equal | equal <;> omega

end UnitaryFermatSieve
