import UnitaryPrimeMultiplicity

/-! A primitive root gives a short composite progression at every dyadic level. -/

namespace UnitaryPrimitiveRootSieve

open UnitaryLayerBudget UnitaryPrimeMultiplicity UnitaryFermatSieve
open scoped ArithmeticFunction.Omega

/-- The exponent bound holds whenever q is a primitive root of a smaller
odd prime p, independently of v₂(v₂(n)). -/
theorem primitive_bound {n q p e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (qp : q.Prime) (qodd : q≠2) (pr : p.Prime) (odd : p≠2) (lt : p<q)
    (gen : IsPrimitiveRoot (q:ZMod p) (p-1)) (div : q^e ∣ n.factorization 2) :
    e ≤ (Ω (oddCore n)+1)*(p-1) := by
  let _ : Fact p.Prime := ⟨pr⟩
  have pos : 0<p-1 := by have := pr.two_le; omega
  let _ : NeZero (p-1) := ⟨pos.ne'⟩
  obtain ⟨z,eq⟩ := div
  have apos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)
  have znz : z≠0 := by rintro rfl; simp [eq] at apos
  obtain ⟨s,v,vo,hz⟩ := Nat.exists_eq_two_pow_mul_odd znz
  have shape : n.factorization 2=2^s*q^e*v := by rw [eq,hz]; ring
  have budget := budget_of_unitary hn shape vo (qp.odd_of_ne_two qodd) qp.two_le
    (Nat.one_le_two_pow (n:=s))
  have two : (2:ZMod p)≠0 := by
    intro zero
    exact odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)))
  let B := (2:ZMod p)^s
  have bn : B≠0 := pow_ne_zero _ two
  have target : -(B⁻¹)≠0 := neg_ne_zero.mpr (inv_ne_zero bn)
  obtain ⟨i,_,eqi⟩ := gen.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one target)
  have mon := Nat.mul_le_mul_right q (Nat.one_le_two_pow (n:=s))
  apply prime_witness budget pr (gen.ne_zero pos.ne') (by omega) qp.pos
  refine ⟨i+(p-1),by omega,?_⟩
  rw [pow_add,gen.pow_eq_one,mul_one,eqi,Nat.cast_pow]
  change B * -B⁻¹ = -1
  rw [mul_neg,mul_inv_cancel₀ bn]

end UnitaryPrimitiveRootSieve
