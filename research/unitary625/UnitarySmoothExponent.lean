import UnitaryPrimeMultiplicity

/-! Finiteness when the repeated-prime count, dyadic level, and
prime bases of the binary exponent are bounded. -/

namespace UnitarySmoothExponent

open Finset UnitaryLayerBudget UnitaryPrimeMultiplicity
open OMA.R_Erdos1052_erdos_1052_R1 (card_primeFactors_le finite_card_primeFactors)
open scoped ArithmeticFunction.Omega

/-- The odd prime bases can range freely in Q, with no hypothesis on
their multiplicities. -/
theorem finite_slice (H S : ℕ) (Q : Finset ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ Ω (oddCore n) ≤ H ∧
      (n.factorization 2).factorization 2 ≤ S ∧
      (n.factorization 2).primeFactors ⊆ insert 2 Q}.Finite := by
  classical
  let U := insert 2 Q
  let cap (q : ℕ) := if q=2 then S else (H+1)*(q+2^(2^((q-1).factorization 2))-1)
  let A := ∏ q ∈ U,(q+1)^cap q
  refine ((Set.finite_Iic (A+2)).biUnion (fun k _ => finite_card_primeFactors k)).subset ?_
  rintro n ⟨hn,core,dyadic,support⟩
  let a := n.factorization 2
  have ap : 0<a := Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)
  have exponent (q : ℕ) (hq : q∈a.primeFactors) : a.factorization q ≤ cap q := by
    by_cases two : q=2
    · subst q; simpa [cap] using dyadic
    · obtain ⟨prime,_,_⟩ := Nat.mem_primeFactors.mp hq
      have bound := multiplicity hn prime two (Nat.ordProj_dvd a q)
      exact (by simpa [cap,two] using bound.trans (Nat.mul_le_mul_right _
        (Nat.add_le_add_right core 1)))
  have limit : a≤A := calc
    a = ∏q ∈ a.primeFactors,q^a.factorization q :=
      (OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self ap.ne').symm
    _ ≤ ∏q ∈ a.primeFactors,(q+1)^cap q := prod_le_prod' (fun q hq =>
      (Nat.pow_le_pow_left (Nat.le_succ q) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos q) (exponent q hq)))
    _ ≤ A := prod_le_prod_of_subset_of_one_le support (fun _ _ => Nat.zero_le _)
      (fun q _ _ => Nat.one_le_pow _ _ (Nat.succ_pos q))
  have size := card_primeFactors_le hn
  rw [←n.factorization_def Nat.prime_two] at size
  exact Set.mem_biUnion (x:=n.primeFactors.card) (Set.mem_Iic.mpr
    (size.trans (Nat.add_le_add_right limit 2))) ⟨hn,rfl⟩

/-- The full conjecture is equivalent to jointly bounding these three
parameters. No bound on the odd-prime multiplicities is assumed. -/
theorem finiteness_criterion :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔
      ∃ (H S : ℕ) (Q : Finset ℕ), ∀ n, Erdos1052.IsUnitaryPerfect n →
        Ω (oddCore n) ≤ H ∧ (n.factorization 2).factorization 2 ≤ S ∧
        (n.factorization 2).primeFactors ⊆ insert 2 Q := by
  classical
  let F := {n : ℕ | Erdos1052.IsUnitaryPerfect n}
  constructor
  · intro fin
    change F.Finite at fin
    obtain ⟨H,hH⟩ := (fin.image (fun n => Ω (oddCore n))).bddAbove
    obtain ⟨S,hS⟩ := (fin.image (fun n : ℕ => (n.factorization 2).factorization 2)).bddAbove
    let Q := fin.toFinset.biUnion (fun n => (n.factorization 2).primeFactors)
    refine ⟨H,S,Q,?_⟩
    intro n hn
    refine ⟨hH ⟨n,hn,rfl⟩,hS ⟨n,hn,rfl⟩,?_⟩
    intro p hp
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨n,fin.mem_toFinset.mpr hn,hp⟩)
  · rintro ⟨H,S,Q,bounds⟩
    exact (finite_slice H S Q).subset (fun n hn => ⟨hn,bounds n hn⟩)

end UnitarySmoothExponent
