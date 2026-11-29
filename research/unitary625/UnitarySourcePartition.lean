import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring

/-! Partition the simple odd primes of a unitary divisor identity by their sources. -/

namespace UnitarySourcePartition

open Finset
open scoped ArithmeticFunction.Omega

/-- Each source absorbs a disjoint group of simple primes. Its remaining
factor is integral, and the product of all remaining factors is exactly D. -/
theorem partition {I : Type*} [Fintype I] (P : Finset ℕ) (C : I → ℕ) {D : ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (∏ i, C i) * (∏ p ∈ P, (p+1)) = D * ∏ p ∈ P, p) :
    ∃ (T : I → Finset ℕ) (Z : I → ℕ),
      (∀ i, T i ⊆ P) ∧ (∀ p ∈ P, ∃! i, p ∈ T i) ∧
      (∀ i, C i * (∏ p ∈ T i, (p+1)) = Z i * ∏ p ∈ T i, p) ∧
      (∏ i, Z i) = D := by
  classical
  induction P using Finset.induction_on_max generalizing C with
  | empty =>
    exact ⟨fun _ => ∅, C, by simp, by simp, by simp, by simpa using balance⟩
  | insert p P above ih =>
    have fresh : p ∉ P := fun h => (Nat.lt_irrefl p) (above p h)
    obtain ⟨prime,odd⟩ := primes p (mem_insert_self ..)
    have entries (r : ℕ) (hr : r ∈ P) := primes r (mem_insert_of_mem hr)
    rw [prod_insert fresh, prod_insert fresh] at balance
    have missing (r : ℕ) (hr : r ∈ P) : ¬ p ∣ r+1 := by
      intro dvd
      have lt := above r hr
      have le := Nat.le_of_dvd (Nat.succ_pos r) dvd
      have hp := prime.eq_two_or_odd
      have ht := (entries r hr).1.eq_two_or_odd
      have rp := (entries r hr).2
      omega
    have divides : p ∣ (∏ i, C i) * ((p+1)*(∏ r ∈ P,(r+1))) :=
      balance ▸ dvd_mul_of_dvd_right (dvd_mul_right p _) _
    have root : p ∣ ∏ i, C i := by
      rcases prime.dvd_mul.mp divides with hd | hd
      · exact hd
      rcases prime.dvd_mul.mp hd with hd | hd
      · have := Nat.dvd_sub hd (dvd_refl p)
        exact False.elim (prime.not_dvd_one (by simpa using this))
      · obtain ⟨r,hr,hd⟩ := (prime.prime.dvd_finsetProd_iff _).mp hd
        exact False.elim (missing r hr hd)
    obtain ⟨i,_,k,hk⟩ := (prime.prime.dvd_finsetProd_iff _).mp root
    let C' := Function.update C i (k*(p+1))
    have moved : (∏ j,C' j)*p = (∏ j,C j)*(p+1) := by
      rw [show (∏ j,C' j) = k*(p+1)*∏ j ∈ univ.erase i,C j by
        simpa [C',Finset.sdiff_singleton_eq_erase] using
          (prod_update_of_mem (mem_univ i) C (k*(p+1)))]
      rw [←mul_prod_erase univ C (mem_univ i),hk]
      ring
    have smaller : (∏ j,C' j)*(∏ r ∈ P,(r+1)) = D*∏ r ∈ P,r := by
      apply Nat.eq_of_mul_eq_mul_left prime.pos
      calc p*((∏ j,C' j)*(∏ r ∈ P,(r+1))) =
            ((∏ j,C' j)*p)*(∏ r ∈ P,(r+1)) := by ring
        _ = (∏ j,C j)*((p+1)*(∏ r ∈ P,(r+1))) := by rw [moved]; ring
        _ = D*(p*(∏ r ∈ P,r)) := balance
        _ = p*(D*∏ r ∈ P,r) := by ring
    obtain ⟨U,Z,sub,part,eq,total⟩ := ih C' entries smaller
    let T := Function.update U i (insert p (U i))
    have memT (j : I) (q : ℕ) : q ∈ T j ↔ q ∈ U j ∨ (j=i ∧ q=p) := by
      by_cases hj : j=i
      · subst j; simp [T,or_comm]
      · simp [T,hj]
    refine ⟨T,Z,?_,?_,?_,total⟩
    · intro j q hq
      rcases (memT j q).mp hq with h | ⟨_,rfl⟩
      · exact mem_insert_of_mem (sub j h)
      · exact mem_insert_self ..
    · intro q hq
      rcases mem_insert.mp hq with same | hq
      · subst q
        exact ⟨i,(memT i p).mpr (Or.inr ⟨rfl,rfl⟩),fun j hj =>
          ((memT j p).mp hj).elim (fun h => False.elim (fresh (sub j h))) And.left⟩
      · obtain ⟨j,hj,only⟩ := part q hq
        exact ⟨j,(memT j q).mpr (Or.inl hj),fun t ht =>
          only t (((memT t q).mp ht).elim id (fun h => False.elim (fresh (h.2 ▸ hq))))⟩
    · intro j
      by_cases hj : j=i
      · subst j
        have prev := eq i
        simp [C'] at prev
        have newp : p ∉ U i := fun h => fresh (sub i h)
        simp only [T,Function.update_self,prod_insert newp,hk]
        calc p*k*((p+1)*(∏ r ∈ U i,(r+1))) = p*(k*(p+1)*(∏ r ∈ U i,(r+1))) := by ring
          _ = Z i*(p*∏ r ∈ U i,r) := by rw [prev]; ring
      · simpa [C',T,Function.update_of_ne hj] using eq j

private theorem prod_odd_part {I : Type*} (S : Finset I) (Z : I → ℕ) :
    ordCompl[2] (∏ i ∈ S,Z i) = ∏ i ∈ S,ordCompl[2] (Z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp only [prod_insert hi,Nat.ordCompl_mul,ih]

/-- After removing powers of two, the remaining budgets multiply to c.
Their numbers of prime factors, counted with multiplicity, add to Ω(c). -/
theorem odd_budget {I : Type*} [Fintype I] {Z : I → ℕ} {a c : ℕ}
    (odd : Odd c) (total : (∏ i,Z i)=2^a*c) :
    (∏ i,ordCompl[2] (Z i))=c ∧ (∑ i,Ω (ordCompl[2] (Z i)))=Ω c := by
  have prod : (∏ i,ordCompl[2] (Z i))=c := by
    rw [←prod_odd_part,total,Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two odd.not_two_dvd_nat]
  refine ⟨prod,?_⟩
  let f (i : I) := ordCompl[2] (Z i)
  have nc : c ≠ 0 := by obtain ⟨k,hk⟩ := odd; omega
  have nz : (∏ i,f i) ≠ 0 := prod ▸ nc
  have add (S : Finset I) (good : (∏ i ∈ S,f i) ≠ 0) :
      (∑ i ∈ S,Ω (f i))=Ω (∏ i ∈ S,f i) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [prod_insert hi] at good
      have g := mul_ne_zero_iff.mp good
      rw [sum_insert hi,prod_insert hi,ArithmeticFunction.cardFactors_mul g.1 g.2,ih g.2]
  exact (add univ nz).trans (congrArg ArithmeticFunction.cardFactors prod)

/-- If a component has a power of two as its remaining factor, every odd
prime supplied by a successor belongs to the component, with a unique supplier. -/
theorem dyadic_closed {C t : ℕ} {T : Finset ℕ}
    (entries : ∀ p ∈ T,p.Prime ∧ p ≠ 2)
    (balance : C*(∏ r ∈ T,(r+1))=2^t*∏ r ∈ T,r) :
    (∀ r ∈ T,∀ q,q.Prime → q ≠ 2 → q ∣ r+1 → q ∈ T) ∧
    (∀ q ∈ T,∀ r ∈ T,∀ s ∈ T,q ∣ r+1 → q ∣ s+1 → r=s) := by
  classical
  have cop {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : q.Coprime (2^t) :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr h2).pow_right t
  constructor
  · intro r hr q prime h2 hd
    have d := (hd.trans (dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left C
    rw [balance] at d
    obtain ⟨p,hp,hqp⟩ := (prime.prime.dvd_finsetProd_iff _).mp ((cop prime h2).dvd_of_dvd_mul_left d)
    exact (Nat.prime_dvd_prime_iff_eq prime (entries p hp).1).mp hqp ▸ hp
  · intro q hq r hr s hs h1 h2
    by_contra different
    have subset : ({r,s} : Finset ℕ) ⊆ T := by
      intro x hx
      rcases mem_insert.mp hx with h | h
      · exact h ▸ hr
      · exact (mem_singleton.mp h) ▸ hs
    have d := prod_dvd_prod_of_subset {r,s} T (fun p : ℕ => p+1) subset
    rw [prod_pair different] at d
    have whole := ((mul_dvd_mul h1 h2).trans d).mul_left C
    rw [balance] at whole
    obtain ⟨pr,odd⟩ := entries q hq
    have bad := ((cop pr odd).mul_left (cop pr odd)).dvd_of_dvd_mul_left whole
    have sf : Squarefree (∏ p ∈ T,p) := Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp r hr ne => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (entries p hp).1 (entries r hr).1).mpr ne)) (fun p hp => (entries p hp).1.squarefree)
    exact Nat.squarefree_iff_prime_squarefree.mp sf q pr bad

end UnitarySourcePartition
