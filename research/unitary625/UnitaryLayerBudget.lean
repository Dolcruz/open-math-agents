import UnitaryGeometricTail
import UnitarySourcePartition
import UnitaryFermatSieve

/-! Composite Mersenne exponents in the geometric layers of a unitary perfect number. -/

namespace UnitaryLayerBudget

open Finset UnitarySourcePartition
open scoped ArithmeticFunction.Omega

private theorem abundance {T : Finset ℕ} (hT : ∀ p ∈ T,p.Prime) :
    (∏ p ∈ T,(1+1/(p:ℚ))) =
    ((∏ p ∈ T,(p+1) : ℕ):ℚ)/((∏ p ∈ T,p : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have pos : (0:ℚ)<p := by exact_mod_cast (hT p hp).pos
  field_simp

/-- Each geometric quotient at a composite Mersenne exponent consumes an
odd prime factor of its integral remainder. -/
theorem charged {T : Finset ℕ} {C Z m u : ℕ}
    (primes : ∀ p ∈ T,p.Prime ∧ p ≠ 2)
    (balance : C*(∏ p ∈ T,(p+1))=Z*∏ p ∈ T,p)
    (ab : (∏ p ∈ T,(1+1/(p:ℚ)))<2)
    (eq : 2^(m*u)+1=(2^m+1)*C)
    (large : 3 ≤ m) (composite : ¬(m+1).Prime)
    (hu : 2 ≤ u) (nz : Z ≠ 0) : 1 ≤ Ω (ordCompl[2] Z) := by
  by_contra! low
  have pos := Nat.ordCompl_pos 2 nz
  have ho : ordCompl[2] Z=1 := by
    by_contra hn
    have := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1<ordCompl[2] Z by omega)
    omega
  let t := Z.factorization 2
  have dz : Z=2^t := by
    have fact := Nat.ordProj_mul_ordCompl_eq_self Z 2
    rw [ho,mul_one] at fact
    exact fact.symm
  rw [dz] at balance
  obtain ⟨closed,unique⟩ := dyadic_closed primes balance
  let A : ℚ := ∏ p ∈ T,(1+1/(p:ℚ))
  have obs : A ≠ 1 / GeometricQuotient.corr m u := by
    rw [GeometricQuotient.reciprocal]
    exact ForestMersenneTail.no_zero_forest composite large hu T primes closed unique
  have big : 1 ≤ A := Finset.one_le_prod (fun p _ =>
    le_add_of_nonneg_right (show (0:ℚ)≤1/p by positivity))
  have prodpos : 0<∏ p ∈ T,p := Finset.prod_pos (fun p hp => (primes p hp).1.pos)
  have raw : A * (C:ℚ) = 2^t := by
    dsimp only [A]
    rw [abundance (fun p hp => (primes p hp).1)]
    have eqQ : (C:ℚ)*((∏ p ∈ T,(p+1) : ℕ):ℚ) =
        (2:ℚ)^t*((∏ p ∈ T,p : ℕ):ℚ) := by exact_mod_cast balance
    have posQ : ((∏ p ∈ T,p : ℕ):ℚ) ≠ 0 := by exact_mod_cast prodpos.ne'
    field_simp
    linarith only [eqQ]
  have vv : A*GeometricQuotient.corr m u*(2:ℚ)^(m*u-m) = 2^t := by
    rw [mul_assoc,←GeometricQuotient.step_scalar hu eq]
    exact raw
  have bounds := GeometricQuotient.corr_bounds large hu
  exact obs (eq_reciprocal_of_dyadic big ab (by linarith [bounds.1]) bounds.2 vv)

private def block (m q : ℕ) := (2^(m*q)+1)/(2^m+1)

private theorem block_eq (m : ℕ) {q : ℕ} (odd : Odd q) :
    2^(m*q)+1=(2^m+1)*block m q := by
  obtain ⟨v,hv⟩ := GeometricQuotient.extract_step m odd
  simp [block,hv]

private theorem telescope (B : ℕ) {q : ℕ} (odd : Odd q) (e : ℕ) :
    (2^B+1)*(∏ j ∈ range e,block (B*q^j) q) = 2^(B*q^e)+1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [prod_range_succ,←mul_assoc,ih,pow_succ,←mul_assoc,←block_eq _ odd]

/-- The repeated odd core limits the number of composite exponents among
all quasi-geometric stages between B and B q^e. -/
theorem budget_from_balance {a B q e v H c : ℕ} {P : Finset ℕ}
    (pe : ∀ p ∈ P,p.Prime ∧ p ≠ 2) (oddCore : Odd c) (coreLe : c ≤ H)
    (E : ((2^a+1)*H)*(∏ p ∈ P,(p+1))=2^(a+1)*c*(∏ p ∈ P,p))
    (av : a=(B*q^e)*v) (vo : Odd v) (qo : Odd q) (qp : 2≤q)
    (bp : 1≤B) : UnitaryFermatSieve.Budget B q e (Ω c) := by
  classical
  obtain ⟨R,hR⟩ := GeometricQuotient.extract_step (B*q^e) vo
  rw [←av] at hR
  let C : Fin (e+1) → ℕ := Fin.cons (H*R*(2^B+1)) (fun j : Fin e => block (B*q^j.val) q)
  have source : (∏i,C i)=(2^a+1)*H := by
    rw [Fin.prod_univ_succ]
    simp only [C,Fin.cons_zero,Fin.cons_succ]
    rw [Fin.prod_univ_eq_prod_range (fun j => block (B*q^j) q),mul_assoc,
      telescope B qo e,hR]
    ring
  obtain ⟨T,Z,sub,_,eq,total⟩ := partition P C pe (source ▸ E)
  have cap := (odd_budget oddCore total).2
  have cp : 0<c := by obtain ⟨k,hk⟩ := oddCore; omega
  have nz (i : Fin (e+1)) : Z i ≠ 0 := by
    intro zero
    have := Finset.prod_eq_zero (mem_univ i) zero
    rw [total] at this
    exact (Nat.mul_pos (by positivity) cp).ne' this
  have allab : (∏ p ∈ P,(1+1/(p:ℚ)))<2 := by
    have pp : 0<∏ p ∈ P,p := prod_pos fun p hp => (pe p hp).1.pos
    rw [abundance (fun p hp => (pe p hp).1)]
    apply (div_lt_iff₀ (by exact_mod_cast pp)).mpr
    suffices hn : (∏ p ∈ P,(p+1))<2*(∏ p ∈ P,p) by exact_mod_cast hn
    by_contra! h
    have s : 2^(a+1)*c<(2^a+1)*H*2 := by
      rw [pow_succ]
      nlinarith only [Nat.mul_le_mul_left (2^a) coreLe,coreLe,cp]
    have hl := Nat.mul_lt_mul_of_pos_right s pp
    have hr := Nat.mul_le_mul_left ((2^a+1)*H) h
    rw [E] at hr
    nlinarith only [hl,hr]
  let cost (i : Fin (e+1)) := Ω (ordCompl[2] (Z i))
  intro J hJ
  let f : (↑J : Type) ↪ Fin (e+1) :=
    ⟨fun j => (⟨j.val,(hJ j.val j.property).1⟩ : Fin e).succ,
      fun j k eq => Subtype.ext (Nat.succ.inj (congrArg Fin.val eq))⟩
  have positive (i : Fin (e+1)) (hi : i ∈ univ.map f) : 1 ≤ cost i := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    let m := B*q^j.val
    have bound := hJ j.val j.property
    have ample : 1 ≤ m := by
      have := Nat.mul_le_mul_left B (Nat.one_le_pow j.val q (by omega))
      dsimp [m]; omega
    have big : 3 ≤ m := by
      by_contra! lt
      have comp : ¬(m+1).Prime := bound.2
      have cases : m=1 ∨ m=2 := by omega
      rcases cases with h | h <;> rw [h] at comp <;> norm_num at comp
    apply charged (C:=C (f j)) (m:=m) (u:=q) (fun p hp => pe p (sub _ hp)) (eq _)
    · exact (prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => 1+1/(p:ℚ)) (sub _)
        (fun p _ => by positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))).trans_lt allab
    · have cc (k : Fin e) : C k.succ = block (B*q^k.val) q := Fin.cons_succ ..
      rw [show C (f j)=block m q from cc ⟨j.val,bound.1⟩]
      exact block_eq m qo
    · exact big
    · exact bound.2
    · exact qp
    · exact nz _
  have count : (univ.map f).card≤∑ i,cost i := calc
    (univ.map f).card = ∑ _ ∈ univ.map f,(1:ℕ) := by simp
    _ ≤ ∑ i ∈ univ.map f,cost i := sum_le_sum positive
    _ ≤ ∑ i,cost i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  simpa [cost,cap] using count

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance two_dvd_of_isUnitaryPerfect)

/-- Product of the exact prime powers at the repeated odd primes of n. -/
def oddCore (n : ℕ) : ℕ :=
  ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => 1<n.factorization r),p^n.factorization p

/-- The composite-exponent budget holds for every unitary perfect number,
at every positive base B for which a = B q^e v with odd v. -/
theorem budget_of_unitary {n B q e v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (av : n.factorization 2=B*q^e*v) (vo : Odd v) (qo : Odd q) (qp : 2≤q)
    (bp : 1≤B) : UnitaryFermatSieve.Budget B q e (Ω (oddCore n)) := by
  classical
  let S := n.primeFactors.erase 2
  let N := S.filter (fun r => 1<n.factorization r)
  let P := S.filter (fun r => r ∉ N)
  have entries (r : ℕ) (hr : r ∈ S) : r.Prime ∧ r≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase hr),ne_of_mem_erase hr⟩
  have hs (r : ℕ) (hr : r ∈ n.primeFactors) (h2 : r≠2) (hN : r∉N) :
      n.factorization r=1 := by
    have val := (Nat.mem_primeFactors.mp hr).1.factorization_pos_of_dvd hn.2.ne' (Nat.mem_primeFactors.mp hr).2.1
    have hS : r∈S := mem_erase.mpr ⟨h2,hr⟩
    have : ¬ 1<n.factorization r := fun h => hN (mem_filter.mpr ⟨hS,h⟩)
    omega
  have bal := kernel_balance hn (two_dvd_of_isUnitaryPerfect hn) hs
  have cut : S.filter (fun r => r∈N)=N := by
    ext r
    simp [N]
  change (2^n.factorization 2+1)*(∏ z ∈ S.filter (fun r => r∈N), (1+z^n.factorization z))*
      (∏ p ∈ P,(p+1)) = 2^(n.factorization 2+1)*(∏ z ∈ S.filter (fun r => r∈N),z^n.factorization z)*
      ∏ p ∈ P,p at bal
  rw [cut] at bal
  have odd : Odd (oddCore n) := by
    change Odd (∏p ∈ N,p^n.factorization p)
    apply Finset.prod_induction _ (fun x : ℕ => Odd x) (fun _ _ => Odd.mul) (by decide)
    intro p hp
    obtain ⟨pr,h2⟩ := entries p (mem_filter.mp hp).1
    exact (pr.odd_of_ne_two h2).pow
  exact budget_from_balance (fun p hp => entries p (mem_filter.mp hp).1) odd
    (Finset.prod_le_prod' (fun p (_ : p∈N) => Nat.le_add_left _ 1)) bal av vo qo qp bp

end UnitaryLayerBudget
