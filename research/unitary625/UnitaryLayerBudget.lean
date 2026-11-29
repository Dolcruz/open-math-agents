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

/-- No closed set of simple odd primes can attain the Euler factor for this stage. -/
def Obstructed (m u : ℕ) : Prop :=
  ∀ (Q : Finset ℕ), (∀ p ∈ Q,p.Prime ∧ p≠2) →
    (∀ p ∈ Q,∀ q,q.Prime → q≠2 → q ∣ p+1 → q∈Q) →
    (∀ q ∈ Q,∀ p ∈ Q,∀ r ∈ Q,q∣p+1 → q∣r+1 → p=r) →
    (∏p ∈ Q,(1+1/(p:ℚ))) ≠ (1+1/(2:ℚ)^m)/(1+1/((2:ℚ)^m)^u)

/-- Composite successors exclude every dyadically closed component. -/
theorem obstruction_of_composite {m u : ℕ} (composite : ¬(m+1).Prime)
    (large : 3 ≤ m) (hu : 2 ≤ u) : Obstructed m u :=
  ForestMersenneTail.no_zero_forest composite large hu

/-- A source that must retain at least one odd prime after cancelling its group. -/
def Charges (C : ℕ) : Prop :=
  ∀ (T : Finset ℕ) (Z : ℕ), (∀ p ∈ T,p.Prime ∧ p ≠ 2) →
    C*(∏ p ∈ T,(p+1))=Z*∏ p ∈ T,p → (∏ p ∈ T,(1+1/(p:ℚ)))<2 →
    Z ≠ 0 → 1 ≤ Ω (ordCompl[2] Z)

theorem charges_of_no_dyadic {C : ℕ}
    (impossible : ∀ (T : Finset ℕ) (t : ℕ), (∀ p ∈ T,p.Prime ∧ p ≠ 2) →
      C*(∏ p ∈ T,(p+1))=2^t*∏ p ∈ T,p →
      (∏ p ∈ T,(1+1/(p:ℚ)))<2 → False) : Charges C := by
  intro T Z primes balance ab nz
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
  exact impossible T t primes balance ab

/-- An obstructed geometric quotient consumes an odd prime factor of its remainder. -/
theorem charged_of_obstruction {T : Finset ℕ} {C Z m u : ℕ}
    (primes : ∀ p ∈ T,p.Prime ∧ p ≠ 2)
    (balance : C*(∏ p ∈ T,(p+1))=Z*∏ p ∈ T,p)
    (ab : (∏ p ∈ T,(1+1/(p:ℚ)))<2)
    (eq : 2^(m*u)+1=(2^m+1)*C)
    (large : 3 ≤ m) (obstructed : Obstructed m u)
    (hu : 2 ≤ u) (nz : Z ≠ 0) : 1 ≤ Ω (ordCompl[2] Z) := by
  apply charges_of_no_dyadic (C:=C) _ T Z primes balance ab nz
  intro T t primes balance ab
  obtain ⟨closed,unique⟩ := dyadic_closed primes balance
  let A : ℚ := ∏ p ∈ T,(1+1/(p:ℚ))
  have obs : A ≠ 1 / GeometricQuotient.corr m u := by
    rw [GeometricQuotient.reciprocal]
    exact obstructed T primes closed unique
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

/-- Each geometric quotient at a composite Mersenne exponent consumes an
odd prime factor of its integral remainder. -/
theorem charged {T : Finset ℕ} {C Z m u : ℕ}
    (primes : ∀ p ∈ T,p.Prime ∧ p ≠ 2)
    (balance : C*(∏ p ∈ T,(p+1))=Z*∏ p ∈ T,p)
    (ab : (∏ p ∈ T,(1+1/(p:ℚ)))<2)
    (eq : 2^(m*u)+1=(2^m+1)*C)
    (large : 3 ≤ m) (composite : ¬(m+1).Prime)
    (hu : 2 ≤ u) (nz : Z ≠ 0) : 1 ≤ Ω (ordCompl[2] Z) := by
  exact charged_of_obstruction primes balance ab eq large
    (obstruction_of_composite composite large hu) hu nz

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

/-- Simultaneous positive costs add across a product of distinct sources. -/
theorem count_costs {I : Type*} [Fintype I] {a H c : ℕ} {P : Finset ℕ}
    (pe : ∀ p ∈ P,p.Prime ∧ p ≠ 2) (oddCore : Odd c) (coreLe : c ≤ H)
    (E : ((2^a+1)*H)*(∏ p ∈ P,(p+1))=2^(a+1)*c*(∏ p ∈ P,p))
    (C : I → ℕ) (source : (∏i,C i)=(2^a+1)*H)
    (J : Finset I) (stages : ∀ i ∈ J, Charges (C i)) : J.card ≤ Ω c := by
  classical
  obtain ⟨T,Z,sub,_,eq,total⟩ := partition P C pe (source ▸ E)
  have cap := (odd_budget oddCore total).2
  have cp : 0<c := by obtain ⟨k,hk⟩ := oddCore; omega
  have nz (i : I) : Z i ≠ 0 := by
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
  let cost (i : I) := Ω (ordCompl[2] (Z i))
  have positive (i : I) (hi : i ∈ J) : 1 ≤ cost i := by
    apply stages i hi (T i) (Z i) (fun p hp => pe p (sub _ hp)) (eq i) _ (nz i)
    exact (prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => 1+1/(p:ℚ)) (sub i)
      (fun p _ => by positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))).trans_lt allab
  calc J.card = ∑ _ ∈ J,(1:ℕ) := by simp
       _ ≤ ∑ i ∈ J,cost i := sum_le_sum positive
       _ ≤ ∑ i,cost i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
       _ = Ω c := cap

/-- Any collection of disjoint geometric quotients that exclude a closed group consumes one unit of the odd core per quotient. -/
theorem geometric_factors_of_obstruction {I : Type*} [Fintype I] {a H c : ℕ} {P : Finset ℕ}
    (pe : ∀ p ∈ P,p.Prime ∧ p ≠ 2) (oddCore : Odd c) (coreLe : c ≤ H)
    (E : ((2^a+1)*H)*(∏ p ∈ P,(p+1))=2^(a+1)*c*(∏ p ∈ P,p))
    (C : I → ℕ) (source : (∏i,C i)=(2^a+1)*H)
    (J : Finset I) (stages : ∀ i ∈ J, ∃ m u : ℕ, 3 ≤ m ∧ Obstructed m u ∧
      2 ≤ u ∧ 2^(m*u)+1=(2^m+1)*C i) : J.card ≤ Ω c := by
  apply count_costs pe oddCore coreLe E C source J
  intro i hi T Z pr bal ab nz
  obtain ⟨m,u,large,obs,hu,eq⟩ := stages i hi
  exact charged_of_obstruction pr bal ab eq large obs hu nz

/-- Any collection of disjoint geometric quotients whose starting
exponents have composite successors consumes one unit of the odd core per quotient. -/
theorem geometric_factors {I : Type*} [Fintype I] {a H c : ℕ} {P : Finset ℕ}
    (pe : ∀ p ∈ P,p.Prime ∧ p ≠ 2) (oddCore : Odd c) (coreLe : c ≤ H)
    (E : ((2^a+1)*H)*(∏ p ∈ P,(p+1))=2^(a+1)*c*(∏ p ∈ P,p))
    (C : I → ℕ) (source : (∏i,C i)=(2^a+1)*H)
    (J : Finset I) (stages : ∀ i ∈ J, ∃ m u : ℕ, 3 ≤ m ∧ ¬(m+1).Prime ∧
      2 ≤ u ∧ 2^(m*u)+1=(2^m+1)*C i) : J.card ≤ Ω c := by
  apply geometric_factors_of_obstruction pe oddCore coreLe E C source J
  intro i hi
  obtain ⟨m,u,large,comp,hu,eq⟩ := stages i hi
  exact ⟨m,u,large,obstruction_of_composite comp large hu,hu,eq⟩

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
  intro J hJ
  let f : (↑J : Type) ↪ Fin (e+1) :=
    ⟨fun j => (⟨j.val,(hJ j.val j.property).1⟩ : Fin e).succ,
      fun j k eq => Subtype.ext (Nat.succ.inj (congrArg Fin.val eq))⟩
  have cost := geometric_factors pe oddCore coreLe E C source (univ.map f) (by
    intro i hi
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
    refine ⟨m,q,big,bound.2,qp,?_⟩
    have cc (k : Fin e) : C k.succ = block (B*q^k.val) q := Fin.cons_succ ..
    rw [show C (f j)=block m q from cc ⟨j.val,bound.1⟩]
    exact block_eq m qo)
  simpa using cost

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance two_dvd_of_isUnitaryPerfect)

/-- Product of the exact prime powers at the repeated odd primes of n. -/
def oddCore (n : ℕ) : ℕ :=
  ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => 1<n.factorization r),p^n.factorization p

private theorem balance_of_unitary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∃ (P : Finset ℕ) (H : ℕ), (∀ p ∈ P,p.Prime ∧ p ≠ 2) ∧ Odd (oddCore n) ∧
      oddCore n ≤ H ∧ ((2^n.factorization 2+1)*H)*(∏ p ∈ P,(p+1))=
        2^(n.factorization 2+1)*oddCore n*(∏ p ∈ P,p) := by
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
  exact ⟨P,_,(fun p hp => entries p (mem_filter.mp hp).1),odd,
    Finset.prod_le_prod' (fun p (_ : p∈N) => Nat.le_add_left _ 1),bal⟩

/-- The composite-exponent budget holds for every unitary perfect number,
at every positive base B for which a = B q^e v with odd v. -/
theorem budget_of_unitary {n B q e v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (av : n.factorization 2=B*q^e*v) (vo : Odd v) (qo : Odd q) (qp : 2≤q)
    (bp : 1≤B) : UnitaryFermatSieve.Budget B q e (Ω (oddCore n)) := by
  obtain ⟨_,_,pe,odd,le,bal⟩ := balance_of_unitary hn
  exact budget_from_balance pe odd le bal av vo qo qp bp

/-- Any finite product of charged factors dividing the binary successor
gives a lower bound on the repeated odd core. -/
theorem count_divisors {n N : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (C : Fin N → ℕ) (hC : (∏ i,C i) ∣ 2^n.factorization 2+1)
    (J : Finset (Fin N)) (stages : ∀ i ∈ J, Charges (C i)) : J.card ≤ Ω (oddCore n) := by
  classical
  obtain ⟨P,H,pe,odd,le,bal⟩ := balance_of_unitary hn
  obtain ⟨v,hv⟩ := hC
  let D : Fin (N+1) → ℕ := Fin.cons (v*H) C
  have source : (∏ i,D i)=(2^n.factorization 2+1)*H := by
    rw [Fin.prod_univ_succ]
    simp only [D,Fin.cons_zero,Fin.cons_succ]
    rw [hv]
    ring
  let f : Fin N ↪ Fin (N+1) := ⟨Fin.succ,Fin.succ_injective _⟩
  have cost := count_costs pe odd le bal D source (J.map f) (by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact stages j hj)
  simpa using cost

/-- Given a product dividing the binary successor, each geometric factor at a
closed-group obstruction costs at least one prime factor of the repeated odd core. -/
theorem geometric_divisors_of_obstruction {n N : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (C : Fin N → ℕ) (hC : (∏ i,C i) ∣ 2^n.factorization 2+1)
    (J : Finset (Fin N)) (stages : ∀ i ∈ J, ∃ m u : ℕ, 3 ≤ m ∧ Obstructed m u ∧
      2 ≤ u ∧ 2^(m*u)+1=(2^m+1)*C i) : J.card ≤ Ω (oddCore n) := by
  apply count_divisors hn C hC J
  intro i hi T Z pr bal ab nz
  obtain ⟨m,u,large,obs,hu,eq⟩ := stages i hi
  exact charged_of_obstruction pr bal ab eq large obs hu nz

/-- Given a product dividing the binary successor, each geometric factor at a
composite successor costs at least one prime factor of the repeated odd core. -/
theorem geometric_divisors_of_unitary {n N : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (C : Fin N → ℕ) (hC : (∏ i,C i) ∣ 2^n.factorization 2+1)
    (J : Finset (Fin N)) (stages : ∀ i ∈ J, ∃ m u : ℕ, 3 ≤ m ∧ ¬(m+1).Prime ∧
      2 ≤ u ∧ 2^(m*u)+1=(2^m+1)*C i) : J.card ≤ Ω (oddCore n) := by
  apply geometric_divisors_of_obstruction hn C hC J
  intro i hi
  obtain ⟨m,u,large,comp,hu,eq⟩ := stages i hi
  exact ⟨m,u,large,obstruction_of_composite comp large hu,hu,eq⟩

/-- A chain can use different odd multipliers at each stage. Obstructed stages across the whole chain draw on the same odd-core budget. -/
theorem mixed_chain_of_obstruction {n N v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (m u : ℕ → ℕ) (step : ∀ j < N, Odd (u j) ∧ m (j+1)=m j*u j)
    (top : n.factorization 2=m N*v) (vo : Odd v) (J : Finset (Fin N))
    (good : ∀ j ∈ J, 3 ≤ m j ∧ Obstructed (m j) (u j) ∧ 2 ≤ u j) :
    J.card ≤ Ω (oddCore n) := by
  have tel (k : ℕ) (hk : k ≤ N) :
      (2^m 0+1)*(∏ j ∈ range k,block (m j) (u j))=2^m k+1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := step k (by omega)
      rw [prod_range_succ,←mul_assoc,ih (by omega),h.2,←block_eq _ h.1]
  obtain ⟨v',hv'⟩ := GeometricQuotient.extract_step (m N) vo
  have dvd : (∏ j : Fin N, block (m j) (u j)) ∣ 2^n.factorization 2+1 := by
    rw [Fin.prod_univ_eq_prod_range (fun j => block (m j) (u j)),top,hv',←tel N le_rfl]
    exact ⟨(2^m 0+1)*v',by ring⟩
  apply geometric_divisors_of_obstruction hn _ dvd J
  intro j hj
  have g := good j hj
  exact ⟨m j,u j,g.1,g.2.1,g.2.2,block_eq _ (step j j.isLt).1⟩

/-- A chain can use different odd multipliers at each stage. Composite starting
successors across the whole chain draw on the same odd-core budget. -/
theorem mixed_chain_of_unitary {n N v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (m u : ℕ → ℕ) (step : ∀ j < N, Odd (u j) ∧ m (j+1)=m j*u j)
    (top : n.factorization 2=m N*v) (vo : Odd v) (J : Finset (Fin N))
    (good : ∀ j ∈ J, 3 ≤ m j ∧ ¬(m j+1).Prime ∧ 2 ≤ u j) :
    J.card ≤ Ω (oddCore n) := by
  apply mixed_chain_of_obstruction hn m u step top vo J
  intro j hj
  obtain ⟨big,comp,hu⟩ := good j hj
  exact ⟨big,obstruction_of_composite comp big hu,hu⟩

end UnitaryLayerBudget
