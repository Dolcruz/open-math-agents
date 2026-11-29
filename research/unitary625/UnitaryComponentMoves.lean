import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Changing one prime-power component while adjoining another. -/

namespace UnitaryComponentMoves

private def sigma (n : ℕ) : ℕ := n.factorization.prod (fun p e => 1 + p^e)

private theorem perfect_iff {n : ℕ} (hn : 0 < n) :
    Erdos1052.IsUnitaryPerfect n ↔ sigma n = 2*n := by
  constructor
  · exact OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul
  · intro h
    have a := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add hn.ne'
    rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at a
    change sigma n = _ at a
    exact ⟨by omega, hn⟩

private theorem sigma_mul {x y : ℕ} (h : x.Coprime y) : sigma (x*y) = sigma x * sigma y := by
  unfold sigma
  rw [Nat.factorization_mul_of_coprime h, Finsupp.prod_add_index_of_disjoint]
  exact h.disjoint_primeFactors

private theorem sigma_power {b a : ℕ} (hb : b.Prime) (ha : a ≠ 0) :
    sigma (b^a) = 1+b^a := by
  change ∏ p ∈ (b^a).primeFactors, (1+p^(b^a).factorization p) = _
  simp [Nat.primeFactors_prime_pow ha hb, hb.factorization_pow]

/-- The old and the expanded integers are unitary perfect simultaneously. -/
theorem move {b q a t e r : ℕ} (hb : b.Prime) (hq : q.Prime) (hbq : b ≠ q)
    (ha : 0 < a) (he : 0 < e) (hr : 0 < r) (hbr : b.Coprime r) (hqr : q.Coprime r)
    (h : b^t * q^e = q^e + (1+b^(a+t))) :
    Erdos1052.IsUnitaryPerfect (b^a*r) ↔ Erdos1052.IsUnitaryPerfect (b^(a+t)*q^e*r) := by
  have coeff : (1+b^(a+t))*(1+q^e) = (b^t*q^e)*(1+b^a) := by
    rw [pow_add] at h ⊢
    nlinarith only [h]
  have big : 0 < b^t*q^e := Nat.mul_pos (Nat.pow_pos hb.pos) (Nat.pow_pos hq.pos)
  have cop := Nat.coprime_pow_primes (a+t) e hb hq hbq
  have prodcop : (b^(a+t)*q^e).Coprime r := (hbr.pow_left _).mul_left (hqr.pow_left _)
  rw [perfect_iff (Nat.mul_pos (Nat.pow_pos hb.pos) hr),
    perfect_iff (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hb.pos) (Nat.pow_pos hq.pos)) hr),
    sigma_mul (hbr.pow_left _), sigma_mul prodcop, sigma_mul cop,
    sigma_power hb ha.ne', sigma_power hb (by omega : a+t ≠ 0), sigma_power hq he.ne', coeff]
  rw [mul_assoc (b^t*q^e), show 2*(b^(a+t)*q^e*r) = (b^t*q^e)*(2*(b^a*r)) by
    rw [pow_add]; ring]
  exact ⟨congrArg (fun x => (b^t*q^e)*x), Nat.eq_of_mul_eq_mul_left big⟩

/-- A move can raise only 2 or 3, and the jump in the exponent is at most two. -/
theorem possible_bases {b a t w : ℕ} (hb : 2 ≤ b) (ht : 0 < t)
    (h : b^t*w = w+(1+b^(a+t))) :
    (b=2 ∧ (t=1 ∨ t=2)) ∨ (b=3 ∧ t=1) := by
  let m := b^t-1
  have hp : 1 ≤ b^t := Nat.one_le_pow _ _ (by omega)
  have hmod : b^t ≡ 1 [MOD m] :=
    ((Nat.modEq_iff_dvd' hp).mpr (dvd_refl _)).symm
  have div : m ∣ b^(a+t)+1 := ⟨w, by dsimp [m]; rw [Nat.sub_mul, one_mul]; omega⟩
  let k := (a+t) % t
  have hk : k < t := Nat.mod_lt _ ht
  have rem : b^(a+t) ≡ b^k [MOD m] := by
    calc
      b^(a+t) = b^(k+t*((a+t)/t)) := by rw [Nat.mod_add_div]
      _ = b^k*(b^t)^((a+t)/t) := by rw [pow_add,pow_mul]
      _ ≡ b^k*1^((a+t)/t) [MOD m] := Nat.ModEq.rfl.mul (hmod.pow _)
      _ = b^k := by simp
  have small := Nat.modEq_zero_iff_dvd.mp ((rem.add_right 1).symm.trans
    (Nat.modEq_zero_iff_dvd.mpr div))
  have bound := Nat.le_of_dvd (by positivity : 0 < b^k+1) small
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hk' : b^k ≤ b^s := Nat.pow_le_pow_right (by omega) (by omega)
  change b^(s+1)-1 ≤ b^k+1 at bound
  rw [pow_succ] at bound
  have bs : 0 < b^s := Nat.pow_pos (by omega)
  by_cases hs : s=0
  · subst s
    simp only [pow_zero, one_mul] at bound hk'
    omega
  · have b_le : b ≤ b^s := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ s)
    have b2 : b=2 := by
      by_contra ne
      have large := Nat.mul_le_mul_left (b^s) (show 3 ≤ b by omega)
      omega
    subst b
    have s1 : s=1 := by
      by_contra ne
      have power := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ s by omega)
      omega
    exact Or.inl ⟨rfl, Or.inr (by omega)⟩

/-- The two new components give a divisor of a number independent of the jump. -/
theorem two_jump_divisor {k x y z : ℤ} (h : (k-1)*y*z = (k*x+1)*(y+z+1)) :
    (k*(y-x)-(y+1))*((y-x)*z-x*(y+1)) = y*(y+1)*(x+1) := by
  linear_combination (y-x)*h

/-- The same equation factors in the two new components when the jump is fixed. -/
theorem two_pair_product {k x y z : ℤ} (h : (k-1)*y*z = (k*x+1)*(y+z+1)) :
    ((k-1)*y-(k*x+1))*((k-1)*z-(k*x+1)) = (k*x+1)*k*(x+1) := by
  linear_combination (k-1)*h

/-- After a prefix with products P and Q, the last component gives another divisor. -/
theorem last_component_divisor {k x P Q z : ℤ}
    (h : (k*x+1)*Q*(z+1) = k*(x+1)*P*z) :
    (k*((x+1)*P-x*Q)-Q)*(((x+1)*P-x*Q)*z-x*Q) = Q*(x+1)*P := by
  linear_combination (-((x+1)*P-x*Q))*h

/-- A simple Wagstaff prime in the binary component can be removed.
All other odd-prime exponents are preserved, with the binary exponent lowered by two. -/
theorem wagstaff_predecessor {n b q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hb : 0 < b) (hq : q.Prime) (hq2 : q ≠ 2) (hv : n.factorization 2 = b+2)
    (hw : 3*q = 1+2^(b+2)) (hs : n.factorization q = 1) :
    ∃ m : ℕ, Erdos1052.IsUnitaryPerfect m ∧ m*(4*q)=n ∧ m.factorization 2=b ∧
      m.factorization q=0 ∧ ∀ p : ℕ, p≠2 → p≠q → m.factorization p=n.factorization p := by
  let u := ordCompl[2] n
  let r := ordCompl[q] u
  have hu : 0 < u := Nat.ordCompl_pos 2 hn.2.ne'
  have hr : 0 < r := Nat.ordCompl_pos q hu.ne'
  have hru : r ∣ u := Nat.ordCompl_dvd u q
  have cr : Nat.Coprime 2 r := (Nat.coprime_ordCompl Nat.prime_two hn.2.ne').coprime_dvd_right hru
  have cq : Nat.Coprime q r := Nat.coprime_ordCompl hq hu.ne'
  have uq : u.factorization q = 1 := by
    dsimp [u]; rw [Nat.factorization_ordCompl, Finsupp.erase_ne hq2, hs]
  have expandU : q*r=u := by
    have e := Nat.ordProj_mul_ordCompl_eq_self u q
    change q^u.factorization q*r=u at e
    simpa [uq] using e
  have expandN : 2^(b+2)*q*r=n := by
    have e := Nat.ordProj_mul_ordCompl_eq_self n 2
    change 2^n.factorization 2*u=n at e
    rwa [mul_assoc,expandU,← hv]
  have step := move (b:=2) (q:=q) (a:=b) (t:=2) (e:=1) Nat.prime_two hq
    hq2.symm hb (by decide) hr cr cq (by simp only [pow_one]; omega)
  simp only [pow_one,expandN] at step
  have balance := Nat.factorization_mul (by positivity : (2:ℕ)^b ≠ 0) hr.ne'
  refine ⟨2^b*r,step.mpr hn,?_,?_,?_,?_⟩
  · calc
      _ = 2^(b+2)*q*r := by rw [pow_add]; ring
      _ = n := expandN
  · have zero := Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp cr)
    rw [balance,Nat.factorization_pow]
    simp [zero,Nat.prime_two.factorization_self]
  · have zero := Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp cq)
    rw [balance,Nat.factorization_pow]
    simp [zero,Nat.prime_two.factorization, hq2]
  · intro p hp2 hpq
    have eq : r.factorization p=n.factorization p := by
      dsimp [r,u]
      rw [Nat.factorization_ordCompl, Finsupp.erase_ne hpq,
        Nat.factorization_ordCompl, Finsupp.erase_ne hp2]
    rw [balance,Nat.factorization_pow]
    simp [Nat.prime_two.factorization, hp2,eq]

/-- Removing a simple binary source preserves the hypothesis that only three repeats. -/
theorem wagstaff_pure_three {n b q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hb : 0 < b) (hq : q.Prime) (hq2 : q≠2) (hq3 : q≠3)
    (hv : n.factorization 2=b+2) (hw : 3*q=1+2^(b+2)) (hs : n.factorization q=1)
    (hrep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) :
    ∃ m : ℕ, Erdos1052.IsUnitaryPerfect m ∧ m*(4*q)=n ∧ m.factorization 2=b ∧
      m.factorization 3=n.factorization 3 ∧ (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣m ↔ p=3) := by
  obtain ⟨m,hm,eq,two,_,others⟩ := wagstaff_predecessor hn hb hq hq2 hv hw hs
  have three := others 3 (by decide) hq3.symm
  refine ⟨m,hm,eq,two,three,?_⟩
  intro p
  constructor
  · intro h
    exact (hrep p).mp ⟨h.1,h.2.1,h.2.2.trans ⟨4*q,eq.symm⟩⟩
  · rintro rfl
    refine ⟨Nat.prime_three,by decide, (Nat.prime_three.pow_dvd_iff_le_factorization hm.2.ne').mpr ?_⟩
    rw [three]
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp ((hrep 3).mpr rfl).2.2

end UnitaryComponentMoves
