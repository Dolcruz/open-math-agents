import UnitaryLayerBudget

/-! A bound for the multiplicity of a fixed odd prime, independent of the binary level. -/

namespace UnitaryPrimeMultiplicity

open UnitaryFermatSieve
open scoped ArithmeticFunction.Omega

/-- One solution of the congruence gives a proper divisor at a positive
index in each full period. -/
theorem prime_witness {B q e h p : ℕ} (budget : Budget B q e h) (pr : p.Prime)
    (nz : (q : ZMod p) ≠ 0) (proper : p<B*q+1) (base : 0<q)
    (witness : ∃ u, 0<u ∧ (B:ZMod p)*(q:ZMod p)^u = -1) :
    e ≤ (h+1)*(p-1) := by
  let _ : Fact p.Prime := ⟨pr⟩
  have cycle := ZMod.pow_card_sub_one_eq_one nz
  have period : 0<p-1 := by have := pr.two_le; omega
  obtain ⟨u,pos,eq⟩ := witness
  let j := (u-1)%(p-1)+1
  have range : j≤p-1 := by have := Nat.mod_lt (u-1) period; dsimp [j]; omega
  have eqexp : u=j+(p-1)*((u-1)/(p-1)) := by
    have := Nat.mod_add_div (u-1) (p-1); dsimp [j]; omega
  have seed : p ∣ B*q^j+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast
    rw [eqexp,pow_add,pow_mul,cycle,one_pow,mul_one] at eq
    rw [eq]; simp)
  have mon := Nat.mul_le_mul_left B (Nat.pow_le_pow_right base (show 1≤j by dsimp [j]; omega))
  rw [pow_one] at mon
  have per : q^(p-1) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (by push_cast; exact cycle)
  have bound := periodic_bound budget period pr.one_lt seed (by omega) per base
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm h (p-1)]
  omega

/-- If all prime factors were one modulo M, their product would be too. -/
private theorem factor_not_one {N M : ℕ} (nz : N ≠ 0) (bad : ¬ N ≡ 1 [MOD M]) :
    ∃ p, p.Prime ∧ p ∣ N ∧ ¬p ≡ 1 [MOD M] := by
  by_contra! all
  apply bad
  have mult (L : List ℕ) (h : ∀ z∈L, z ≡ 1 [MOD M]) : L.prod ≡ 1 [MOD M] := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      simpa using (h a (by simp)).mul (ih (fun z hz => h z (by simp [hz])))
  rw [←Nat.prod_primeFactorsList nz]
  exact mult _ (fun p hp => all p (Nat.prime_of_mem_primeFactorsList hp)
    (Nat.dvd_of_mem_primeFactorsList hp))

/-- Suppose p divides q+Y, the power Y has odd order modulo p, and B is
a power of Y. A positive odd j then satisfies B*q^j = -1 modulo p. -/
private theorem opposite_witness {p q Y t w : ℕ} (odd : Odd w)
    (sum : p ∣ q+Y) (cycle : (Y:ZMod p)^w=1) :
    ∃ j, 0<j ∧ ((Y^t:ℕ):ZMod p)*(q:ZMod p)^j = -1 := by
  have opp : (q:ZMod p) = -(Y:ZMod p) := by
    apply eq_neg_iff_add_eq_zero.mpr
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr sum
  obtain ⟨k,hk⟩ := odd
  let j := w+(2*k)*t
  have plus : t+j=w*(t+1) := by dsimp [j]; rw [hk]; ring
  have jo : Odd j := by
    refine ⟨k+k*t,?_⟩
    dsimp [j]; rw [hk]; ring
  have val : (Y:ZMod p)^t*(Y:ZMod p)^j=1 := by
    rw [←pow_add,plus,pow_mul,cycle,one_pow]
  refine ⟨j,by dsimp [j]; omega,?_⟩
  rw [Nat.cast_pow,opp,jo.neg_pow,mul_neg,val]

/-- A prime divisor of q + 2^(2^k) forces a composite progression whenever
the level is a positive multiple of 2^k and q is not one modulo 2^(k+1). -/
theorem high_level {s q k e h : ℕ} (budget : Budget (2^s) q e h)
    (qodd : Odd q) (qbig : 3≤q) (sp : 0<s) (level : 2^k ∣ s)
    (missing : ¬ q ≡ 1 [MOD 2^(k+1)]) :
    e ≤ (h+1)*(q+2^(2^k)-1) := by
  let Y : ℕ := 2^(2^k)
  have yp : 0<Y := by dsimp [Y]; positivity
  have ybig : 2≤Y := by dsimp [Y]; exact Nat.le_self_pow (by positivity) 2
  have dy : 2^(k+1) ∣ Y := pow_dvd_pow 2 k.lt_two_pow_self
  have bad : ¬q+Y ≡ 1 [MOD 2^(k+1)] := by
    have equiv : q+Y ≡ q [MOD 2^(k+1)] := by simpa using dy.modEq_zero_nat.add_left q
    exact fun eq => missing (equiv.symm.trans eq)
  obtain ⟨p,prime,div,pmiss⟩ := factor_not_one (by omega : q+Y ≠ 0) bad
  let _ : Fact p.Prime := ⟨prime⟩
  have evenY : 2 ∣ Y := (dvd_pow_self 2 (by positivity : 2^k≠0))
  have not2 : p≠2 := by
    rintro rfl
    exact qodd.not_two_dvd_nat ((Nat.dvd_add_iff_left evenY).mpr div)
  have twoNZ : (2:ZMod p) ≠ 0 := by
    intro z
    have d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)
    exact not2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)
  have pp := prime.two_le
  have pn : p-1 ≠ 0 := by omega
  obtain ⟨r,w,oddw,group⟩ := Nat.exists_eq_two_pow_mul_odd pn
  have small : r≤k := by
    by_contra! ht
    apply pmiss
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by omega : 1≤p)).mpr
    rw [group]
    exact (pow_dvd_pow 2 ht).trans (dvd_mul_right _ _)
  have cycle : (Y:ZMod p)^w=1 := by
    have split : (2^k)*w=(p-1)*2^(k-r) := by
      have powers : (2:ℕ)^k=2^r*2^(k-r) := by rw [←pow_add]; congr 1; omega
      rw [powers,group]; ring
    dsimp [Y]
    push_cast
    rw [←pow_mul,split,pow_mul,ZMod.pow_card_sub_one_eq_one twoNZ,one_pow]
  obtain ⟨t,ht⟩ := level
  have tp : 0<t := by
    rcases Nat.eq_zero_or_pos t with eq | pos
    · rw [eq,mul_zero] at ht; omega
    · exact pos
  have Bpow : 2^s=Y^t := by rw [ht,pow_mul]
  have nz : (q:ZMod p) ≠ 0 := by
    intro z
    have dv : p∣q := (ZMod.natCast_eq_zero_iff q p).mp z
    have py := (Nat.dvd_add_iff_right dv).mpr div
    exact not2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow py))
  have le := Nat.le_of_dvd (show 0<q+Y by omega) div
  have lb : Y≤2^s := by rw [Bpow]; exact Nat.le_self_pow tp.ne' _
  have proper : p<2^s*q+1 := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ybig
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le qbig
    have mon := Nat.mul_le_mul_right q lb
    rw [hu,hv] at le mon
    rw [hv]
    nlinarith only [le,mon,Nat.zero_le (u*v)]
  have wi := opposite_witness (q:=q) (t:=t) oddw div cycle
  rw [←Bpow] at wi
  exact (prime_witness budget prime nz proper (by omega) wi).trans
    (Nat.mul_le_mul_left _ (by dsimp [Y] at le; omega))

private theorem three_base {s e h : ℕ} (budget : Budget (2^s) 3 e h) (sp : 0<s) :
    e ≤ (h+1)*4 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have cert : ∀ x : ZMod 5,x≠0 → ∃ i : Fin 4,x*3^(i.val+1) = -1 := by decide +kernel
  have powNZ : (2:ZMod 5)^s ≠ 0 := pow_ne_zero _ (by decide)
  obtain ⟨i,hi⟩ := cert _ powNZ
  have big := Nat.le_self_pow sp.ne' 2
  apply prime_witness (p:=5) budget (by decide) (by decide) (by omega) (by decide)
  exact ⟨i.val+1,by omega,by push_cast; exact hi⟩

/-- At level s = 2^r t with t odd, some prime divisor of F_r, or the
small prime 3 or 5, supplies the progression. -/
theorem low_level {s r t q e h : ℕ} (budget : Budget (2^s) q e h)
    (qp : q.Prime) (qbig : 3≤q) (sp : 0<s) (decomp : s=2^r*t) (oddT : Odd t) :
    e ≤ (h+1)*max 4 (2^(2^r)) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  by_cases three : q=3
  · subst q
    exact (three_base budget sp).trans (Nat.mul_le_mul_left _ (le_max_left ..))
  let Y : ℕ := 2^(2^r)
  have norm : ¬ (Y+1) ≡ 1 [MOD 3] := by
    intro same
    have zero : (Y:ZMod 3)=0 := by
      have eq := (ZMod.natCast_eq_natCast_iff (Y+1) 1 3).mpr same
      push_cast at eq
      simpa using eq
    have nn : (2:ZMod 3)^(2^r : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
    apply nn
    simpa [Y] using zero
  obtain ⟨p,pr,dvd,modulo⟩ := factor_not_one (Nat.succ_ne_zero Y) norm
  have bp := Nat.le_self_pow sp.ne' 2
  by_cases same : p=q
  · subst p
    have qnz : ¬3 ∣ q := fun d => three ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp d).symm
    have val : q % 3=2 := by
      change ¬ q % 3=1%3 at modulo
      have := Nat.mod_lt q (by decide : 0<3)
      rw [Nat.dvd_iff_mod_eq_zero] at qnz
      omega
    have cast : (q:ZMod 3)=2 := (ZMod.natCast_eq_natCast_iff q 2 3).mpr val
    have cert : ∀x : ZMod 3,x≠0 → ∃i : Fin 2,x*2^(i.val+1) = -1 := by decide +kernel
    obtain ⟨i,hi⟩ := cert _ (pow_ne_zero s (by decide : (2:ZMod 3)≠0))
    have cap := prime_witness (p:=3) budget Nat.prime_three
      (show (q:ZMod 3)≠0 by rw [cast]; decide)
      (show 3<2^s*q+1 by nlinarith [Nat.mul_le_mul bp qbig]) qp.pos
      ⟨i.val+1,by omega,by push_cast; rw [cast]; exact hi⟩
    exact cap.trans (Nat.mul_le_mul_left _ ((by decide : 3-1≤4).trans (le_max_left ..)))
  · let _ : Fact p.Prime := ⟨pr⟩
    have nz : (q:ZMod p) ≠ 0 := fun z => same
      ((Nat.prime_dvd_prime_iff_eq pr qp).mp ((ZMod.natCast_eq_zero_iff _ _).mp z))
    have ydvd : Y+1 ∣ 2^s+1 := by
      rw [decomp,pow_mul]
      simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow Y 1 oddT
    have psmall := Nat.le_of_dvd (Nat.succ_pos Y) dvd
    have le := Nat.le_of_dvd (Nat.succ_pos _) (dvd.trans ydvd)
    have neg : ((2^s:ℕ):ZMod p) = -1 := by
      apply eq_neg_iff_add_eq_zero.mpr
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (dvd.trans ydvd)
    have pr2 := pr.two_le
    have cap := prime_witness budget pr nz (show p<2^s*q+1 by
      have := Nat.mul_le_mul_left (2^s) qbig; omega) qp.pos
      ⟨p-1,by omega,by rw [ZMod.pow_card_sub_one_eq_one nz,mul_one,neg]⟩
    exact cap.trans (Nat.mul_le_mul_left _ ((show p-1≤Y by omega).trans (le_max_right ..)))

/-- A fixed odd prime has bounded multiplicity for every even binary
exponent, uniformly in its dyadic level. -/
theorem uniform {s q e h : ℕ} (budget : Budget (2^s) q e h)
    (sp : 0<s) (qp : q.Prime) (qbig : 3≤q) (k : ℕ)
    (missing : ¬ q ≡ 1 [MOD 2^(k+1)]) : e ≤ (h+1)*(q+2^(2^k)-1) := by
  by_cases div : 2^k ∣ s
  · exact high_level budget (qp.odd_of_ne_two (by omega)) qbig sp div missing
  obtain ⟨r,t,oddT,dec⟩ := Nat.exists_eq_two_pow_mul_odd sp.ne'
  have lt : r<k := by
    by_contra! ge
    exact div (dec ▸ (pow_dvd_pow 2 ge).trans (dvd_mul_right _ _))
  have sm := low_level budget qp qbig sp dec oddT
  have mono := Nat.pow_le_pow_right (by decide : 0<2) (Nat.pow_le_pow_right (by decide : 0<2) lt.le)
  have two := Nat.le_self_pow (by positivity : (2:ℕ)^k≠0) 2
  exact sm.trans (Nat.mul_le_mul_left _ (max_le (by omega) (by omega)))

open UnitaryLayerBudget (budget_of_unitary oddCore)

/-- For an odd binary exponent all positive-index prime-power stages
have an even successor strictly greater than two. -/
theorem odd_level {q e h : ℕ} (budget : Budget 1 q e h) (qo : Odd q) (qbig : 3≤q) :
    e ≤ h+1 := by
  by_cases empty : e=0
  · omega
  have mem : 0∈Finset.range e := Finset.mem_range.mpr (by omega)
  have bound := budget ((Finset.range e).erase 0) (by
    intro j hj
    obtain ⟨nz,lt⟩ := Finset.mem_erase.mp hj
    refine ⟨Finset.mem_range.mp lt,?_⟩
    simp only [one_mul]
    intro pr
    have parity : Even (q^j+1) := (qo.pow : Odd (q^j)).add_one
    have hd := (Nat.dvd_prime pr).mp parity.two_dvd
    have big := Nat.le_self_pow nz q
    rcases hd with hd | hd <;> omega)
  rw [Finset.card_erase_of_mem mem,Finset.card_range] at bound
  omega

/-- The uniform multiplicity estimate starts at the original UPN predicate. -/
theorem unitary_prime_bound {n s q e v k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (eq : n.factorization 2=2^s*q^e*v) (vo : Odd v)
    (qp : q.Prime) (qbig : 3≤q) (missing : ¬ q ≡ 1 [MOD 2^(k+1)]) :
    e ≤ (Ω (oddCore n)+1)*(q+2^(2^k)-1) := by
  have qo := qp.odd_of_ne_two (by omega)
  have budget := budget_of_unitary hn eq vo qo (by omega) (Nat.one_le_two_pow (n:=s))
  rcases Nat.eq_zero_or_pos s with zero | sp
  · subst s
    have bound := odd_level (by simpa using budget : Budget 1 q e (Ω (oddCore n))) qo qbig
    have yp : 0 < (2:ℕ)^(2^k) := by positivity
    have pos : 0 < q+(2:ℕ)^(2^k)-1 := by omega
    exact bound.trans (Nat.le_mul_of_pos_right _ pos)
  · exact uniform budget sp qp qbig k missing

/-- An explicit uniform bound for every odd prime power dividing v₂(n).
The parameter k is the exact exponent of two in q-1. -/
theorem multiplicity {n q e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (qp : q.Prime) (odd : q≠2) (power : q^e ∣ n.factorization 2) :
    e ≤ (Ω (oddCore n)+1)*(q+2^(2^((q-1).factorization 2))-1) := by
  let k := (q-1).factorization 2
  have qq := qp.two_le
  have nz : q-1≠0 := by omega
  have missing : ¬q ≡ 1 [MOD 2^(k+1)] := by
    intro same
    have d := (Nat.modEq_iff_dvd' (by omega : 1≤q)).mp same.symm
    have bad := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp d
    dsimp [k] at bad; omega
  obtain ⟨z,eq⟩ := power
  have apos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)
  have znz : z≠0 := by rintro rfl; simp [eq] at apos
  obtain ⟨s,v,vo,hz⟩ := Nat.exists_eq_two_pow_mul_odd znz
  apply unitary_prime_bound (s:=s) (v:=v) hn _ vo qp (by omega) missing
  rw [eq,hz]; ring

end UnitaryPrimeMultiplicity
