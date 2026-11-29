import UnitaryLayerBudget

/-! An uncharged cubic block would force an entire chain of explicit primes.
The earlier competition proof by drdedge (commit 3b18bad76533, LeafArithmetic)
derives this chain and excludes it for m ≥ 28. Here all m ≥ 3 are excluded
and the remaining initial factors identify the sole exceptional unitary perfect number. -/

namespace UnitaryCubicLayers

open Finset UnitaryLayerBudget
open scoped ArithmeticFunction.Omega

def entry (m t : ℕ) : ℕ := 2^t*(2^m-1)+1

/-- The Euler factor of a closed cubic group forces each prime in its chain.
Every odd factor is greater than 2^m, whereas the cubic quotient is below 2^(2m). -/
theorem forced_chain {m : ℕ} (big : 2 ≤ m) (Q : Finset ℕ)
    (pr : ∀ p∈Q,p.Prime ∧ p≠2)
    (closed : ∀ p∈Q,∀ q,q.Prime → q≠2 → q∣p+1 → q∈Q)
    (value : (∏p ∈ Q,(1+1/(p:ℚ)))=(1+1/(2:ℚ)^m)/(1+1/((2:ℚ)^m)^3)) :
    ∀ t, 0<t → t ≤ m → entry m t ∈ Q := by
  classical
  let x := (2:ℕ)^m
  have xlarge : 4 ≤ x := by
    exact Nat.pow_le_pow_right (by decide : 0<2) big
  have xpos : 0<x := by omega
  have xQ : (0:ℚ)<x := by exact_mod_cast xpos
  have xcast : (x:ℚ)=(2:ℚ)^m := by simp [x]
  rw [←xcast] at value
  have above (p : ℕ) (hp : p∈Q) : x<p := by
    have sub : ({p}:Finset ℕ) ⊆ Q := by simpa using hp
    have prod := Finset.prod_le_prod_of_subset_of_one_le (f:=fun i : ℕ => 1+1/(i:ℚ))
      sub (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))
    simp only [prod_singleton,value] at prod
    have strict : (1+1/(x:ℚ))/(1+1/(x:ℚ)^3)<1+1/(x:ℚ) := by
      apply div_lt_self (by positivity)
      have h : (0:ℚ)<1/(x:ℚ)^3 := by positivity
      linarith
    by_contra! le
    have positive : 0<(p:ℚ) := by exact_mod_cast (pr p hp).1.pos
    have leQ : (p:ℚ)≤x := by exact_mod_cast le
    linarith [one_div_le_one_div_of_le positive leQ]
  let U := entry m
  have desc (t : ℕ) : U (t+1)+1=2*U t := by simp only [U,entry,pow_succ]; ring
  have size (t : ℕ) (ht : t ≤ m) : 1<U t ∧ U t<x^2 := by
    have le := Nat.pow_le_pow_right (by decide : 0<2) ht
    change 2^t≤x at le
    have hpow : 0 < (2:ℕ)^t := by positivity
    have prod := Nat.mul_le_mul_right (x-1) le
    have xp : x-1+1=x := by omega
    change 1<2^t*(x-1)+1 ∧ 2^t*(x-1)+1<x^2
    constructor
    · have := Nat.mul_pos hpow (show 0<x-1 by omega); omega
    · nlinarith [congrArg (fun z : ℕ => x*z) xp]
  have isodd (t : ℕ) (pos : 0<t) : Odd (U t) := by
    have d := (dvd_pow_self 2 pos.ne').trans (dvd_mul_right (2^t) (x-1))
    change Odd (2^t*(x-1)+1)
    exact (even_iff_two_dvd.mpr d).add_one
  have resolve (t : ℕ) (ht : t ≤ m) (sup : ∀ p,p.Prime → p∣U t → p∈Q) : U t∈Q := by
    have sz := size t ht
    have hmin := Nat.minFac_prime (show U t≠1 by omega)
    have inQ := sup _ hmin (Nat.minFac_dvd _)
    by_cases hp : (U t).Prime
    · exact sup _ hp dvd_rfl
    · have lower := above _ inQ
      have upper := Nat.minFac_sq_le_self (show 0<U t by omega) hp
      nlinarith [Nat.pow_le_pow_left (show x≤(U t).minFac by omega) 2]
  have mass : (∏ p∈Q,(1+1/(p:ℚ)))*((∏ p∈Q,p : ℕ):ℚ)=((∏p∈Q,(p+1) : ℕ):ℚ) := by
    push_cast
    rw [←Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have pos : 0<(p:ℚ) := by exact_mod_cast (pr p hp).1.pos
    field_simp
  have cQ : ((U m:ℕ):ℚ)=(x:ℚ)^2-x+1 := by
    change (((x*(x-1)+1 : ℕ):ℚ))=_
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1≤x)]
    push_cast
    ring
  have scalar : (1+1/(x:ℚ))/(1+1/(x:ℚ)^3)*((U m:ℕ):ℚ)=(x:ℚ)^2 := by
    rw [cQ]
    field_simp
    ring
  have raw : U m*(∏p∈Q,(p+1))=x^2*(∏p∈Q,p) := by
    rw [value] at mass
    have h : ((U m:ℕ):ℚ)*((∏p∈Q,(p+1):ℕ):ℚ)=(x:ℚ)^2*((∏p∈Q,p:ℕ):ℚ) := by
      rw [←mass,←scalar]
      ring
    exact_mod_cast h
  have top : U m∈Q := by
    apply resolve m le_rfl
    intro p prime dvd
    have odd := isodd m (by omega)
    have two : p≠2 := by rintro rfl; exact odd.not_two_dvd_nat dvd
    have cop := ((Nat.coprime_primes prime Nat.prime_two).mpr two).pow_right m
    have d := dvd.trans (dvd_mul_right (U m) (∏p∈Q,(p+1)))
    rw [raw] at d
    obtain ⟨r,hr,dr⟩ := (prime.prime.dvd_finsetProd_iff _).mp ((cop.pow_right 2).dvd_of_dvd_mul_left d)
    exact (Nat.prime_dvd_prime_iff_eq prime (pr r hr).1).mp dr ▸ hr
  have down (k : ℕ) : ∀ t, 0<t → t+k=m → U t ∈ Q := by
    induction k with
    | zero => intro t _ eq; simpa [show t=m by omega] using top
    | succ k ih =>
      intro t ht eq
      have next := ih (t+1) (by omega) (by omega)
      apply resolve t (by omega)
      intro p prime dvd
      have two : p≠2 := by rintro rfl; exact (isodd t ht).not_two_dvd_nat dvd
      apply closed (U (t+1)) next p prime two
      rw [desc]
      exact dvd.trans (dvd_mul_left _ _)
  intro t ht le
  exact down (m-t) t ht (by omega)

/-- Every chain with at least three entries contains a composite. -/
theorem composite_entry {m : ℕ} (hm : 3 ≤ m) :
    ∃ t, 0<t ∧ t ≤ m ∧ ¬(entry m t).Prime := by
  by_cases small : m<10
  · interval_cases m
    · exact ⟨1,by decide,by decide,by norm_num [entry]⟩
    · exact ⟨3,by decide,by decide,by norm_num [entry]⟩
    · exact ⟨1,by decide,by decide,by norm_num [entry]⟩
    · exact ⟨2,by decide,by decide,by norm_num [entry]⟩
    · exact ⟨1,by decide,by decide,by norm_num [entry]⟩
    · exact ⟨1,by decide,by decide,by norm_num [entry]⟩
    · exact ⟨1,by decide,by decide,by norm_num [entry]⟩
  by_cases zero : m%10=0
  · let k := m/5
    have mk : m=5*k := by dsimp [k]; omega
    have kp : 2≤k := by dsimp [k]; omega
    let t := 2*k-1
    have tk : t+1=2*k := by dsimp [t]; omega
    let L := 2^k+1
    have lp : 1<L := by dsimp [L]; have := Nat.one_le_two_pow (n:=k); omega
    have div : L ∣ entry m t := by
      let : NeZero L := ⟨by omega⟩
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      have neg : (2 : ZMod L)^k = -1 := by
        apply eq_neg_iff_add_eq_zero.mpr
        exact_mod_cast (ZMod.natCast_eq_zero_iff L L).mpr dvd_rfl
      have xneg : (2 : ZMod L)^m = -1 := by rw [mk,mul_comm,pow_mul,neg]; norm_num
      have pow : (2 : ZMod L)^(t+1)=1 := by rw [tk,mul_comm,pow_mul,neg]; norm_num
      rw [pow_succ] at pow
      simp only [entry,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.one_le_two_pow),
        Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,xneg]
      linear_combination -pow
    have less : L<entry m t := by
      have xbig := Nat.pow_le_pow_right (by decide : 0<2) (show k+1 ≤ m by omega)
      rw [pow_succ] at xbig
      have xm : 2^m-1+1=2^m := by have := Nat.one_le_two_pow (n:=m); omega
      have factor := Nat.mul_le_mul_right (2^m-1) (Nat.one_le_two_pow (n:=t))
      dsimp [entry,L]
      have := Nat.pow_le_pow_right (by decide : 0<2) kp
      omega
    exact ⟨t,by dsimp [t];omega,by dsimp [t];omega,
      fun prime => by rcases (Nat.dvd_prime prime).mp div with he|he <;> omega⟩
  · have table : ∀ r : Fin 10, r.val≠0 → ∃ t : Fin 11, 0<t.val ∧
        (1+(2:ZMod 11)^t.val*(2^r.val-1))=0 := by decide
    obtain ⟨t,tp,root⟩ := table ⟨m%10,Nat.mod_lt _ (by decide)⟩ zero
    have eq : (2:ZMod 11)^m=2^(m%10) := by
      conv_lhs => rw [show m=10*(m/10)+m%10 by omega,pow_add,pow_mul]
      rw [show (2:ZMod 11)^10=1 by decide,one_pow,one_mul]
    have div : 11 ∣ entry m t.val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simp only [entry,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.one_le_two_pow),
        Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,eq]
      simpa only [add_comm] using root
    have xbig := Nat.pow_le_pow_right (by decide : 0<2) (show 4 ≤ m by omega)
    have entrybig : 11<entry m t.val := by
      dsimp [entry]
      have := Nat.mul_le_mul_right (2^m-1) (Nat.one_le_two_pow (n:=t.val))
      omega
    exact ⟨t.val,tp,by have := t.isLt; omega,
      fun prime => by rcases (Nat.dvd_prime prime).mp div with he|he <;> omega⟩

theorem cubic_obstruction {m : ℕ} (hm : 3 ≤ m) : Obstructed m 3 := by
  intro Q pr closed _ value
  obtain ⟨t,tp,le,comp⟩ := composite_entry hm
  exact comp (pr _ (forced_chain (by omega) Q pr closed value t tp le)).1

/-- Exact threshold for the abstract closed-group obstruction. -/
theorem cubic_obstruction_iff (m : ℕ) : Obstructed m 3 ↔ 3 ≤ m := by
  refine ⟨fun obs => ?_,cubic_obstruction⟩
  by_contra! small
  have witness {C t : ℕ} (Q : Finset ℕ) (pr : ∀p∈Q,p.Prime ∧ p≠2)
      (bal : C*(∏p∈Q,(p+1))=2^t*(∏p∈Q,p))
      (val : (∏p∈Q,(1+1/(p:ℚ)))=(1+1/(2:ℚ)^m)/(1+1/((2:ℚ)^m)^3)) : False := by
    obtain ⟨closed,unique⟩ := UnitarySourcePartition.dyadic_closed pr bal
    exact obs Q pr closed unique val
  interval_cases m
  · exact witness (C:=1) (t:=0) ∅ (by simp) (by decide) (by norm_num)
  · apply witness (C:=3) (t:=2) {3}
    · intro p hp; simp only [mem_singleton] at hp; subst p; decide
    · decide
    · norm_num
  · apply witness (C:=13) (t:=4) {7,13}
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl <;> decide
    · decide
    · norm_num

/-- Each of the e cubic steps is charged as soon as their initial exponent is at least three. -/
theorem full_cubic_budget {n B e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (eq : n.factorization 2=B*3^e) (big : 3 ≤ B) : e ≤ Ω (oddCore n) := by
  have cap := mixed_chain_of_obstruction hn (N:=e) (v:=1) (fun j => B*3^j) (fun _ => 3)
    (fun j _ => ⟨by decide,by rw [pow_succ]; ring⟩) (by simpa using eq) (by decide)
    univ (by
      intro j _
      have large : 3 ≤ B*3^(j:ℕ) := by
        have h := Nat.mul_le_mul_left B (Nat.one_le_pow (j:ℕ) 3 (by decide))
        omega
      exact ⟨large,cubic_obstruction large,by decide⟩)
  simpa using cap

/-- Sharp uniform bound on the power of three in the binary exponent. -/
theorem ternary_multiplicity {n e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (dvd : 3^e ∣ n.factorization 2) : e ≤ Ω (oddCore n)+1 := by
  obtain ⟨B,eq⟩ := dvd
  have nz := Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)
  have pos : B≠0 := by rintro rfl; simp [eq] at nz
  cases e with
  | zero => omega
  | succ k =>
    have h := full_cubic_budget (B:=3*B) (e:=k) hn (by rw [eq,pow_succ]; ring) (by omega)
    omega

private theorem seed_identity (m : ℕ) :
    (2^m+1)*entry m m = 2^(m*3)+1 := by
  have eq : 2^m-1+1=2^m := by have := Nat.one_le_two_pow (n:=m); omega
  rw [pow_mul]
  unfold entry
  generalize 2^m=x at *
  rw [←eq]
  simp only [Nat.add_sub_cancel]
  ring

/-- Charged seed factors and every subsequent cubic quotient use distinct
units of the same budget. -/
theorem seed_and_cubic_tail {n B K e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (eq : n.factorization 2=B*3^e) (big : 3 ≤ B)
    (D : Fin K → ℕ) (div : (∏i,D i) ∣ 2^B+1) (pay : ∀ i, Charges (D i)) :
    K+e ≤ Ω (oddCore n) := by
  let tail (j : ℕ) := entry (B*3^j) (B*3^j)
  have tel (k : ℕ) : (2^B+1)*(∏ j∈range k,tail j)=2^(B*3^k)+1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ,←mul_assoc,ih,pow_succ,←mul_assoc]
      exact seed_identity _
  let C := Fin.append D (fun j : Fin e => tail j)
  have divides : (∏i,C i) ∣ 2^n.factorization 2+1 := by
    rw [Fin.prod_univ_add]
    simp only [C,Fin.append_left,Fin.append_right]
    rw [Fin.prod_univ_eq_prod_range tail,eq,←tel]
    exact mul_dvd_mul div dvd_rfl
  have good (i : Fin (K+e)) : Charges (C i) := by
    induction i using Fin.addCases with
    | left i => simpa [C] using pay i
    | right j =>
      simp only [C,Fin.append_right]
      have large : 3 ≤ B*3^(j:ℕ) := by
        have h := Nat.mul_le_mul_left B (Nat.one_le_pow (j:ℕ) 3 (by decide))
        omega
      intro T Z pr raw ab nz
      exact charged_of_obstruction pr raw ab (seed_identity _).symm large
        (cubic_obstruction large) (by decide) nz
  simpa using count_divisors hn C divides univ (fun i _ => good i)

private theorem seed_prime {T : Finset ℕ} {C t p : ℕ}
    (pr : ∀ r∈T,r.Prime ∧ r≠2) (eq : C*(∏r∈T,(r+1))=2^t*∏r∈T,r)
    (prime : p.Prime) (two : p≠2) (div : p∣C) : p∈T := by
  have d := div.trans (dvd_mul_right C (∏r∈T,(r+1)))
  rw [eq] at d
  have cop := ((Nat.coprime_primes prime Nat.prime_two).mpr two).pow_right t
  obtain ⟨r,hr,dr⟩ := (prime.prime.dvd_finsetProd_iff _).mp (cop.dvd_of_dvd_mul_left d)
  exact (Nat.prime_dvd_prime_iff_eq prime (pr r hr).1).mp dr ▸ hr

private theorem no_square {T : Finset ℕ} {C t p : ℕ} (pr : ∀ r∈T,r.Prime ∧ r≠2)
    (eq : C*(∏r∈T,(r+1))=2^t*∏r∈T,r) (prime : p.Prime) (two : p≠2)
    (d : p*p ∣ C*∏r∈T,(r+1)) : False := by
  rw [eq] at d
  have cop := ((Nat.coprime_primes prime Nat.prime_two).mpr two).pow_right t
  have bad := (cop.mul_left cop).dvd_of_dvd_mul_left d
  have sf : Squarefree (∏ r∈T,r) := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun r hr s hs ne => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (pr r hr).1 (pr s hs).1).mpr ne)) (fun r hr => (pr r hr).1.squarefree)
  exact Nat.squarefree_iff_prime_squarefree.mp sf p prime bad

private theorem nine_charges : Charges 9 := by
  apply charges_of_no_dyadic
  intro T t pr bal _
  exact no_square pr bal (by decide : Nat.Prime 3) (by decide)
    ((by decide : 3*3∣9).trans (dvd_mul_right 9 _))

private theorem one_eightyfive_charges : Charges 185 := by
  apply charges_of_no_dyadic
  intro T t pr bal _
  have h37 := seed_prime pr bal (by decide : Nat.Prime 37) (by decide) (by decide)
  have closed := (UnitarySourcePartition.dyadic_closed pr bal).1
  have h19 := closed 37 h37 19 (by decide) (by decide) (by decide)
  have inside := (by decide : 5∣19+1).trans (dvd_prod_of_mem (fun r : ℕ => r+1) h19)
  exact no_square pr bal (by decide : Nat.Prime 5) (by decide) (mul_dvd_mul (by decide) inside)

private theorem one_oh_nine_charges : Charges 109 := by
  apply charges_of_no_dyadic
  intro T t pr bal _
  obtain ⟨closed,unique⟩ := UnitarySourcePartition.dyadic_closed pr bal
  have root := seed_prime pr bal (by decide : Nat.Prime 109) (by decide) (by decide)
  have h5 := closed 109 root 5 (by decide) (by decide) (by decide)
  have h11 := closed 109 root 11 (by decide) (by decide) (by decide)
  have h3 := closed 5 h5 3 (by decide) (by decide) (by decide)
  have h := unique 3 h3 5 h5 11 h11 (by decide) (by decide)
  omega

/-- The additive one in the uniform ternary bound can occur only at
the binary exponent six. -/
theorem ternary_exception {n e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (div : 3^e ∣ n.factorization 2) : e ≤ Ω (oddCore n) ∨
      (n.factorization 2=6 ∧ e=1 ∧ Ω (oddCore n)=0) := by
  obtain ⟨B,raw⟩ := div
  have nz := Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)
  have pos : B≠0 := by rintro rfl; simp [raw] at nz
  by_cases big : 3 ≤ B
  · exact Or.inl (full_cubic_budget hn (raw.trans (Nat.mul_comm ..)) big)
  cases e with
  | zero => exact Or.inl (Nat.zero_le _)
  | succ k =>
    rcases (show B=1 ∨ B=2 by omega) with rfl|rfl
    · apply Or.inl
      have h := seed_and_cubic_tail (B:=3) (K:=1) (e:=k) hn (by rw [raw,pow_succ]; ring)
        (by decide) (fun _ => 9) (by decide) (fun _ => nine_charges)
      omega
    · cases k with
      | zero =>
        norm_num at raw
        by_cases z : Ω (oddCore n)=0
        · exact Or.inr ⟨raw,rfl,z⟩
        · exact Or.inl (by omega)
      | succ k =>
        apply Or.inl
        let D : Fin 2 → ℕ := ![185,109]
        have h := seed_and_cubic_tail (B:=18) (K:=2) (e:=k) hn (by rw [raw,pow_succ,pow_succ]; ring)
          (by decide) D (by decide) (fun i => by
            fin_cases i
            · exact one_eightyfive_charges
            · exact one_oh_nine_charges)
        omega

/-- The known squarefree-odd-part example at binary exponent six is unique. -/
theorem six_with_empty_core {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (six : n.factorization 2=6) (empty : Ω (oddCore n)=0) : n=87360 := by
  classical
  let P := n.primeFactors.erase 2
  let R := P.filter (fun p => 1<n.factorization p)
  have pr (p : ℕ) (hp : p∈P) := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
  have entries (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨pr p hp,ne_of_mem_erase hp⟩
  have corepos : 0<oddCore n := by
    apply prod_pos
    intro p hp
    exact pow_pos (pr p (mem_filter.mp hp).1).pos _
  have simple (p : ℕ) (hp : p∈P) : n.factorization p=1 := by
    have mem := Nat.mem_primeFactors.mp (mem_of_mem_erase hp)
    have pos := (pr p hp).factorization_pos_of_dvd hn.2.ne' mem.2.1
    by_contra ne
    have large : 1<n.factorization p := by omega
    have inR : p∈R := mem_filter.mpr ⟨hp,large⟩
    have divides : p^n.factorization p ∣ oddCore n :=
      dvd_prod_of_mem (fun q => q^n.factorization q) inR
    have lower := Nat.le_of_dvd corepos divides
    have first := Nat.le_self_pow (show n.factorization p≠0 by omega) p
    have prime := (pr p hp).two_le
    have bad := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1<oddCore n by omega)
    omega
  have two := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have raw := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance (N:=∅) hn two
    (fun p hp h2 _ => simple p (mem_erase.mpr ⟨h2,hp⟩))
  have bal : 65*(∏ p∈P,(p+1))=2^7*(∏p∈P,p) := by simpa [six,P] using raw
  have h5 := seed_prime entries bal (by decide : Nat.Prime 5) (by decide) (by decide)
  have h13 := seed_prime entries bal (by decide : Nat.Prime 13) (by decide) (by decide)
  have closed := (UnitarySourcePartition.dyadic_closed entries bal).1
  have h3 := closed 5 h5 3 (by decide) (by decide) (by decide)
  have h7 := closed 13 h13 7 (by decide) (by decide) (by decide)
  let S : Finset ℕ := {3,5,7,13}
  have sub : S ⊆ P := by
    intro p hp
    simp only [S,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  have vprod := prod_sdiff sub (f := fun p : ℕ => p)
  have vsucc := prod_sdiff sub (f := fun p : ℕ => p+1)
  have sumS : (∏p∈S,(p+1))=2688 := by decide
  have prodS : (∏p∈S,p)=1365 := by decide
  rw [←vsucc,←vprod,sumS,prodS] at bal
  have equal : (∏p∈P \ S,(p+1))=(∏p∈P \ S,p) := by omega
  have odd : Odd (∏p∈P \ S,p) := by
    apply Finset.prod_induction _ (fun z : ℕ => Odd z) (fun _ _ => Odd.mul) (by decide)
    intro p hp
    exact (pr p (mem_sdiff.mp hp).1).odd_of_ne_two (ne_of_mem_erase (mem_sdiff.mp hp).1)
  have noextra : P \ S=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have ho := (pr p (mem_sdiff.mp hp).1).odd_of_ne_two (ne_of_mem_erase (mem_sdiff.mp hp).1)
    have even := ho.add_one.two_dvd.trans (dvd_prod_of_mem (fun z : ℕ => z+1) hp)
    exact odd.not_two_dvd_nat (equal ▸ even)
  have total := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_primeFactors_pow_self hn.2.ne'
  have two_in := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,hn.2.ne'⟩
  rw [←mul_prod_erase _ _ two_in,six] at total
  have power : (∏p∈P,p^n.factorization p)=∏p∈P,p := prod_congr rfl fun p hp => by rw [simple p hp,pow_one]
  change 2^6*(∏p∈P,p^n.factorization p)=n at total
  rw [power,←vprod,noextra,prod_empty,one_mul,prodS] at total
  omega

/-- Among all unitary perfect numbers exactly 87360 escapes the bound
v₃(v₂(n)) ≤ Ω(oddCore n). -/
theorem ternary_except_87360 {n e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (div : 3^e ∣ n.factorization 2) : e ≤ Ω (oddCore n) ∨ n=87360 := by
  rcases ternary_exception hn div with h | ⟨six,_,empty⟩
  · exact Or.inl h
  · exact Or.inr (six_with_empty_core hn six empty)

/-- The exceptional integer actually attains the bound plus one. -/
theorem exceptional_number : Erdos1052.IsUnitaryPerfect 87360 ∧
    (87360:ℕ).factorization 2=6 ∧ Ω (oddCore 87360)=0 := by
  have formula := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.sum_udiv_eq_prod
    (n:=87360) (by decide)
  have split := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.sum_udiv_eq_sum_proper_add
    (n:=87360) (by decide)
  have sum : (∏ p∈(87360:ℕ).primeFactors,(1+p^(87360:ℕ).factorization p))=174720 := by decide +kernel
  rw [formula,sum] at split
  refine ⟨⟨by omega,by decide⟩,by decide +kernel,?_⟩
  have core : oddCore 87360=1 := by decide +kernel
  simp [core]

/-- Exact classification starting from the original unitary-perfect predicate. -/
theorem exceptional_set :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
      Ω (oddCore n)<(n.factorization 2).factorization 3} = {87360} := by
  ext n
  constructor
  · rintro ⟨hn,less⟩
    rcases ternary_except_87360 hn (Nat.ordProj_dvd (n.factorization 2) 3) with le | eq
    · omega
    · exact eq
  · rintro rfl
    obtain ⟨perfect,two,core⟩ := exceptional_number
    exact ⟨perfect,by rw [two,core]; decide +kernel⟩

end UnitaryCubicLayers
