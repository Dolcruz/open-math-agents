import UnitaryLayerBudget

/-! A missing first predecessor and a missing Mersenne exponent force a charge. -/

namespace UnitaryPredecessorGap

open Finset UnitaryLayerBudget
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step B_anti two_pow_of_no_odd_prime)

private def W (c : ℕ) : ℚ := ((c:ℚ)+1)/(c-1)
private def V (c : ℕ) : ℚ := (2*((c:ℚ)+1))/(2*c-1)

private theorem scales {c : ℕ} (hc : 2 ≤ c) :
    1+1/(c:ℚ) ≤ V c ∧ V c ≤ W c := by
  have h : (2:ℚ) ≤ c := by exact_mod_cast hc
  have pos : (0:ℚ) < c := by linarith
  have eq : 1+1/(c:ℚ)=((c:ℚ)+1)/c := by field_simp
  rw [eq]
  dsimp only [V,W]
  constructor
  · apply (div_le_div_iff₀ pos (by linarith)).mpr
    nlinarith
  · apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith

private theorem gap_step {c p : ℕ} (hc : 2 ≤ c) (gap : 4*c ≤ p+1) :
    (1+1/(c:ℚ))*W p ≤ V c := by
  have h : (2:ℚ) ≤ c := by exact_mod_cast hc
  have g : 4*(c:ℚ) ≤ p+1 := by exact_mod_cast gap
  have pos : (0:ℚ)<c := by linarith
  have eq : 1+1/(c:ℚ)=((c:ℚ)+1)/c := by field_simp
  rw [eq]
  dsimp only [W,V]
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos pos (by linarith)) (by linarith)).mpr
  nlinarith [mul_nonneg (show (0:ℚ) ≤ c+1 by linarith) (sub_nonneg.mpr g)]

private theorem gap_scalar {B : ℚ} (big : 16 ≤ B) {u : ℕ} (hu : 2 ≤ u) :
    (4*B/(4*B-3))*(32*B/(32*B-3)) < (1+1/B)/(1+1/B^u) := by
  have pos : 0<B := by linarith
  have base : (4*B/(4*B-3))*(32*B/(32*B-3)) < (1+1/B)/(1+1/B^2) := by
    have rhs : (1+1/B)/(1+1/B^2) = (B^2+B)/(B^2+1) := by field_simp
    rw [rhs,div_mul_div_comm]
    apply (div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (by positivity)).mpr
    nlinarith [mul_nonneg (sq_nonneg B) (show 0 ≤ 20*B-227 by linarith)]
  apply base.trans_le
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hi := one_div_le_one_div_of_le (by positivity : 0<B^2)
    (pow_le_pow_right₀ (show 1≤B by linarith) hu)
  linarith

/-- A dyadically closed group cannot supply a geometric factor when its
second possible Mersenne exponent and its first possible predecessor both fail. -/
theorem no_zero_forest {b u : ℕ} (even : Even b) (big : 4 ≤ b) (hu : 2 ≤ u)
    (skip : ¬(b+3).Prime) (Q : Finset ℕ) (pr : ∀ p ∈ Q,p.Prime ∧ p≠2)
    (closed : ∀ p ∈ Q,∀ q,q.Prime → q≠2 → q ∣ p+1 → q∈Q)
    (unique : ∀ q ∈ Q,∀ p ∈ Q,∀ r ∈ Q,q∣p+1 → q∣r+1 → p=r)
    (gap : ∀ c∈Q,∀ p∈Q,c+1=2^(b+1) → c∣p+1 → 4*c≤p+1) :
    (∏p ∈ Q,(1+1/(p:ℚ))) ≠ (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  classical
  intro value
  let M := 2^(b+1)-1
  let B : ℚ := (2:ℚ)^b
  have bp : 16 ≤ B := by
    calc (16:ℚ) = 2^4 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num) big
  have powpos : 0 < 2^(b+1) := by positivity
  have me : M+1=2^(b+1) := by dsimp [M]; omega
  have mq : (M:ℚ)+1=2*B := by
    have h : (M:ℚ)+1=(2:ℚ)^(b+1) := by exact_mod_cast me
    dsimp only [B]; rw [h,pow_succ]; ring
  have m2 : 2≤M := by
    have : (2:ℚ)≤M := by linarith
    exact_mod_cast this
  let β (c : ℕ) := if c=M then V c else W c
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let L := Q.filter (fun p => g p ∉ Q)
  have back (p : ℕ) (hp : p∈Q) (hc : g p∈Q) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ hc).1 (pr _ hc).2 (pr _ hp).1 (pr _ hp).2 (hg p).1
  have path := path_bound g β Q.card Q rfl (fun p hp => (pr p hp).1.pos)
    (fun p hp hc => by have := back p hp hc; have := (pr _ hc).1.two_le; omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => by
      by_cases eq : p=M
      · simpa [β,eq] using (scales m2).1
      · simpa [β,eq,W] using one_add_le_B (pr p hp).1.two_le)
    (fun p hp hc => by
      have hpW : β p ≤ W p := by
        by_cases he : p=M
        · simpa [β,he] using (scales m2).2
        · simp [β,he]
      apply (mul_le_mul_of_nonneg_left hpW (by positivity)).trans
      by_cases he : g p=M
      · simp only [β,if_pos he]
        exact gap_step (pr _ hc).1.two_le (gap _ hc p hp (he ▸ me) (hg p).1)
      · simpa [β,he,W] using B_step (pr _ hc).1.two_le (back p hp hc))
  have leaves (p : ℕ) (hp : p ∈ L) : p.Prime ∧ ∃ e : ℕ,p+1=2^e := by
    obtain ⟨hQ,hn⟩ := mem_filter.mp hp
    have one : g p=1 := by
      by_contra h
      obtain ⟨prime,odd,_⟩ := (hg p).2.2.1 h
      exact hn (closed p hQ (g p) prime odd (hg p).1)
    exact ⟨(pr p hQ).1,two_pow_of_no_odd_prime (fun q h h2 d =>
      Finset.notMem_empty q ((hg p).2.1 one q h h2 d))⟩
  have factor (p : ℕ) (hp : p∈L) : 2^b < p := by
    have sub : ({p}:Finset ℕ) ⊆ Q := by simpa using (mem_filter.mp hp).1
    have le := Finset.prod_le_prod_of_subset_of_one_le (f:=fun i : ℕ => 1+1/(i:ℚ))
      sub (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))
    simp only [prod_singleton,value] at le
    change 1+1/(p:ℚ) ≤ (1+1/B)/(1+1/B^u) at le
    have strict : (1+1/B)/(1+1/B^u)<1+1/B := by
      apply div_lt_self (by positivity)
      have h : 0 < 1/B^u := by positivity
      linarith
    by_contra! small
    have sp : 0 < (p:ℚ) := by exact_mod_cast (leaves p hp).1.pos
    have sb : (p:ℚ) ≤ B := by dsimp only [B]; exact_mod_cast small
    linarith [one_div_le_one_div_of_le sp sb]
  have other (p : ℕ) (hp : p∈L.erase M) :
      p.Prime ∧ 2^(b+3)<p ∧ ∃ e : ℕ,p+1=2^e := by
    have diff := ne_of_mem_erase hp
    have mem := mem_of_mem_erase hp
    obtain ⟨prime,e,he⟩ := leaves p mem
    have ep : e.Prime := Nat.Prime.of_mersenne (show (mersenne e).Prime by
      have h : mersenne e=p := by unfold mersenne; omega
      rwa [h])
    have low : b<e := by
      by_contra! le
      have := Nat.pow_le_pow_right (by decide : 0<2) le
      have := factor p mem
      omega
    have no1 : e≠b+1 := by intro h; rw [h,←me] at he; omega
    have eo := Nat.odd_iff.mp (ep.odd_of_ne_two (by omega))
    have eb := Nat.even_iff.mp even
    have ee : b+4≤e := by by_contra! lt; apply skip; rwa [show b+3=e by omega]
    have powle := Nat.pow_le_pow_right (by decide : 0<2) ee
    rw [show b+4=(b+3)+1 by omega,pow_succ] at powle
    have ample : 2 ≤ 2^(b+3) := by
      have := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤b+3 by omega)
      simpa using this
    exact ⟨prime,by omega,e,he⟩
  have tail := ForestMersenneTail.leaf_bound (even.add_odd (by decide : Odd 3)) (by omega)
    (L.erase M) other
  have tailB : (4*(2:ℚ)^(b+3))/(4*(2:ℚ)^(b+3)-3)=32*B/(32*B-3) := by
    dsimp only [B]; rw [pow_add]; norm_num; ring
  rw [tailB] at tail
  have bm : β M=4*B/(4*B-3) := by
    simp only [β,if_pos rfl,V]
    rw [show (M:ℚ)=2*B-1 by linarith]
    ring_nf
  have upper : (∏ p ∈ L,β p) ≤ (4*B/(4*B-3))*(32*B/(32*B-3)) := by
    have one : 1≤β M := by
      have := (scales m2).1
      simp only [β,if_pos rfl]
      exact (le_add_of_nonneg_right (by positivity)).trans this
    have prodEq : (∏ p ∈ L.erase M,β p)=(∏ p ∈ L.erase M, W p) :=
      prod_congr rfl fun p hp => by simp [β,ne_of_mem_erase hp]
    have lhs : (∏p ∈ L,β p) ≤ β M*(∏p ∈ L.erase M,β p) := by
      by_cases mem : M∈L
      · rw [mul_comm,prod_erase_mul _ _ mem]
      · rw [erase_eq_of_notMem mem]
        apply le_mul_of_one_le_left _ one
        apply prod_nonneg
        intro p hp
        have d : p≠M := by rintro rfl; exact mem hp
        have two := (leaves p hp).1.two_le
        have twoQ : (2:ℚ)≤p := by exact_mod_cast two
        simp only [β,if_neg d,W]
        exact div_nonneg (by positivity) (by linarith)
    rw [prodEq,bm] at lhs
    exact lhs.trans (mul_le_mul_of_nonneg_left tail (div_nonneg (by linarith) (by linarith)))
  change (∏p ∈ Q,(1+1/(p:ℚ)))=(1+1/B)/(1+1/B^u) at value
  exact (not_le_of_gt (gap_scalar bp hu)) (value ▸ path.trans upper)

/-- In this progression the next possible exponent is a multiple of three,
and the shortest possible predecessor is a proper multiple of eleven. -/
theorem six_mod_thirty {b u : ℕ} (res : b % 30=6) (hu : 2 ≤ u) : Obstructed b u := by
  intro Q pr closed unique
  have even : Even b := Nat.even_iff.mpr (by omega)
  have skip : ¬(b+3).Prime := by
    intro prime
    have dvd : 3 ∣ b+3 := by omega
    have := (Nat.dvd_prime prime).mp dvd
    omega
  apply no_zero_forest even (by omega) hu skip Q pr closed unique
  intro c hc p hp cm dvd
  have cop := (Nat.coprime_primes Nat.prime_two (pr c hc).1).mpr (Ne.symm (pr c hc).2)
  have two : 2 ∣ p+1 := ((pr p hp).1.odd_of_ne_two (pr p hp).2).add_one.two_dvd
  obtain ⟨k,hk⟩ := cop.mul_dvd_of_dvd_of_dvd two dvd
  have nonzero : k≠0 := by rintro rfl; simp at hk
  by_cases low : k=1
  · rw [low,mul_one] at hk
    have eq : p+3=2^(b+2) := by
      rw [show b+2=(b+1)+1 by omega,pow_succ,←cm]
      omega
    have congr : 2^(b+2) ≡ 3 [MOD 11] := by
      rw [show b+2=10*(b/10)+8 by omega,pow_add,pow_mul]
      exact (((by decide : 2^10 ≡ 1 [MOD 11]).pow (b/10)).mul_right (2^8)).trans (by simp; decide)
    change 2^(b+2)%11=3%11 at congr
    rw [←eq] at congr
    have d : 11 ∣ p := by omega
    have eqp := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) (pr p hp).1).mp d
    have ample := Nat.pow_le_pow_right (by decide : 0<2) (show 7≤b+1 by omega)
    norm_num at ample
    omega
  · have le := Nat.mul_le_mul_left (2*c) (show 2≤k by omega)
    omega

private theorem sign_mod_five {s j : ℕ} (parity : (s+j)%2=0) :
    (2^s*3^j)%5=1 ∨ (2^s*3^j)%5=4 := by
  have h : 2^s*3^j ≡ 2^(s+3*j) [MOD 5] := by
    rw [pow_add,pow_mul]
    exact ((by decide : 3 ≡ 2^3 [MOD 5]).pow j).mul_left _
  have h' : 2^(s+3*j) ≡ 2^((s+3*j)%4) [MOD 5] := by
    conv_lhs => rw [show s+3*j=4*((s+3*j)/4)+(s+3*j)%4 by omega,pow_add,pow_mul]
    simpa using (((by decide : 2^4 ≡ 1 [MOD 5]).pow ((s+3*j)/4)).mul_right (2^((s+3*j)%4)))
  have both := h.trans h'
  rcases (show (s+3*j)%4=0 ∨ (s+3*j)%4=2 by omega) with hz | ht
  · rw [hz] at both; exact Or.inl both
  · rw [ht] at both; exact Or.inr both

/-- On the ternary chain, every positive index of the same parity as s
costs a prime factor of the repeated odd core. -/
theorem ternary_obstruction {s j : ℕ} (sp : 0<s) (jp : 0<j) (parity : (s+j)%2=0) :
    Obstructed (2^s*3^j) 3 := by
  have de : 2 ∣ 2^s := dvd_pow_self 2 sp.ne'
  have dt : 3 ∣ 3^j := dvd_pow_self 3 jp.ne'
  have two : 2 ∣ 2^s*3^j := de.trans (dvd_mul_right _ _)
  have three : 3 ∣ 2^s*3^j := dt.trans (dvd_mul_left _ _)
  have pos : 0<2^s*3^j := by positivity
  rcases sign_mod_five parity with one | four
  · apply six_mod_thirty (by omega) (by decide)
  · apply obstruction_of_composite _ (by omega) (by decide)
    intro prime
    have d : 5 ∣ 2^s*3^j+1 := by omega
    have := (Nat.dvd_prime prime).mp d
    omega

open scoped ArithmeticFunction.Omega

/-- A parity-sensitive bound, simultaneous at every positive dyadic level. -/
theorem ternary {n s e v t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (eq : n.factorization 2=2^s*3^e*v) (vo : Odd v)
    (sp : 0<s) (tp : 0<t) (parity : (s+t)%2=0) :
    e ≤ t+2*Ω (oddCore n) := by
  classical
  let h := Ω (oddCore n)
  by_contra! bad
  let f : Fin (h+1) ↪ Fin e := ⟨fun i => ⟨t+2*i.val,by
    have := i.isLt
    change t+2*h<e at bad
    omega⟩,fun i j he => Fin.ext (by
    have hval := congrArg Fin.val he
    change t+2*i.val=t+2*j.val at hval
    omega)⟩
  let J := univ.map f
  have cap := mixed_chain_of_obstruction hn (N:=e) (fun j => 2^s*3^j) (fun _ => 3)
    (fun j _ => ⟨by decide,by rw [pow_succ]; ring⟩) eq vo J (by
      intro j hj
      obtain ⟨i,_,rfl⟩ := mem_map.mp hj
      change 3 ≤ 2^s*3^(t+2*i.val) ∧ Obstructed (2^s*3^(t+2*i.val)) 3 ∧ 2≤3
      have one := Nat.one_le_two_pow (n:=s)
      have lower := Nat.le_self_pow (show t+2*i.val≠0 by omega) 3
      exact ⟨by nlinarith,ternary_obstruction sp (by omega) (by omega),by decide⟩)
  simp only [J,card_map,card_univ,Fintype.card_fin] at cap
  change h+1≤h at cap
  omega

end UnitaryPredecessorGap
