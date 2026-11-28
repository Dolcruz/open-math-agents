import Mathlib

namespace DenseIntervalCover
open Finset

/-- Move a point of the cube along a dependence until one coordinate
reaches a face. A zero step is allowed when a face is already reached. -/
private theorem face {α E : Type*} [AddCommGroup E] [Module ℚ E]
    (A : Finset α) (v : α → E) (x : α → ℚ)
    (hx : ∀ a ∈ A, 0 ≤ x a ∧ x a ≤ 1) (dep : ¬LinearIndepOn ℚ v A) :
    ∃ (y : α → ℚ) (j : α), j ∈ A ∧ (y j = 0 ∨ y j = 1) ∧
        (∀ a ∈ A, 0 ≤ y a ∧ y a ≤ 1) ∧ ∑ a ∈ A, y a • v a = ∑ a ∈ A, x a • v a := by
  classical
  obtain ⟨f,hf,i,hi,hfi⟩ := not_linearIndepOn_finset_iff.mp dep
  let T := A.filter (fun a => f a ≠ 0)
  let step := fun a => if 0 < f a then (1 - x a) / f a else x a / (- f a)
  obtain ⟨j,hj,minimum⟩ := T.exists_min_image step ⟨i,mem_filter.mpr ⟨hi,hfi⟩⟩
  obtain ⟨hjA,hfj⟩ := mem_filter.mp hj
  have t0 : 0 ≤ step j := by
    dsimp [step]
    split_ifs with h
    · exact div_nonneg (sub_nonneg.mpr (hx j hjA).2) h.le
    · exact div_nonneg (hx j hjA).1 (by linarith)
  let y := fun a => x a + step j * f a
  refine ⟨y,j,hjA,?_,?_,?_⟩
  · by_cases h : 0 < f j
    · right
      simp [y,step,h,div_mul_cancel₀ _ hfj]
    · left
      dsimp [y,step]
      rw [if_neg h]
      field_simp
      ring
  · intro a ha
    obtain ⟨h0,h1⟩ := hx a ha
    by_cases fz : f a = 0
    · simpa [y,fz] using And.intro h0 h1
    have m := minimum a (mem_filter.mpr ⟨ha,fz⟩)
    by_cases fp : 0 < f a
    · change step j ≤ (if 0 < f a then _ else _) at m
      rw [if_pos fp] at m
      have upper := (le_div_iff₀ fp).mp m
      exact ⟨add_nonneg h0 (mul_nonneg t0 fp.le),by dsimp [y]; linarith⟩
    · have fn : 0 < - f a := by rcases lt_or_gt_of_ne fz with h | h <;> linarith
      change step j ≤ (if 0 < f a then _ else _) at m
      rw [if_neg fp] at m
      have lower := (le_div_iff₀ fn).mp m
      have nonpos := mul_nonpos_of_nonneg_of_nonpos t0 (le_of_not_gt fp)
      constructor <;> dsimp [y] <;> linarith
  · simp only [y, add_smul, mul_smul, sum_add_distrib, ← smul_sum, hf, smul_zero, add_zero]

/-- Preserve a rational weighted sum in dimension r while leaving at most
r fractional coordinates. -/
theorem sparse_cube {α E : Type*} [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E]
    (A : Finset α) (v : α → E) (x : α → ℚ) (hx : ∀ a ∈ A, 0 ≤ x a ∧ x a ≤ 1) :
    ∃ y : α → ℚ, (∀ a ∈ A, 0 ≤ y a ∧ y a ≤ 1) ∧
      (A.filter (fun a => 0 < y a ∧ y a < 1)).card ≤ Module.finrank ℚ E ∧
      ∑ a ∈ A, y a • v a = ∑ a ∈ A, x a • v a := by
  classical
  induction A using Finset.strongInductionOn generalizing x with
  | _ A ih =>
    by_cases small : A.card ≤ Module.finrank ℚ E
    · exact ⟨x,hx,(card_filter_le ..).trans small,rfl⟩
    have dep : ¬LinearIndepOn ℚ v A := fun h =>
      small (by simpa using h.fintype_card_le_finrank)
    obtain ⟨z,j,hj,boundary,hz,eq⟩ := face A v x hx dep
    obtain ⟨y,hy,sparse,eq'⟩ := ih (A.erase j) (erase_ssubset hj) z
      (fun a ha => hz a (mem_of_mem_erase ha))
    let w := fun a => if a = j then z j else y a
    have eraseEq : ∀ a ∈ A.erase j, w a = y a := fun a ha => if_neg (ne_of_mem_erase ha)
    refine ⟨w,?_,?_,?_⟩
    · intro a ha
      by_cases h : a = j
      · simpa [w,h] using hz j hj
      · simpa [w,h] using hy a (mem_erase.mpr ⟨h,ha⟩)
    · have eqf : A.filter (fun a => 0 < w a ∧ w a < 1) =
                  (A.erase j).filter (fun a => 0 < y a ∧ y a < 1) := by
        ext a
        by_cases h : a = j
        · rcases boundary with b | b <;> simp [w,h,b]
        · simp [w,h]
      rwa [eqf]
    · rw [← eq, ← add_sum_erase A (fun a => w a • v a) hj,
        ← add_sum_erase A (fun a => z a • v a) hj]
      have ew : (∑ a ∈ A.erase j, w a • v a) = ∑ a ∈ A.erase j, y a • v a :=
        sum_congr rfl (fun a ha => by rw [eraseEq a ha])
      change w j • v j + _ = _
      rw [show w j = z j from if_pos rfl]
      exact congrArg (z j • v j + ·) (ew.trans eq')

/-- A fractional cover rounds up at an additive cost of at most one
coordinate per constraint, plus one for total mass. -/
theorem round_cover {α ρ : Type*} [Fintype ρ] (I : Finset α) (v : α → ρ → ℚ)
    (nonneg : ∀ a ∈ I, ∀ j, 0 ≤ v a j) (x : α → ℚ) (hx : ∀ a ∈ I, 0 ≤ x a ∧ x a ≤ 1) :
    ∃ B ⊆ I, (B.card : ℚ) ≤ (∑ a ∈ I, x a) + Fintype.card ρ + 1 ∧
      ∀ j, (∑ a ∈ I, x a * v a j) ≤ ∑ a ∈ B, v a j := by
  classical
  let V (a : α) (j : Option ρ) : ℚ := j.elim 1 (v a)
  obtain ⟨y,hy,hfrac,eq⟩ := sparse_cube I V x hx
  let B := I.filter (fun a => 0 < y a)
  let F := I.filter (fun a => 0 < y a ∧ y a < 1)
  have e (j : Option ρ) : (∑ a ∈ I, y a * V a j) = ∑ a ∈ I, x a * V a j := by
    simpa [Finset.sum_apply, Pi.smul_apply,smul_eq_mul] using congrFun eq j
  have mass : I.sum y = I.sum x := by simpa [V] using e none
  have err : F.card ≤ Fintype.card ρ + 1 := by
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_option] using hfrac
  refine ⟨B,filter_subset _ _,?_,?_⟩
  · have pt (a : α) (ha : a ∈ I) :
        (if 0 < y a then (1 : ℚ) else 0) ≤ y a + if 0 < y a ∧ y a < 1 then 1 else 0 := by
      obtain ⟨h0,h1⟩ := hy a ha
      by_cases hp : 0 < y a <;> by_cases hlt : y a < 1 <;> simp [hp,hlt] <;> linarith
    have h := sum_le_sum pt
    rw [sum_add_distrib, mass] at h
    have cast_count (P : α → Prop) [DecidablePred P] :
        (((I.filter P).card : ℕ) : ℚ) = ∑ a ∈ I, if P a then 1 else 0 := by
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [← cast_count, ← cast_count] at h
    have err' : (F.card : ℚ) ≤ Fintype.card ρ + 1 := by exact_mod_cast err
    change (B.card : ℚ) ≤ I.sum x + F.card at h
    linarith
  · intro j
    have ej : (∑ a ∈ I, y a * v a j) = ∑ a ∈ I, x a * v a j := by
      simpa [V] using e (some j)
    rw [← ej]
    change _ ≤ ∑ a ∈ I.filter _, v a j
    rw [sum_filter]
    apply sum_le_sum
    intro a ha
    obtain ⟨lo,hi⟩ := hy a ha
    have val := nonneg a ha j
    split_ifs with pos
    · exact mul_le_of_le_one_left val hi
    · have yz : y a = 0 := by linarith
      simp [yz]

def multiples (S : Finset ℕ) (d : ℕ) := (S.filter (fun a => d ∣ a)).card

/-- Discount every eligible host by the same fraction. Rows on which
this discount could overspend the surplus are disjoint from the eligible set. -/
theorem discount (I A D C : Finset ℕ) (hC : C ⊆ I) (t : ℚ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (capacity : ∀ d ∈ D, multiples A d ≤ multiples I d)
    (safe : ∀ d ∈ D, (∀ a ∈ C, ¬d ∣ a) ∨
        (multiples A d : ℚ) ≤ (1-t)*multiples I d) :
    ∃ B ⊆ I, (B.card : ℚ) ≤ I.card - t*C.card + D.card + 1 ∧
        ∀ d ∈ D, multiples A d ≤ multiples B d := by
  classical
  let x := fun a : ℕ => if a ∈ C then (1-t) else 1
  let v := fun (a : ℕ) (d : ↥D) => if (d : ℕ) ∣ a then (1 : ℚ) else 0
  have cnt (S : Finset ℕ) (d : ↥D) :
      (multiples S d : ℚ) = ∑ a ∈ S, v a d := by
    simp only [multiples,card_filter,v,Nat.cast_sum]
    apply sum_congr rfl
    intro a _
    split_ifs <;> norm_num
  obtain ⟨B,hBI,cost,cover⟩ := round_cover I v
    (fun a _ d => by dsimp [v]; split_ifs <;> norm_num)
    x (fun a _ => by dsimp [x]; split_ifs <;> constructor <;> linarith)
  have xc (a : ℕ) : x a = 1 - (if a ∈ C then t else 0) := by
    by_cases h : a ∈ C <;> simp [x,h]
  have f : I.filter (fun a => a ∈ C) = C := by ext a; simp; exact fun hc => hC hc
  have mass : I.sum x = I.card - t*C.card := by
    simp_rw [xc, sum_sub_distrib, ← sum_filter, f, sum_const, nsmul_eq_mul]
    ring
  refine ⟨B,hBI,by simpa [mass] using cost,?_⟩
  intro d hd
  let j : ↥D := ⟨d,hd⟩
  have goalrat : (multiples A d : ℚ) ≤ multiples B d := by
    rw [cnt B j]
    apply le_trans _ (cover j)
    rcases safe d hd with untouched | light
    · have h := capacity d hd
      have base : (multiples A d : ℚ) ≤ multiples I d := by exact_mod_cast h
      rw [cnt I j] at base
      apply base.trans (sum_le_sum (fun a _ => ?_))
      by_cases ha : a ∈ C
      · have hn := untouched a ha
        simp [v,j,hn]
      · simp [x,ha]
    · rw [cnt I j, mul_sum] at light
      apply light.trans (sum_le_sum (fun a _ => ?_))
      have h : 1-t ≤ x a := by dsimp [x]; split_ifs <;> linarith
      apply mul_le_mul_of_nonneg_right h
      dsimp [v]
      split_ifs <;> norm_num
  exact_mod_cast goalrat

def powersThrough (M : ℕ) : Finset ℕ := (Icc 1 M).filter IsPrimePow

private theorem layer_sum (S : Finset ℕ) (v : ℕ → ℕ) (K : ℕ) (hK : ∀ a ∈ S, v a ≤ K) :
    (∑ i ∈ range K, (S.filter (fun a => i+1 ≤ v a)).card) = ∑ a ∈ S, v a := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  have h : (range K).filter (fun i => i+1 ≤ v a) = range (v a) := by
    ext i
    simp only [mem_filter,mem_range]
    specialize hK a ha
    omega
  rw [← card_filter, h, card_range]

theorem product_cover {M : ℕ} {A B : Finset ℕ} (hA : A ⊆ Ioc 0 M)
    (pos : ∀ b ∈ B, b ≠ 0)
    (rows : ∀ d ∈ powersThrough M, multiples A d ≤ multiples B d) :
    (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  have ap : ∀ a ∈ A, a ≠ 0 := fun a ha => (mem_Ioc.mp (hA ha)).1.ne'
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr ap) (prod_ne_zero_iff.mpr pos)).mp
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_prod_apply ap, Nat.factorization_prod_apply pos]
    let v := fun a : ℕ => a.factorization p
    let K := (A ∪ B).sup v
    rw [← layer_sum A v K (fun a ha => le_sup (f:=v) (mem_union_left B ha)),
        ← layer_sum B v K (fun b hb => le_sup (f:=v) (mem_union_right A hb))]
    apply sum_le_sum
    intro i _
    let d := p^(i+1)
    have eqc (S : Finset ℕ) (hs : ∀ a ∈ S, a ≠ 0) :
        (S.filter (fun a => i+1 ≤ v a)).card = multiples S d := by
      unfold multiples
      congr 1
      ext a
      by_cases ha : a ∈ S
      · simp [ha,d,v,hp.pow_dvd_iff_le_factorization (hs a ha)]
      · simp [ha]
    rw [eqc A ap,eqc B pos]
    by_cases h : d ≤ M
    · exact rows d (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos,h⟩,
        hp.isPrimePow.pow (Nat.succ_ne_zero i)⟩)
    · have emp : A.filter (fun a => d ∣ a) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro a ha hd
        obtain ⟨hap,ham⟩ := mem_Ioc.mp (hA ha)
        exact h ((Nat.le_of_dvd hap hd).trans ham)
      simp [multiples,emp]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

/-- An upper bound on cover size for arbitrary inputs, using one finite
set of interval positions where a uniform discount can be paid. -/
theorem interval_certificate {A C : Finset ℕ} {M x : ℕ} (hA : A ⊆ Ioc 0 M)
    (hC : C ⊆ Ioc x (x+M)) {t : ℚ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (capacity : ∀ d ∈ powersThrough M, multiples A d ≤ multiples (Ioc x (x+M)) d)
    (safe : ∀ d ∈ powersThrough M, (∀ a ∈ C, ¬d ∣ a) ∨
        (multiples A d : ℚ) ≤ (1-t)*multiples (Ioc x (x+M)) d) :
    ∃ B ⊆ Ioc x (x+M), (B.card : ℚ) ≤ M - t*C.card + (powersThrough M).card + 1 ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  obtain ⟨B,sub,cost,rows⟩ := discount _ _ _ _ hC t ht ht1 capacity safe
  refine ⟨B,sub,by simpa using cost,product_cover hA (fun b hb => ?_) rows⟩
  have := (mem_Ioc.mp (sub hb)).1
  omega

private theorem prefix_count (M d : ℕ) : multiples (Ioc 0 M) d = M/d := by
  unfold multiples
  rw [← Nat.card_multiples' M d]
  congr 1
  ext a
  simp only [mem_filter,mem_Ioc,mem_range]
  omega

private theorem shift (M x d : ℕ) :
    M/d ≤ multiples (Ioc x (x+M)) d ∧ multiples (Ioc x (x+M)) d ≤ M/d+1 := by
  have e : (Ioc x (x+M)).filter (fun a => d ∣ a) =
      ((Ioc 0 (x+M)).filter (fun a => d ∣ a)) \ ((Ioc 0 x).filter (fun a => d ∣ a)) := by
    ext a
    simp only [mem_filter,mem_Ioc,mem_sdiff]
    omega
  have sub : (Ioc 0 x).filter (fun a => d ∣ a) ⊆ (Ioc 0 (x+M)).filter (fun a => d ∣ a) := by
    apply filter_subset_filter
    intro a ha
    simp only [mem_Ioc] at *
    exact ⟨ha.1,by omega⟩
  unfold multiples
  rw [e,card_sdiff_of_subset sub]
  change _ ≤ multiples (Ioc 0 (x+M)) d - multiples (Ioc 0 x) d ∧
    multiples (Ioc 0 (x+M)) d - multiples (Ioc 0 x) d ≤ _
  rw [prefix_count,prefix_count]
  constructor
  · have h : x/d + M/d ≤ (x+M)/d := Nat.div_add_div_le_add_div
    omega
  · apply Nat.sub_le_iff_le_add.mpr
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Nat.add_div_le_div_add_div_add_one x M d

/-- A shift-independent finite cover bound. Every prime-power row with
too little spare capacity must have a divisor in H. -/
theorem protected_cover {M : ℕ} (x : ℕ) (A H : Finset ℕ) (hA : A ⊆ Ioc 0 M)
    {t : ℚ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (protect : ∀ d ∈ powersThrough M, (∃ h ∈ H, h ∣ d) ∨
        (multiples A d : ℚ) ≤ (1-t)*((M/d : ℕ) : ℚ)) :
    ∃ B ⊆ Ioc x (x+M), (B.card : ℚ) ≤ M - t*(M - ((∑ h ∈ H, (M/h+1) : ℕ) : ℚ)) +
        (powersThrough M).card + 1 ∧ (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  let I := Ioc x (x+M)
  let C := I.filter (fun a => ∀ h ∈ H, ¬h ∣ a)
  have supply (d : ℕ) : multiples A d ≤ multiples I d := by
    have h : multiples A d ≤ multiples (Ioc 0 M) d := card_le_card (filter_subset_filter _ hA)
    rw [prefix_count] at h
    exact h.trans (shift M x d).1
  obtain ⟨B,sub,cost,dvd⟩ := interval_certificate hA (C:=C) (x:=x)
      (filter_subset _ _) ht ht1 (fun d _ => supply d) (by
    intro d hd
    rcases protect d hd with ⟨h,hh,hdv⟩ | light
    · exact Or.inl (fun a ha hh' => (mem_filter.mp ha).2 h hh (hdv.trans hh'))
    · exact Or.inr (light.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (shift M x d).1)
        (sub_nonneg.mpr ht1))))
  let U := H.biUnion (fun h => I.filter (fun a => h ∣ a))
  have inc : I ⊆ C ∪ U := by
    intro a ha
    by_cases clean : ∀ h ∈ H, ¬h ∣ a
    · exact mem_union_left U (mem_filter.mpr ⟨ha,clean⟩)
    · push Not at clean
      obtain ⟨h,hh,hd⟩ := clean
      exact mem_union_right C (mem_biUnion.mpr ⟨h,hh,mem_filter.mpr ⟨ha,hd⟩⟩)
  have hu : U.card ≤ ∑ h ∈ H, (M/h+1) :=
    card_biUnion_le.trans (sum_le_sum (fun h _ => (shift M x h).2))
  have hc : M ≤ C.card + ∑ h ∈ H, (M/h+1) := by
    have hi := ((card_le_card inc).trans (card_union_le _ _)).trans (Nat.add_le_add_left hu C.card)
    simpa [I] using hi
  have hr : (M : ℚ) - ((∑ h ∈ H, (M/h+1) : ℕ) : ℚ) ≤ C.card := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast hc
  exact ⟨B,sub,by linarith [mul_le_mul_of_nonneg_left hr ht],dvd⟩

def heavy (A : Finset ℕ) (M : ℕ) (t : ℚ) : Finset ℕ :=
  (powersThrough M).filter (fun d => (1-t)*((M/d : ℕ) : ℚ) < multiples A d)

def minimalPowers (D : Finset ℕ) : Finset ℕ :=
  D.filter (fun h => ∀ s ∈ D, s ∣ h → s = h)

theorem minimal_divisor {D : Finset ℕ} {d : ℕ} (hd : d ∈ D) (hd₀ : d ≠ 0) :
    ∃ h ∈ minimalPowers D, h ∣ d := by
  let S := D.filter (fun h => h ∣ d)
  have ne : S.Nonempty := ⟨d,mem_filter.mpr ⟨hd,dvd_refl _⟩⟩
  let h := S.min' ne
  obtain ⟨hD,hdv⟩ := mem_filter.mp (S.min'_mem ne)
  have h₀ : 0 < h := Nat.pos_of_dvd_of_pos hdv (Nat.pos_of_ne_zero hd₀)
  refine ⟨h,mem_filter.mpr ⟨hD,?_⟩,hdv⟩
  intro s hs sd
  exact (Nat.le_of_dvd h₀ sd).antisymm (S.min'_le s (mem_filter.mpr ⟨hs,sd.trans hdv⟩))

theorem minimal_coprime {D : Finset ℕ} (prime_powers : ∀ h ∈ D, IsPrimePow h)
    {h k : ℕ} (hh : h ∈ minimalPowers D) (hk : k ∈ minimalPowers D) (hne : h ≠ k) :
    h.Coprime k := by
  obtain ⟨hd,hm⟩ := mem_filter.mp hh
  obtain ⟨kd,km⟩ := mem_filter.mp hk
  obtain ⟨p,i,hp,_,rfl⟩ := (isPrimePow_nat_iff h).mp (prime_powers h hd)
  obtain ⟨q,j,hq,_,rfl⟩ := (isPrimePow_nat_iff k).mp (prime_powers k kd)
  apply Nat.coprime_pow_primes _ _ hp hq
  rintro rfl
  rcases le_total i j with le | le
  · exact hne (km _ hd (pow_dvd_pow p le))
  · exact hne (hm _ kd (pow_dvd_pow p le)).symm

theorem heavy_cover {M : ℕ} (x : ℕ) (A : Finset ℕ) (hA : A ⊆ Ioc 0 M)
    {t : ℚ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ B ⊆ Ioc x (x+M), (B.card : ℚ) ≤ M -
        t*(M - ((∑ h ∈ minimalPowers (heavy A M t), (M/h+1) : ℕ) : ℚ)) +
        (powersThrough M).card + 1 ∧ (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  apply protected_cover x A _ hA ht ht1
  intro d hd
  by_cases h : (1-t)*((M/d : ℕ) : ℚ) < multiples A d
  · exact Or.inl (minimal_divisor (mem_filter.mpr ⟨hd,h⟩) (mem_filter.mp hd).2.ne_zero)
  · exact Or.inr (le_of_not_gt h)

/-- Extend a chosen set of hosts by at most one host per missing layer
occurrence. The positive part is natural-number subtraction. -/
theorem repair {A C : Finset ℕ} {M x : ℕ} (hA : A ⊆ Ioc 0 M) (hC : C ⊆ Ioc x (x+M)) :
    ∃ B ⊆ Ioc x (x+M), C ⊆ B ∧
      B.card ≤ C.card + ∑ d ∈ powersThrough M, (multiples A d - multiples C d) ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  let I := Ioc x (x+M)
  let fresh (d : ℕ) := I.filter (fun a => d ∣ a) \ C.filter (fun a => d ∣ a)
  have avail (d : ℕ) : multiples A d - multiples C d ≤ (fresh d).card := by
    have h : multiples A d ≤ multiples (Ioc 0 M) d := card_le_card (filter_subset_filter _ hA)
    rw [prefix_count] at h
    have sub := filter_subset_filter (fun a => d ∣ a) hC
    rw [show (fresh d).card = multiples I d - multiples C d from card_sdiff_of_subset sub]
    exact Nat.sub_le_sub_right (h.trans (shift M x d).1) _
  choose E sub size using fun d => exists_subset_card_eq (avail d)
  let extra := (powersThrough M).biUnion E
  let B := C ∪ extra
  have hBI : B ⊆ I := by
    apply union_subset hC
    intro b hb
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp (mem_sdiff.mp (sub d hd)).1).1
  refine ⟨B,hBI,subset_union_left,?_,product_cover hA (fun b hb => ?_) ?_⟩
  · have er : extra.card ≤ ∑ d ∈ powersThrough M, (multiples A d - multiples C d) :=
      card_biUnion_le.trans_eq (sum_congr rfl (fun d _ => size d))
    exact (card_union_le ..).trans (Nat.add_le_add_left er _)
  · have := (mem_Ioc.mp (hBI hb)).1
    omega
  · intro d hd
    let old := C.filter (fun a => d ∣ a)
    have dj : Disjoint old (E d) := Finset.disjoint_left.mpr
      (fun a ho he => (mem_sdiff.mp (sub d he)).2 ho)
    have inc : old ∪ E d ⊆ B.filter (fun a => d ∣ a) := by
      intro z hz
      rcases mem_union.mp hz with ho | he
      · obtain ⟨hzc,div⟩ := mem_filter.mp ho
        exact mem_filter.mpr ⟨mem_union_left _ hzc,div⟩
      · exact mem_filter.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨d,hd,he⟩),
          (mem_filter.mp (mem_sdiff.mp (sub d he)).1).2⟩
    have enough := card_le_card inc
    rw [card_union_of_disjoint dj,size] at enough
    change multiples C d + (multiples A d - multiples C d) ≤ multiples B d at enough
    omega

private theorem residue_count (M x q r : ℕ) (hq : 0 < q) :
    let N := ((Ioc x (x+M)).filter (fun a => Nat.ModEq q a r)).card
    M/q ≤ N ∧ N ≤ M/q+1 := by
  let k := q - r%q
  have off : Nat.ModEq q (r+k) 0 := by
    have h := ((Nat.mod_modEq r q).symm.add_right k)
    have eq : r%q+k = q := Nat.add_sub_of_le (Nat.mod_lt r hq).le
    rw [eq] at h
    exact h.trans Nat.modulus_modEq_zero
  have iff' (a : ℕ) : Nat.ModEq q a r ↔ q ∣ a+k :=
    ⟨fun h => Nat.modEq_zero_iff_dvd.mp ((h.add_right k).trans off),
      fun h => Nat.ModEq.add_right_cancel' k (h.modEq_zero_nat.trans off.symm)⟩
  have e : ((Ioc x (x+M)).filter (fun a => Nat.ModEq q a r)).card =
      multiples (Ioc (x+k) (x+k+M)) q := by
    apply card_bij (fun a _ => a+k)
    · intro a ha
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      obtain ⟨lo,hi⟩ := mem_Ioc.mp ha
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,(iff' a).mp h⟩
    · intros
      omega
    · intro b hb
      obtain ⟨hb,h⟩ := mem_filter.mp hb
      obtain ⟨lo,hi⟩ := mem_Ioc.mp hb
      have eq : b-k+k = b := by omega
      refine ⟨b-k,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,(iff' _).mpr ?_⟩,eq⟩
      rwa [eq]
  dsimp only
  rw [e]
  exact shift M (x+k) q

private def fiber (M x q r d : ℕ) := ((Ioc x (x+M)).filter (fun a => d ∣ a ∧ a%q=r)).card

private theorem fiber_drift (M x y q r d : ℕ) (hq : 0 < q) (hd : 0 < d) :
    fiber M x q r d ≤ fiber M y q r d + 1 := by
  by_cases has : ∃ a, d ∣ a ∧ a%q=r
  · obtain ⟨a,da,ra⟩ := has
    let L := Nat.lcm q d
    have iff' (b : ℕ) : (d ∣ b ∧ b%q=r) ↔ Nat.ModEq L b a := by
      constructor
      · rintro ⟨db,rb⟩
        exact Nat.mod_lcm (show Nat.ModEq q b a from rb.trans ra.symm)
          (db.modEq_zero_nat.trans da.modEq_zero_nat.symm)
      · intro h
        have hq' := h.of_dvd (Nat.dvd_lcm_left q d)
        have hd' := h.of_dvd (Nat.dvd_lcm_right q d)
        exact ⟨Nat.modEq_zero_iff_dvd.mp (hd'.trans da.modEq_zero_nat),
          (show b % q = a % q from hq').trans ra⟩
    have he (z : ℕ) : fiber M z q r d = ((Ioc z (z+M)).filter (fun b => Nat.ModEq L b a)).card := by
      simp only [fiber, iff']
    have hL : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hq.ne' hd.ne')
    rw [he,he]
    exact (residue_count M x L a hL).2.trans (Nat.succ_le_succ (residue_count M y L a hL).1)
  · have eq : (Ioc x (x+M)).filter (fun a => d ∣ a ∧ a%q=r) = ∅ :=
      filter_eq_empty_iff.mpr (fun a _ ha => has ⟨a,ha⟩)
    simp [fiber,eq]

def periodic (M x q : ℕ) (R : Finset ℕ) := (Ioc x (x+M)).filter (fun a => a%q ∈ R)

private theorem sum_fibers (M x q d : ℕ) (R : Finset ℕ) :
    ∑ r ∈ R, fiber M x q r d = multiples (periodic M x q R) d := by
  have eq := sum_card_fiberwise_eq_card_filter ((Ioc x (x+M)).filter (fun a => d ∣ a))
    R (fun a => a%q)
  simpa only [fiber,periodic,multiples,filter_filter, and_comm] using eq

/-- For a union of K residue classes, every interval has a cover using
at most n + K (1 + number of prime powers through M) hosts. -/
theorem periodic_cover (M x q : ℕ) (hq : 0 < q) (R : Finset ℕ) :
    ∃ B ⊆ Ioc x (x+M), B.card ≤ (periodic M 0 q R).card +
      R.card*(1+(powersThrough M).card) ∧
      (∏ a ∈ periodic M 0 q R, a) ∣ ∏ b ∈ B, b := by
  let A := periodic M 0 q R
  let C := periodic M x q R
  have drift (z w d : ℕ) (hd : 0 < d) : multiples (periodic M z q R) d ≤
      multiples (periodic M w q R) d + R.card := by
    have h := sum_le_sum (s:=R) (fun r _ => fiber_drift M z w q r d hq hd)
    simpa [sum_add_distrib,sum_fibers] using h
  obtain ⟨B,sub,_,size,dvd⟩ := repair (A:=A) (C:=C) (M:=M) (x:=x)
    (by simp [A,periodic])
    (filter_subset _ _)
  have csize : C.card ≤ A.card+R.card := by simpa [A,C,multiples] using drift x 0 1 (by decide)
  have loss : (∑ d ∈ powersThrough M, (multiples A d - multiples C d)) ≤
      (powersThrough M).card * R.card := by
    calc
      _ ≤ ∑ _d ∈ powersThrough M, R.card := sum_le_sum (fun d hd => by
        have h := drift 0 x d (mem_filter.mp hd).2.ne_zero.bot_lt
        change multiples A d ≤ multiples C d + R.card at h
        omega)
      _ = _ := by simp
  refine ⟨B,sub,?_,dvd⟩
  change B.card ≤ A.card + R.card*(1+(powersThrough M).card)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm R.card (powersThrough M).card]
  omega

end DenseIntervalCover

#print axioms DenseIntervalCover.sparse_cube
#print axioms DenseIntervalCover.round_cover
#print axioms DenseIntervalCover.discount
#print axioms DenseIntervalCover.interval_certificate
#print axioms DenseIntervalCover.protected_cover
#print axioms DenseIntervalCover.heavy_cover
#print axioms DenseIntervalCover.repair
#print axioms DenseIntervalCover.periodic_cover
