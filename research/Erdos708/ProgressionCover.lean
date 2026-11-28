import DenseCover

open Finset
namespace DenseIntervalCover

private theorem mono_count {C E : Finset ℕ} (h : C ⊆ E) (d : ℕ) :
    multiples C d ≤ multiples E d := card_le_card (filter_subset_filter _ h)

/-- For nested powers of one prime, the largest layer deficit suffices.
Each new host is chosen at the highest level still deficient. -/
theorem repair_layers (p K m : ℕ) (A I C : Finset ℕ) (sub : C ⊆ I)
    (cap : ∀ j ≤ K, multiples A (p^j) ≤ multiples I (p^j))
    (loss : ∀ j ≤ K, multiples A (p^j) ≤ multiples C (p^j)+m) :
    ∃ E ⊆ I, C ⊆ E ∧ E.card ≤ C.card+m ∧
      ∀ j ≤ K, multiples A (p^j) ≤ multiples E (p^j) := by
  classical
  induction m generalizing C with
  | zero => exact ⟨C,sub,Subset.rfl,by omega,by simpa using loss⟩
  | succ m ih =>
    let D := (range (K+1)).filter (fun j => multiples C (p^j) < multiples A (p^j))
    by_cases ne : D.Nonempty
    · let z := D.max' ne
      obtain ⟨hz,hdef⟩ := mem_filter.mp (D.max'_mem ne)
      have hzK : z ≤ K := Nat.le_of_lt_succ (mem_range.mp hz)
      have strict := hdef.trans_le (cap z hzK)
      have fail : ¬ I.filter (fun b => p^z ∣ b) ⊆ C.filter (fun b => p^z ∣ b) :=
        fun h => strict.not_ge (card_le_card h)
      obtain ⟨b,hb,hbc⟩ := Finset.not_subset.mp fail
      obtain ⟨bi,bz⟩ := mem_filter.mp hb
      have fresh : b ∉ C := fun h => hbc (mem_filter.mpr ⟨h,bz⟩)
      let C' := insert b C
      have cs : C ⊆ C' := subset_insert _ _
      have loss' (j : ℕ) (hj : j ≤ K) : multiples A (p^j) ≤ multiples C' (p^j)+m := by
        by_cases h : multiples C (p^j) < multiples A (p^j)
        · have jz : j ≤ z := D.le_max' j (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
          have bd := (pow_dvd_pow p jz).trans bz
          have cnt : multiples C' (p^j) = multiples C (p^j)+1 := by
            simp [C',multiples,filter_insert,bd,fresh]
          have prev := loss j hj
          omega
        · exact (le_of_not_gt h).trans ((mono_count cs _).trans (Nat.le_add_right _ _))
      obtain ⟨E,ei,ce,size,cover⟩ := ih C' (insert_subset bi sub) loss'
      have sc : C'.card = C.card+1 := card_insert_of_notMem fresh
      exact ⟨E,ei,cs.trans ce,by omega,cover⟩
    · refine ⟨C,sub,Subset.rfl,by omega,?_⟩
      intro j hj
      by_contra! h
      exact ne ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩⟩

/-- Repair independently over the primes, charging one maximal deficit
per prime rather than adding the deficits at all powers. -/
theorem prime_repair {M x : ℕ} (A C : Finset ℕ) (hA : A ⊆ Ioc 0 M)
    (hC : C ⊆ Ioc x (x+M)) (m : ℕ → ℕ)
    (loss : ∀ p, p.Prime → ∀ j ≤ M, multiples A (p^j) ≤ multiples C (p^j)+m p) :
    ∃ B ⊆ Ioc x (x+M), B.card ≤ C.card + ∑ p ∈ (Icc 1 M).filter Nat.Prime, m p ∧
        (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  let I := Ioc x (x+M)
  let P := (Icc 1 M).filter Nat.Prime
  have cap (d : ℕ) : multiples A d ≤ multiples I d :=
    (mono_count hA d).trans ((prefix_count M d) ▸ (shift M x d).1)
  choose E ei ce size rows using fun p (hp : p.Prime) =>
    repair_layers p M (m p) A I C hC (fun j _ => cap (p^j)) (loss p hp)
  let extra (p : ℕ) := if h : p.Prime then E p h \ C else ∅
  let B := C ∪ P.biUnion extra
  have EB {p : ℕ} (hp : p ∈ P) : E p (mem_filter.mp hp).2 ⊆ B := by
    intro b h
    by_cases hc : b ∈ C
    · exact mem_union_left _ hc
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,by
        simpa [extra,(mem_filter.mp hp).2] using (mem_sdiff.mpr ⟨h,hc⟩)⟩)
  have bi : B ⊆ I := by
    apply union_subset hC
    intro b hb
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp hb
    have pr := (mem_filter.mp hp).2
    simp only [extra,dif_pos pr,mem_sdiff] at he
    exact ei p pr he.1
  refine ⟨B,bi,?_,product_cover hA (fun b hb => ?_) ?_⟩
  · apply (card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le.trans ?_) _)
    apply sum_le_sum
    intro p hp
    have pr := (mem_filter.mp hp).2
    simp only [extra,dif_pos pr,card_sdiff_of_subset (ce p pr)]
    have := size p pr
    omega
  · have := (mem_Ioc.mp (bi hb)).1
    omega
  · intro d hd
    obtain ⟨hdM,pow⟩ := mem_filter.mp hd
    obtain ⟨p,j,hp,jp,rfl⟩ := (isPrimePow_nat_iff d).mp pow
    have bound := (mem_Icc.mp hdM).2
    have pm : p ≤ M := (Nat.le_of_dvd (pow_pos hp.pos j)
      (dvd_pow_self p (Nat.ne_of_gt jp))).trans bound
    have jm : j ≤ M := (Nat.lt_pow_self hp.one_lt).le.trans bound
    exact (rows p hp j jm).trans (mono_count (EB (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,pm⟩,hp⟩)) _)

/-- If each prime-power layer contains at most floor(t/d)+1 inputs, a
block of t hosts and one host for each input leave at most one correction
for each prime through t. There is no restriction on the interval length
besides containing the inputs in the prefix. -/
theorem sparse_layers_cover (A : Finset ℕ) {t M : ℕ} (x : ℕ) (hA : A ⊆ Ioc 0 M)
    (ht : t ≤ M) (size : A.card ≤ t)
    (sparse : ∀ p, p.Prime → ∀ j, multiples A (p^j) ≤ t/(p^j)+1) :
    ∃ B ⊆ Ioc x (x+M), B.card ≤ t+A.card+((Icc 1 t).filter Nat.Prime).card ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  let I := Ioc x (x+M)
  have witness (a : ↥A) : ∃ b ∈ I, a.val ∣ b := by
    have pos : 0 < multiples A a.val := card_pos.mpr ⟨a.val,mem_filter.mpr ⟨a.property,dvd_rfl⟩⟩
    have cap := (mono_count hA a.val).trans ((prefix_count M a.val) ▸ (shift M x a.val).1)
    obtain ⟨b,hb⟩ := card_pos.mp (pos.trans_le cap)
    exact ⟨b,(mem_filter.mp hb).1,(mem_filter.mp hb).2⟩
  choose b bi dv using witness
  let H := univ.image b
  let C := Ioc x (x+t) ∪ H
  have hC : C ⊆ I := union_subset (Ioc_subset_Ioc_right (by omega)) (by
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    exact bi a)
  have small (d : ℕ) : t/d ≤ multiples C d :=
    (shift t x d).1.trans (mono_count (subset_union_left ..) _)
  have hit {d : ℕ} (h : 0 < multiples A d) : 0 < multiples C d := by
    obtain ⟨a,ha⟩ := card_pos.mp h
    obtain ⟨ha,da⟩ := mem_filter.mp ha
    let z : ↥A := ⟨a,ha⟩
    exact card_pos.mpr ⟨b z,mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ z)),
        da.trans (dv z)⟩⟩
  let m (p : ℕ) := if p ≤ t then 1 else 0
  obtain ⟨B,bI,cost,dvd⟩ := prime_repair (x:=x) A C hA hC m (fun p hp j _ => by
    have s := sparse p hp j
    by_cases h : p ≤ t
    · simpa [m,h] using s.trans (Nat.succ_le_succ (small (p^j)))
    · simp only [m,if_neg h,Nat.add_zero]
      cases j with
      | zero =>
        have sz : t ≤ C.card := by simpa using (card_le_card (show Ioc x (x+t) ⊆ C from subset_union_left ..))
        simpa [multiples] using size.trans sz
      | succ j =>
        have pd : p ≤ p^(j+1) := Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p (by omega))
        rw [Nat.div_eq_of_lt (by omega)] at s
        by_cases pos : 0 < multiples A (p^(j+1))
        · exact s.trans (hit pos)
        · omega)
  have count : (∑ p ∈ (Icc 1 M).filter Nat.Prime, m p) = ((Icc 1 t).filter Nat.Prime).card := by
    change (∑ p ∈ (Icc 1 M).filter Nat.Prime, if p ≤ t then 1 else 0) = _
    rw [← sum_filter]
    have eq : ((Icc 1 M).filter Nat.Prime).filter (fun p => p ≤ t) = (Icc 1 t).filter Nat.Prime := by
      ext p
      simp only [mem_filter,mem_Icc]
      exact ⟨fun ⟨⟨⟨lo,_⟩,pr⟩,hi⟩ => ⟨⟨lo,hi⟩,pr⟩,
        fun ⟨⟨lo,hi⟩,pr⟩ => ⟨⟨⟨lo,hi.trans ht⟩,pr⟩,hi⟩⟩
    simp [eq]
  have hc : C.card ≤ t + A.card := by
    apply (card_union_le ..).trans
    simpa [H] using Nat.add_le_add_left (card_image_le (s:=(univ : Finset ↥A)) (f:=b)) t
  exact ⟨B,bI,by omega,dvd⟩

/-- Inside a primitive residue class in an interval of length tq,
multiples of d form at most one class modulo qd. -/
theorem progression_layer {A : Finset ℕ} {y t q r d : ℕ}
    (hq : 0 < q) (hd : 0 < d) (cop : r.Coprime q) (span : A ⊆ Ioc y (y+t*q))
    (res : ∀ a ∈ A, Nat.ModEq q a r) : multiples A d ≤ t/d+1 := by
  classical
  by_cases ne : (A.filter (fun a => d ∣ a)).Nonempty
  · obtain ⟨a,ha⟩ := ne
    obtain ⟨ha,da⟩ := mem_filter.mp ha
    have ca : a.Coprime q := (res a ha).gcd_eq.trans cop
    have cd := (ca.coprime_dvd_left da).symm
    have sub : A.filter (fun a => d ∣ a) ⊆
        (Ioc y (y+t*q)).filter (fun b => Nat.ModEq (q*d) b a) := by
      intro b hb
      obtain ⟨hb,db⟩ := mem_filter.mp hb
      apply mem_filter.mpr
      refine ⟨span hb,?_⟩
      rw [← cd.lcm_eq_mul]
      exact Nat.mod_lcm ((res b hb).trans (res a ha).symm)
        (db.modEq_zero_nat.trans da.modEq_zero_nat.symm)
    have bound := (card_le_card sub).trans (residue_count (t*q) y (q*d) a (Nat.mul_pos hq hd)).2
    simpa only [multiples,Nat.mul_comm q d,Nat.mul_div_mul_right t d hq] using bound
  · simp [multiples,not_nonempty_iff_eq_empty.mp ne]

/-- Product cover for an arbitrary subset of t consecutive positions in
a primitive arithmetic progression, with no bound on the common step. -/
theorem progression_cover {A : Finset ℕ} {y t M q r : ℕ} (x : ℕ) (hA : A ⊆ Ioc 0 M)
    (ht : t ≤ M) (size : A.card ≤ t) (hq : 0 < q) (cop : r.Coprime q)
    (span : A ⊆ Ioc y (y+t*q)) (res : ∀ a ∈ A, Nat.ModEq q a r) :
    ∃ B ⊆ Ioc x (x+M), B.card ≤ t+A.card+((Icc 1 t).filter Nat.Prime).card ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  apply sparse_layers_cover A x hA ht size
  intro p hp j
  exact progression_layer hq (pow_pos hp.pos _) cop span res

/-- A cover for the primitive inputs lifts to every common multiple of
the inputs inside the original interval, with the same size bound. -/
theorem scale_cover {A : Finset ℕ} {M x g k : ℕ} (hg : 0 < g) (hA : A ⊆ Ioc 0 (M/g))
    (hk : A.card ≤ k)
    (cov : ∃ D ⊆ Ioc (x/g) (x/g+M/g), D.card ≤ k ∧ (∏ a ∈ A, a) ∣ ∏ d ∈ D, d) :
    ∃ B ⊆ Ioc x (x+M), B.card ≤ k ∧ (∏ a ∈ A.image (g*·), a) ∣ ∏ b ∈ B, b := by
  classical
  obtain ⟨D,ds,dk,ad⟩ := cov
  have am : A.card ≤ M/g := by simpa using card_le_card hA
  have dm : D.card ≤ M/g := by simpa using card_le_card ds
  obtain ⟨E,de,es,ec⟩ := exists_subsuperset_card_eq ds (le_max_left D.card A.card)
    (show max D.card A.card ≤ (Ioc (x/g) (x/g+M/g)).card by simpa using max_le dm am)
  have inj : Function.Injective (g*·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hg h
  refine ⟨E.image (g*·),?_,?_,?_⟩
  · intro b hb
    obtain ⟨e,he,rfl⟩ := mem_image.mp hb
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (es he)
    refine mem_Ioc.mpr ⟨?_,?_⟩
    · simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hg).mp lo
    · have lim : e ≤ (x+M)/g := hi.trans Nat.div_add_div_le_add_div
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hg).mp lim
  · rw [card_image_of_injective _ inj,ec]
    exact max_le dk hk
  · rw [prod_image inj.injOn,prod_image inj.injOn,prod_mul_distrib,prod_mul_distrib]
    simp only [prod_const]
    refine Nat.mul_dvd_mul (pow_dvd_pow g (ec ▸ le_max_right D.card A.card)) (ad.trans ?_)
    exact Finset.prod_dvd_prod_of_subset D E id de

/-- Every n-term arithmetic progression has a cover of size at most
2n + pi(n), uniformly in the first term, step, common factor and shift.
The progression is written as g times its primitive form. -/
theorem full_progression (a q g n M x : ℕ) (ha : 0 < a) (hq : 0 < q) (hg : 0 < g)
    (cop : a.Coprime q) (bound : g*(a+(n-1)*q) ≤ M) :
    let A := (range n).image (fun i => g*(a+i*q))
    ∃ B ⊆ Ioc x (x+M), B.card ≤ 2*n+((Icc 1 n).filter Nat.Prime).card ∧
      (∏ v ∈ A, v) ∣ ∏ b ∈ B, b := by
  classical
  let U := (range n).image (fun i => a+i*q)
  have inj : Function.Injective (fun i : ℕ => a+i*q) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel h)
  have uc : U.card = n := by simp [U,card_image_of_injective _ inj]
  have hU : U ⊆ Ioc 0 (M/g) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have il := mem_range.mp hi
    have v := Nat.mul_le_mul_right q (show i ≤ n-1 by omega)
    refine mem_Ioc.mpr ⟨by omega,(Nat.le_div_iff_mul_le hg).mpr ?_⟩
    rw [Nat.mul_comm _ g]
    exact (Nat.mul_le_mul_left g (Nat.add_le_add_left v a)).trans bound
  have nm : n ≤ M/g := by simpa [uc] using card_le_card hU
  have span : U ⊆ Ioc (a-1) (a-1+n*q) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have h := Nat.mul_le_mul_right q (Nat.succ_le_of_lt (mem_range.mp hi))
    rw [Nat.succ_mul] at h
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have res (v : ℕ) (hv : v ∈ U) : Nat.ModEq q v a := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    simp [Nat.ModEq,Nat.add_mod]
  have cov := progression_cover (x/g) hU nm uc.le hq cop span res
  rw [uc,← two_mul] at cov
  have scaled := scale_cover hg hU (show U.card ≤ 2*n+((Icc 1 n).filter Nat.Prime).card by omega) cov
  simpa [U,image_image,Function.comp_def] using scaled

end DenseIntervalCover

#print axioms DenseIntervalCover.repair_layers
#print axioms DenseIntervalCover.prime_repair
#print axioms DenseIntervalCover.sparse_layers_cover
#print axioms DenseIntervalCover.progression_cover
#print axioms DenseIntervalCover.scale_cover
#print axioms DenseIntervalCover.full_progression
