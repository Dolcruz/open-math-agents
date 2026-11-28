import DenseCover

open Finset
namespace DenseIntervalCover

private theorem prefix_factorial (t : ℕ) : (∏ a ∈ Ioc 0 t, a) = t.factorial := by
  have eq : Ioc 0 t = Ico 1 (t+1) := by ext a; simp; omega
  rw [eq,Finset.prod_Ico_id_eq_factorial]

private theorem interval_witness (x t a : ℕ) (ha : a ∈ Ioc 0 t) :
    ∃ b ∈ Ioc x (x+t), a ∣ b := by
  have pos : 0 < multiples (Ioc 0 t) a := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,dvd_rfl⟩⟩
  rw [prefix_count] at pos
  obtain ⟨b,hb⟩ := card_pos.mp (pos.trans_le (shift t x a).1)
  exact ⟨b,(mem_filter.mp hb).1,(mem_filter.mp hb).2⟩

/-- In two adjacent blocks of length t one can select at most t+pi(t)
positions whose product is divisible by t! after any single deletion. -/
theorem factorial_after_deletion (x t : ℕ) :
    ∃ T ⊆ Ioc x (x+2*t), T.card ≤ t+((Icc 1 t).filter Nat.Prime).card ∧
      ∀ z, t.factorial ∣ ∏ b ∈ T.erase z, b := by
  classical
  let P := (Icc 1 t).filter Nat.Prime
  let C := Ioc x (x+t)
  have take (p : ↥P) : ∃ b ∈ Ioc (x+t) (x+t+t), p.val^(p.val.log t) ∣ b := by
    have hp := (mem_filter.mp p.property).2
    have pt := (mem_Icc.mp (mem_filter.mp p.property).1).2
    exact interval_witness (x+t) t _ (mem_Ioc.mpr ⟨pow_pos hp.pos _,
      Nat.pow_log_le_self _ (Nat.ne_of_gt (hp.pos.trans_le pt))⟩)
  choose w wi dw using take
  let E := univ.image w
  let T := C ∪ E
  have eI : E ⊆ Ioc (x+t) (x+t+t) := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    exact wi p
  have ti : T ⊆ Ioc x (x+2*t) := by
    intro b hb
    rcases mem_union.mp hb with h | h
    · obtain ⟨lo,hi⟩ := mem_Ioc.mp h
      exact mem_Ioc.mpr ⟨lo,by omega⟩
    · obtain ⟨lo,hi⟩ := mem_Ioc.mp (eI h)
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
  refine ⟨T,ti,?_,?_⟩
  · apply (card_union_le ..).trans
    simpa [C,E,P] using Nat.add_le_add_left (card_image_le (s:=(univ : Finset ↥P)) (f:=w)) t
  · intro z
    rw [← prefix_factorial]
    refine product_cover (M:=t) (fun _ h => h)
      (fun b hb => ((Nat.zero_le x).trans_lt (mem_Ioc.mp (ti (mem_of_mem_erase hb))).1).ne') ?_
    · intro d hd
      rw [prefix_count]
      have core := (shift t x d).1
      change t/d ≤ multiples C d at core
      by_cases cz : z ∈ C
      · obtain ⟨dr,dp⟩ := mem_filter.mp hd
        obtain ⟨p,j,hp,jp,rfl⟩ := (isPrimePow_nat_iff d).mp dp
        have bound := (mem_Icc.mp dr).2
        have pp : p ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,
          (Nat.le_of_dvd (pow_pos hp.pos j) (dvd_pow_self p jp.ne')).trans bound⟩,hp⟩
        let i : ↥P := ⟨p,pp⟩
        have tz := (hp.pos.trans_le (mem_Icc.mp (mem_filter.mp pp).1).2).ne'
        have powdiv : p^j ∣ w i := (pow_dvd_pow p ((Nat.le_log_iff_pow_le hp.one_lt tz).mpr bound)).trans (dw i)
        have we : w i ∈ E := mem_image_of_mem _ (mem_univ i)
        have outside : w i ∉ C := fun h => (mem_Ioc.mp (wi i)).1.not_ge (mem_Ioc.mp h).2
        let S := C.filter (fun b => p^j ∣ b)
        have fresh : w i ∉ S.erase z := fun h => outside (mem_filter.mp (mem_of_mem_erase h)).1
        have sub : insert (w i) (S.erase z) ⊆ (T.erase z).filter (fun b => p^j ∣ b) := by
          intro b hb
          rcases mem_insert.mp hb with rfl | h
          · exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => outside (e ▸ cz),mem_union_right _ we⟩,powdiv⟩
          · obtain ⟨ne,hs⟩ := mem_erase.mp h
            obtain ⟨hc,bd⟩ := mem_filter.mp hs
            exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_union_left _ hc⟩,bd⟩
        have h := card_le_card sub
        rw [card_insert_of_notMem fresh] at h
        have keep : S.card ≤ (S.erase z).card+1 := by
          by_cases hz : z ∈ S
          · rw [card_erase_of_mem hz]; have := card_pos.mpr ⟨z,hz⟩; omega
          · simp [erase_eq_of_notMem hz]
        exact core.trans (keep.trans h)
      · apply core.trans (card_le_card (filter_subset_filter _ ?_))
        intro b hb
        exact mem_erase.mpr ⟨fun e => cz (e ▸ hb),mem_union_left _ hb⟩

/-- Cover t! times the input LCM in one interval. -/
theorem factorial_lcm_cover {A : Finset ℕ} {t M : ℕ} (x : ℕ) (hA : A ⊆ Ioc 0 M)
    (nonempty : A.Nonempty) (room : 2*t ≤ M) :
    ∃ B ⊆ Ioc x (x+M), B.card ≤ t+A.card+((Icc 1 t).filter Nat.Prime).card ∧
      t.factorial*A.lcm id ∣ ∏ b ∈ B, b := by
  classical
  obtain ⟨T,ti,tc,robust⟩ := factorial_after_deletion x t
  choose w wi dv using fun a : ↥A => interval_witness x M a.val (hA a.property)
  let H := univ.image w
  let B := T ∪ H
  have ti' : T ⊆ Ioc x (x+M) := ti.trans (Ioc_subset_Ioc_right (by omega))
  have bi : B ⊆ Ioc x (x+M) := by
    apply union_subset ti'
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    exact wi a
  have wh (a : ↥A) : w a ∈ B := mem_union_right _ (mem_image_of_mem _ (mem_univ a))
  have each (a : ↥A) : t.factorial*a.val ∣ ∏ b ∈ B, b := by
    have rest : t.factorial ∣ ∏ b ∈ B.erase (w a), b :=
      (robust (w a)).trans (prod_dvd_prod_of_subset _ _ id (erase_subset_erase _ (subset_union_left ..)))
    have h := Nat.mul_dvd_mul rest (dv a)
    simpa only [prod_erase_mul _ _ (wh a)] using h
  let v := ∏ b ∈ B, b
  have tf : t.factorial ∣ v := ((dvd_mul_right ..).trans (each ⟨nonempty.choose,nonempty.choose_spec⟩))
  have eq : t.factorial*(v/t.factorial) = v := Nat.mul_div_cancel' tf
  have lcd : A.lcm id ∣ v/t.factorial := by
    apply Finset.lcm_dvd
    intro a ha
    have h := each ⟨a,ha⟩
    change t.factorial*a ∣ v at h
    rw [← eq] at h
    exact Nat.dvd_of_mul_dvd_mul_left t.factorial_pos h
  have hc : H.card ≤ A.card := by simpa [H] using (card_image_le (s:=(univ : Finset ↥A)) (f:=w))
  refine ⟨B,bi,?_,?_⟩
  · have bc : B.card ≤ T.card + H.card := card_union_le .. 
    omega
  · change t.factorial*A.lcm id ∣ v
    rw [← eq]
    exact Nat.mul_dvd_mul_left _ lcd

end DenseIntervalCover

#print axioms DenseIntervalCover.factorial_after_deletion
#print axioms DenseIntervalCover.factorial_lcm_cover
