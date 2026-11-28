import PrimeGapCover

open Finset
namespace DenseIntervalCover

/-- Product repair needs only positive powers. At a fixed prime discard the
inputs coprime to it, so the first positive layer also bounds the zero layer. -/
theorem positive_prime_repair {M x : ℕ} (A C : Finset ℕ) (hA : A ⊆ Ioc 0 M)
    (hC : C ⊆ Ioc x (x+M)) (m : ℕ → ℕ)
    (loss : ∀ p, p.Prime → ∀ j, 0 < j → j ≤ M →
      multiples A (p^j) ≤ multiples C (p^j)+m p) :
    ∃ B ⊆ Ioc x (x+M), B.card ≤ C.card + ∑ p ∈ (Icc 1 M).filter Nat.Prime, m p ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  let I := Ioc x (x+M)
  let P := (Icc 1 M).filter Nat.Prime
  let T (p : ℕ) := A.filter (fun a => p ∣ a)
  have eqn (p j : ℕ) (hj : 0 < j) : multiples (T p) (p^j) = multiples A (p^j) := by
    unfold multiples
    congr 1
    ext a
    simp only [T, mem_filter]
    exact ⟨fun ⟨⟨h,_⟩,d⟩ => ⟨h,d⟩, fun ⟨h,d⟩ => ⟨⟨h,(dvd_pow_self p hj.ne').trans d⟩,d⟩⟩
  have cap (p d : ℕ) : multiples (T p) d ≤ multiples I d := by
    calc
      _ ≤ multiples (Ioc 0 M) d := card_le_card
        (filter_subset_filter _ ((filter_subset ..).trans hA))
      _ = M / d := prefix_count M d
      _ ≤ _ := (shift M x d).1
  have step (p : ℕ) (hp : p ∈ P) : ∃ E ⊆ I, C ⊆ E ∧ E.card ≤ C.card+m p ∧
      ∀ j ≤ M, multiples (T p) (p^j) ≤ multiples E (p^j) := by
    apply repair_layers p M (m p) (T p) I C hC (fun j _ => cap p (p^j))
    intro j hj
    obtain ⟨hr,pr⟩ := mem_filter.mp hp
    by_cases pos : 0 < j
    · rw [eqn p j pos]
      exact loss p pr j pos hj
    · have hm := (mem_Icc.mp hr).1.trans (mem_Icc.mp hr).2
      have one := loss p pr 1 (by decide) hm
      simp only [pow_one] at one
      have sm : multiples C p ≤ C.card := card_le_card (filter_subset ..)
      simpa [show j=0 by omega, multiples,T] using
        one.trans (Nat.add_le_add_right sm (m p))
  choose E ei ce size rows using step
  let extra (p : ℕ) := if h : p ∈ P then E p h \ C else ∅
  let B := C ∪ P.biUnion extra
  have EB (p : ℕ) (hp : p ∈ P) : E p hp ⊆ B := by
    intro b he
    by_cases hc : b ∈ C
    · exact mem_union_left _ hc
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,by
        simpa [extra,hp] using (mem_sdiff.mpr ⟨he,hc⟩)⟩)
  have bi : B ⊆ I := by
    apply union_subset hC
    intro b hb
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp hb
    simp only [extra,dif_pos hp,mem_sdiff] at he
    exact ei p hp he.1
  refine ⟨B,bi,?_,product_cover hA (fun b hb => ((mem_Ioc.mp (bi hb)).1.trans_le' (Nat.zero_le _)).ne') ?_⟩
  · apply (card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le.trans ?_) _)
    apply sum_le_sum
    intro p hp
    simp only [extra,dif_pos hp,card_sdiff_of_subset (ce p hp)]
    have := size p hp
    omega
  · intro d hd
    obtain ⟨hdM,pow⟩ := mem_filter.mp hd
    obtain ⟨p,j,hp,jp,rfl⟩ := (isPrimePow_nat_iff d).mp pow
    have bound := (mem_Icc.mp hdM).2
    have pm := (Nat.le_of_dvd (pow_pos hp.pos j) (dvd_pow_self p jp.ne')).trans bound
    have jm := (Nat.lt_pow_self hp.one_lt).le.trans bound
    have hP : p ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,pm⟩,hp⟩
    rw [← eqn p j jp]
    exact (rows p hP j jm).trans (card_le_card (filter_subset_filter _ (EB p hP)))

/-- An input can charge every missing prime independently. Unmatched inputs
need no representative when their entire prime supports are charged. -/
theorem charged_matching {M x : ℕ} (A S : Finset ℕ) (f : ℕ → ℕ) (charge : ℕ → Finset ℕ)
    (input : A ⊆ Ioc 0 M) (inside : ∀ a ∈ S, f a ∈ Ioc x (x+M)) (inj : Set.InjOn f S)
    (covered : ∀ a ∈ A, ∀ p, p.Prime → ∀ j, 0 < j → p^j ∣ a → p ∉ charge a →
      a ∈ S ∧ p^j ∣ f a) :
    ∃ B ⊆ Ioc x (x+M), B.card ≤ S.card + ∑ a ∈ A, (charge a).card ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  let C := S.image f
  let m (p : ℕ) := (A.filter (fun a => p ∈ charge a)).card
  have inc : C ⊆ Ioc x (x+M) := by
    intro b h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact inside a ha
  obtain ⟨B,bi,size,dvd⟩ := positive_prime_repair A C input inc m (by
    intro p hp j hj _
    let G := (A.filter (fun a => p^j ∣ a)).filter (fun a => p ∉ charge a)
    have split : A.filter (fun a => p^j ∣ a) ⊆ G ∪ A.filter (fun a => p ∈ charge a) := by
      intro a ha
      by_cases h : p ∈ charge a
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp ha).1,h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    have good (a : ℕ) (ha : a ∈ G) : a ∈ S ∧ p^j ∣ f a := by
      obtain ⟨h,nc⟩ := mem_filter.mp ha
      obtain ⟨h,div⟩ := mem_filter.mp h
      exact covered a h p hp j hj div nc
    have sub : (↑G : Set ℕ) ⊆ S := fun a ha => (good a ha).1
    have img : G.image f ⊆ C.filter (fun b => p^j ∣ b) := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact mem_filter.mpr ⟨mem_image_of_mem _ (good a ha).1, (good a ha).2⟩
    have cnt : G.card ≤ multiples C (p^j) := by
      rw [← card_image_of_injOn (inj.mono sub)]
      exact card_le_card img
    exact (card_le_card split).trans ((card_union_le ..).trans (Nat.add_le_add_right cnt _)))
  have total : ∑ p ∈ (Icc 1 M).filter Nat.Prime, m p ≤ ∑ a ∈ A, (charge a).card := by
    simp only [m, card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro a _
    rw [← card_filter]
    exact card_le_card fun p hp => (mem_filter.mp hp).2
  exact ⟨B,bi,size.trans (Nat.add_le_add card_image_le total),dvd⟩

/-- Matching every input with at least three distinct prime factors suffices.
The assigned host can miss powers of at most one prime. -/
theorem three_factor_cover {M x : ℕ} (A : Finset ℕ) (f : ℕ → ℕ)
    (input : A ⊆ Ioc 0 M)
    (inside : ∀ a ∈ A, 3 ≤ a.primeFactors.card → f a ∈ Ioc x (x+M))
    (inj : Set.InjOn f (A.filter (fun a => 3 ≤ a.primeFactors.card) : Finset ℕ))
    (eligible : ∀ a ∈ A, 3 ≤ a.primeFactors.card →
      (a / Nat.gcd a (f a)).primeFactors.card ≤ 1) :
    ∃ B ⊆ Ioc x (x+M), B.card ≤ 2*A.card ∧ (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  let S := A.filter (fun a => 3 ≤ a.primeFactors.card)
  let c (a : ℕ) := if a ∈ S then (a / Nat.gcd a (f a)).primeFactors else a.primeFactors
  have charge (a : ℕ) (ha : a ∈ A) (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : 0 < j)
      (div : p^j ∣ a) (miss : p ∉ c a) : a ∈ S ∧ p^j ∣ f a := by
    have pos := (mem_Ioc.mp (input ha)).1
    have ha0 : a ≠ 0 := pos.ne'
    have hs : a ∈ S := by
      by_contra h
      apply miss
      simpa only [c, if_neg h] using
        (Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p hj.ne').trans div,ha0⟩)
    have gd := Nat.gcd_dvd_left a (f a)
    have mul := Nat.div_mul_cancel gd
    have nz : a / Nat.gcd a (f a) ≠ 0 := fun h => ha0 (by simpa [h] using mul.symm)
    have nd : ¬ p ∣ a / Nat.gcd a (f a) := fun h =>
      miss (by simpa [c,hs] using Nat.mem_primeFactors.mpr ⟨hp,h,nz⟩)
    have cop := (hp.coprime_iff_not_dvd.mpr nd).pow_left j
    have dd : p^j ∣ (a / Nat.gcd a (f a)) * Nat.gcd a (f a) := by rwa [mul]
    exact ⟨hs,(cop.dvd_of_dvd_mul_left dd).trans (Nat.gcd_dvd_right a (f a))⟩
  obtain ⟨B,bi,cost,dvd⟩ := charged_matching A S f c input
    (fun a ha => inside a (mem_filter.mp ha).1 (mem_filter.mp ha).2) inj charge
  refine ⟨B,bi,cost.trans ?_,dvd⟩
  have count : S.card = ∑ a ∈ A, if a ∈ S then 1 else 0 := by
    rw [← sum_filter]
    have h : A.filter (fun a => a ∈ S) = S := by
      ext a
      simp only [mem_filter]
      exact ⟨And.right, fun ha => ⟨(mem_filter.mp ha).1,ha⟩⟩
    simp [h]
  rw [count, ← sum_add_distrib]
  calc
    _ ≤ ∑ _ ∈ A, 2 := by
      apply sum_le_sum
      intro a ha
      by_cases h : a ∈ S
      · have num := eligible a ha (mem_filter.mp h).2
        simpa [c,h] using (Nat.add_le_add_left num 1)
      · have small : ¬ 3 ≤ a.primeFactors.card := fun hl => h (mem_filter.mpr ⟨ha,hl⟩)
        simpa [c,h] using (show a.primeFactors.card ≤ 2 by omega)
    _ = _ := by simp [Nat.mul_comm]

#print axioms three_factor_cover

#print axioms positive_prime_repair
#print axioms charged_matching

end DenseIntervalCover
