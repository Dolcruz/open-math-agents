import Mathlib

namespace IntervalCover

open Finset

/-- Count the members whose coordinate reaches a threshold. -/
def above {α : Type*} (A : Finset α) (v : α → ℕ) (i : ℕ) : ℕ :=
  (A.filter (fun a => i ≤ v a)).card

private theorem above_insert {α : Type*} [DecidableEq α] (A : Finset α) (a : α)
    (ha : a ∉ A) (v : α → ℕ) (i : ℕ) :
    above (insert a A) v i = above A v i + if i ≤ v a then 1 else 0 := by
  by_cases h : i ≤ v a <;> simp [above, filter_insert, h, ha]

/-- If the host set dominates the input on every upper rectangle, one can
select exactly as many hosts as inputs while retaining both marginal bounds. -/
theorem two_coordinates {α β : Type*} (A : Finset α) (I : Finset β)
    (u v : α → ℕ) (s t : β → ℕ)
    (rect : ∀ i j : ℕ, (A.filter (fun a => i ≤ u a ∧ j ≤ v a)).card ≤
      (I.filter (fun b => i ≤ s b ∧ j ≤ t b)).card) :
    ∃ B ⊆ I, B.card = A.card ∧
      (∀ i, above A u i ≤ above B s i) ∧ (∀ j, above A v j ≤ above B t j) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hA : A.Nonempty
    · obtain ⟨a,ha,minimum⟩ := A.exists_min_image u hA
      obtain ⟨B,hBI,card,hu,hv⟩ := ih (A.erase a) (erase_ssubset ha) (fun i j =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (erase_subset a A))).trans (rect i j))
      let eligible := I.filter (fun b => u a ≤ s b)
      have hfilter : A.filter (fun x => u a ≤ u x) = A :=
        Finset.filter_eq_self.mpr minimum
      have supply : A.card ≤ eligible.card := by
        simpa [eligible, hfilter] using rect (u a) 0
      have hfewer : B.card < eligible.card := by
        have := card_erase_lt_of_mem ha
        omega
      obtain ⟨b,hb,unused⟩ := exists_mem_notMem_of_card_lt_card hfewer
      obtain ⟨y,hy,maximal⟩ := (eligible \ B).exists_max_image t
        ⟨b,mem_sdiff.mpr ⟨hb,unused⟩⟩
      obtain ⟨hyE,hyB⟩ := mem_sdiff.mp hy
      obtain ⟨hyI,hyu⟩ := mem_filter.mp hyE
      refine ⟨insert y B, insert_subset hyI hBI, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hyB, card, card_erase_add_one ha]
      · intro i
        have hadd := above_insert (A.erase a) a (notMem_erase a A) u i
        rw [insert_erase ha] at hadd
        rw [hadd, above_insert B y hyB]
        specialize hu i
        split_ifs <;> omega
      · intro j
        by_cases good : j ≤ t y
        · have hadd := above_insert (A.erase a) a (notMem_erase a A) v j
          rw [insert_erase ha] at hadd
          rw [hadd, above_insert B y hyB]
          specialize hv j
          split_ifs <;> omega
        · have incl : I.filter (fun z => u a ≤ s z ∧ j ≤ t z) ⊆
                (insert y B).filter (fun z => j ≤ t z) := by
            intro z hz
            obtain ⟨hzI,hzs,hzt⟩ := mem_filter.mp hz
            refine mem_filter.mpr ⟨Finset.mem_insert_of_mem ?_, hzt⟩
            by_contra hn
            exact good (hzt.trans (maximal z (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzI,hzs⟩,hn⟩)))
          have eq : A.filter (fun z => u a ≤ u z ∧ j ≤ v z) =
                    A.filter (fun z => j ≤ v z) := by
            ext z
            simp only [mem_filter]
            exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,minimum z h.1,h.2⟩⟩
          have h := rect (u a) j
          rw [eq] at h
          exact h.trans (Finset.card_le_card incl)
    · have eq := Finset.not_nonempty_iff_eq_empty.mp hA
      subst A
      exact ⟨∅, empty_subset _, rfl, by simp [above], by simp [above]⟩

private theorem card_mult_prefix (k d : ℕ) :
    ((Ioc 0 k).filter (fun z => d ∣ z)).card = k / d := by
  rw [← Nat.card_multiples' k d]
  congr 1
  ext z
  simp only [mem_filter, mem_Ioc, mem_range]
  omega

theorem interval_multiples (M x d : ℕ) :
    ((Ioc 0 M).filter (fun z => d ∣ z)).card ≤
      ((Ioc x (x+M)).filter (fun z => d ∣ z)).card := by
  have eq : (Ioc x (x+M)).filter (fun z => d ∣ z) =
      ((Ioc 0 (x+M)).filter (fun z => d ∣ z)) \ ((Ioc 0 x).filter (fun z => d ∣ z)) := by
    ext z
    simp only [mem_filter, mem_Ioc, mem_sdiff]
    omega
  have sub : (Ioc 0 x).filter (fun z => d ∣ z) ⊆ (Ioc 0 (x+M)).filter (fun z => d ∣ z) := by
    intro z hz
    simp only [mem_filter, mem_Ioc] at *
    exact ⟨⟨hz.1.1,by omega⟩,hz.2⟩
  rw [eq, card_sdiff_of_subset sub, card_mult_prefix, card_mult_prefix, card_mult_prefix]
  have h : x / d + M / d ≤ (x+M)/d := Nat.div_add_div_le_add_div
  omega

private theorem prime_rectangle (S : Finset ℕ) (pos : ∀ z ∈ S, z ≠ 0)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (i j : ℕ) :
    S.filter (fun z => i ≤ z.factorization p ∧ j ≤ z.factorization q) =
    S.filter (fun z => Nat.lcm (p^i) (q^j) ∣ z) := by
  ext z
  by_cases h : z ∈ S
  · simp [h, Nat.lcm_dvd_iff, hp.pow_dvd_iff_le_factorization (pos z h),
      hq.pow_dvd_iff_le_factorization (pos z h)]
  · simp [h]

theorem two_primes (M x p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (A : Finset ℕ) (hA : A ⊆ Ioc 0 M) :
    ∃ B ⊆ Ioc x (x+M), B.card = A.card ∧
      (∀ i, above A (fun z => z.factorization p) i ≤ above B (fun z => z.factorization p) i) ∧
      (∀ j, above A (fun z => z.factorization q) j ≤ above B (fun z => z.factorization q) j) := by
  apply two_coordinates
  intro i j
  rw [prime_rectangle A (fun z hz => (mem_Ioc.mp (hA hz)).1.ne') hp hq,
      prime_rectangle (Ioc x (x+M)) (fun z hz => by have := (mem_Ioc.mp hz).1; omega) hp hq]
  exact (card_le_card (filter_subset_filter _ hA)).trans (interval_multiples M x _)

private theorem layers {α : Type*} (A : Finset α) (v : α → ℕ) (K : ℕ)
    (hK : ∀ a ∈ A, v a ≤ K) :
    ∑ i ∈ range K, above A v (i+1) = ∑ a ∈ A, v a := by
  classical
  unfold above
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have h : (range K).filter (fun i => i+1 ≤ v a) = range (v a) := by
    ext i
    simp only [mem_filter, mem_range]
    specialize hK a ha
    omega
  rw [← Finset.card_filter, h, card_range]

private theorem sum_of_marginals {α : Type*} (A B : Finset α) (v : α → ℕ)
    (h : ∀ i, above A v i ≤ above B v i) : ∑ a ∈ A, v a ≤ ∑ b ∈ B, v b := by
  classical
  let K := (A ∪ B).sup v
  have hA : ∀ a ∈ A, v a ≤ K := fun a ha => le_sup (f:=v) (mem_union_left B ha)
  have hB : ∀ b ∈ B, v b ≤ K := fun b hb => le_sup (f:=v) (mem_union_right A hb)
  rw [← layers A v K hA, ← layers B v K hB]
  exact sum_le_sum (fun i _ => h (i+1))

/-- Every input product supported on four specified primes admits a cover
of at most twice the number of input integers, for every interval length M. -/
theorem four_prime_cover (M x p q r s : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (A : Finset ℕ) (hA : A ⊆ Ioc 0 M)
    (support : ∀ l ∈ (∏ a ∈ A, a).primeFactors, l = p ∨ l = q ∨ l = r ∨ l = s) :
    ∃ B ⊆ Ioc x (x+M), B.card ≤ 2*A.card ∧ (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  obtain ⟨C,hC,hCc,hpC,hqC⟩ := two_primes M x p q hp hq A hA
  obtain ⟨D,hD,hDc,hrD,hsD⟩ := two_primes M x r s hr hs A hA
  let B := C ∪ D
  have hBI : B ⊆ Ioc x (x+M) := union_subset hC hD
  have ap : ∀ a ∈ A, a ≠ 0 := fun a ha => (mem_Ioc.mp (hA ha)).1.ne'
  have bp : ∀ b ∈ B, b ≠ 0 := fun b hb => by have := (mem_Ioc.mp (hBI hb)).1; omega
  have ap' := Finset.prod_ne_zero_iff.mpr ap
  have bp' := Finset.prod_ne_zero_iff.mpr bp
  refine ⟨B,hBI,?_,(Nat.factorization_le_iff_dvd ap' bp').mp ?_⟩
  · have h := card_union_le C D
    change (C ∪ D).card ≤ _
    omega
  · intro l
    by_cases hl : l ∈ (∏ a ∈ A, a).primeFactors
    · rw [Nat.factorization_prod_apply ap, Nat.factorization_prod_apply bp]
      have extend (E : Finset ℕ) (hE : E ⊆ B)
          (H : ∀ i, above A (fun z => z.factorization l) i ≤ above E (fun z => z.factorization l) i) :
          (∑ a ∈ A, a.factorization l) ≤ ∑ b ∈ B, b.factorization l :=
        (sum_of_marginals A E _ H).trans (sum_le_sum_of_subset_of_nonneg hE (by intros; omega))
      rcases support l hl with h | h | h | h <;> subst l
      · exact extend C (subset_union_left ..) hpC
      · exact extend C (subset_union_left ..) hqC
      · exact extend D (subset_union_right ..) hrD
      · exact extend D (subset_union_right ..) hsD
    · have hz : (∏ a ∈ A, a).factorization l = 0 := by
        exact Finsupp.notMem_support_iff.mp hl
      rw [hz]
      exact Nat.zero_le _

/-- Inputs that require one of the two primes in a block. -/
def active (A : Finset ℕ) (p q : ℕ) : Finset ℕ := A.filter (fun a => p ∣ a ∨ q ∣ a)

/-- The number of required hosts is bounded by the number of input/block
incidences for any prime-pair covering of the prime support. -/
theorem pair_cover {ι : Type*} [Fintype ι] (M x : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Ioc 0 M) (p q : ι → ℕ) (hp : ∀ j, (p j).Prime) (hq : ∀ j, (q j).Prime)
    (support : ∀ l ∈ (∏ a ∈ A, a).primeFactors, ∃ j, l = p j ∨ l = q j) :
    ∃ B ⊆ Ioc x (x+M), B.card ≤ ∑ j, (active A (p j) (q j)).card ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  choose E sub card left right using fun j =>
    two_primes M x (p j) (q j) (hp j) (hq j) (active A (p j) (q j))
      ((Finset.filter_subset _ _).trans hA)
  let B := univ.biUnion E
  have hB : B ⊆ Ioc x (x+M) := by
    intro b hb
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
    exact sub j hj
  have ap : ∀ a ∈ A, a ≠ 0 := fun a ha => (mem_Ioc.mp (hA ha)).1.ne'
  have bp : ∀ b ∈ B, b ≠ 0 := fun b hb => by have := (mem_Ioc.mp (hB hb)).1; omega
  refine ⟨B,hB,?_,(Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr ap)
    (prod_ne_zero_iff.mpr bp)).mp ?_⟩
  · exact (Finset.card_biUnion_le).trans_eq (Finset.sum_congr rfl fun j _ => card j)
  · intro l
    by_cases hl : l ∈ (∏ a ∈ A, a).primeFactors
    · obtain ⟨j,hj⟩ := support l hl
      rw [Nat.factorization_prod_apply ap, Nat.factorization_prod_apply bp]
      have h0 : (∑ a ∈ active A (p j) (q j), a.factorization l) = ∑ a ∈ A, a.factorization l := by
        refine sum_subset (filter_subset _ _) (fun a ha hna => ?_)
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        exact hna (mem_filter.mpr ⟨ha,hj.elim (fun e => Or.inl (e ▸ hd)) (fun e => Or.inr (e ▸ hd))⟩)
      rw [← h0]
      have H : ∀ i, above (active A (p j) (q j)) (fun z => z.factorization l) i ≤
              above (E j) (fun z => z.factorization l) i := by
        rcases hj with h | h
        · simpa only [h] using left j
        · simpa only [h] using right j
      exact (sum_of_marginals _ _ _ H).trans
        (sum_le_sum_of_subset_of_nonneg (s := E j) (t := B)
          (fun b hb => mem_biUnion.mpr ⟨j,mem_univ _,hb⟩) (fun _ _ _ => Nat.zero_le _))
    · exact (Finsupp.notMem_support_iff.mp hl).le.trans (Nat.zero_le _)

end IntervalCover

#print axioms IntervalCover.two_primes
#print axioms IntervalCover.four_prime_cover
#print axioms IntervalCover.pair_cover
