import ProgressionCover

open Finset

namespace DenseIntervalCover

/-- Reserve hosts for several divisors in one cell. Different divisors may use the
same host. Padding the union preserves each divisibility count. -/
theorem reserve_divisors (J P : Finset ℕ) (k : ℕ) (m : ℕ → ℕ)
    (room : k ≤ J.card) (total : ∑ p ∈ P, m p ≤ k)
    (cap : ∀ p, m p ≤ multiples J p) :
    ∃ U ⊆ J, U.card = k ∧ ∀ p ∈ P, m p ≤ multiples U p := by
  classical
  choose E sub cnt using fun p => exists_subset_card_eq (cap p)
  let S := P.biUnion E
  have inc : S ⊆ J := by
    intro b hb
    obtain ⟨p, _, h⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp (sub p h)).1
  have size : S.card ≤ k := card_biUnion_le.trans (by simpa only [cnt] using total)
  obtain ⟨U, su, uj, uk⟩ := exists_subsuperset_card_eq inc size room
  refine ⟨U, uj, uk, ?_⟩
  intro p hp
  rw [← cnt p]
  apply card_le_card
  intro b hb
  exact mem_filter.mpr ⟨su (mem_biUnion.mpr ⟨p, hp, hb⟩), (mem_filter.mp (sub p hb)).2⟩

private theorem class_counts (K : Finset ℕ) (U : ℕ → Finset ℕ)
    (disj : (K : Set ℕ).PairwiseDisjoint U) (d : ℕ) :
    multiples (K.biUnion U) d = ∑ c ∈ K, multiples (U c) d := by
  unfold multiples
  rw [filter_biUnion, card_biUnion]
  intro c hc e he hne
  exact (disj hc he hne).mono (filter_subset ..) (filter_subset ..)

/-- A finite interval product cover from disjoint cofactor classes. The core
label divides every host of its class. Marked first powers are reserved in
the classes and the last factor pays the remaining deficit for each prime. -/
theorem cofactor_cover {M x z : ℕ} (A K P : Finset ℕ) (J : ℕ → Finset ℕ)
    (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ) (last : ℕ → ℕ)
    (input : A ⊆ Ioc 0 M) (inI : ∀ c ∈ K, J c ⊆ Ioc x (x+M))
    (disj : (K : Set ℕ).PairwiseDisjoint J)
    (labels : ∀ c ∈ K, ∀ b ∈ J c, c ∣ b)
    (size : A.card = ∑ c ∈ K, k c)
    (room : ∀ c ∈ K, k c ≤ (J c).card)
    (total : ∀ c ∈ K, ∑ p ∈ P, m c p ≤ k c)
    (cap : ∀ c ∈ K, ∀ p, m c p ≤ multiples (J c) p)
    (small : ∀ p, p.Prime → p ≤ z → ∀ j ≤ M,
      multiples A (p^j) ≤ ∑ c ∈ K, if p^j ∣ c then k c else 0)
    (first : ∀ p, p.Prime → z < p → multiples A p ≤
      (if p ∈ P then ∑ c ∈ K, m c p else 0) + last p)
    (higher : ∀ p, p.Prime → z < p → ∀ j, 2 ≤ j → j ≤ M →
      multiples A (p^j) ≤ last p) :
    ∃ B ⊆ Ioc x (x+M), B.card ≤ A.card + ∑ p ∈ (Icc 1 M).filter Nat.Prime, last p ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  have choice (c : ℕ) : ∃ U ⊆ J c, c ∈ K →
      U.card = k c ∧ ∀ p ∈ P, m c p ≤ multiples U p := by
    by_cases h : c ∈ K
    · obtain ⟨U, sub, n, rows⟩ := reserve_divisors (J c) P (k c) (m c)
        (room c h) (total c h) (cap c h)
      exact ⟨U, sub, fun _ => ⟨n, rows⟩⟩
    · exact ⟨∅, empty_subset _, fun hc => (h hc).elim⟩
  choose U sub info using choice
  let C := K.biUnion U
  have sep : (K : Set ℕ).PairwiseDisjoint U := fun _ hc _ he hne =>
    (disj hc he hne).mono (sub _) (sub _)
  have eqc : C.card = A.card := by
    rw [size, show C.card = ∑ c ∈ K, (U c).card from card_biUnion sep]
    exact sum_congr rfl fun c hc => (info c hc).1
  have inside : C ⊆ Ioc x (x+M) := by
    intro b hb
    obtain ⟨c, hc, h⟩ := mem_biUnion.mp hb
    exact inI c hc (sub c h)
  obtain ⟨B, bi, bound, dvd⟩ := prime_repair A C input inside last (by
    intro p hp j hj
    by_cases hs : p ≤ z
    · apply (small p hp hs j hj).trans
      apply le_trans _ (Nat.le_add_right _ _)
      rw [class_counts K U sep]
      apply sum_le_sum
      intro c hc
      split_ifs with h
      · rw [← (info c hc).1]
        apply card_le_card
        exact fun b hb => mem_filter.mpr ⟨hb, h.trans (labels c hc b (sub c hb))⟩
      · exact Nat.zero_le _
    · have hz := lt_of_not_ge hs
      rcases j with _ | j
      · simp [multiples, eqc]
      rcases j with _ | j
      · simp only [zero_add, pow_one]
        apply (first p hp hz).trans
        apply Nat.add_le_add_right
        split_ifs with h
        · rw [class_counts K U sep]
          exact sum_le_sum fun c hc => (info c hc).2 p h
        · exact Nat.zero_le _
      · exact (higher p hp hz _ (by omega) hj).trans (Nat.le_add_left ..))
  exact ⟨B, bi, eqc ▸ bound, dvd⟩

#print axioms reserve_divisors
#print axioms cofactor_cover

end DenseIntervalCover
