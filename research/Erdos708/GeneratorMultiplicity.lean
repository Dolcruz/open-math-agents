import AdaptiveHall

open Finset
namespace DenseIntervalCover

/-- A prime occurring in at most b neighboring labels can supply at most b
copies of its valuation in the product of common divisors. -/
theorem gcd_product_dvd (G : Finset ℕ) {g b : ℕ} (hg : g ≠ 0)
    (cap : ∀ p, p.Prime → p ∣ g → (G.filter (fun h => p ∣ h)).card ≤ b) :
    (∏ h ∈ G, Nat.gcd g h) ∣ g^b := by
  classical
  have nz (h : ℕ) : Nat.gcd g h ≠ 0 := by
    intro bad
    have d := Nat.gcd_dvd_left g h
    exact hg (by simpa [bad] using d)
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr (fun h _ => nz h)) (pow_ne_zero _ hg)).mp
  intro p
  rw [Nat.factorization_prod_apply (fun h _ => nz h), Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases pr : p.Prime
  · by_cases pg : p ∣ g
    · calc
        _ ≤ ∑ h ∈ G, if p ∣ h then g.factorization p else 0 := by
          apply sum_le_sum
          intro h _
          split_ifs with d
          · exact (Nat.factorization_le_iff_dvd (nz h) hg).mpr (Nat.gcd_dvd_left g h) p
          · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => d (hd.trans (Nat.gcd_dvd_right g h)))]
        _ = (G.filter (fun h => p ∣ h)).card * g.factorization p := by
          rw [← sum_filter]
          simp
        _ ≤ _ := Nat.mul_le_mul_right _ (cap p pr pg)
    · simp [Nat.factorization_eq_zero_of_not_dvd pg,
        fun h => Nat.factorization_eq_zero_of_not_dvd (fun hd => pg (hd.trans (Nat.gcd_dvd_left g h)))]
  · simp [Nat.factorization_eq_zero_of_not_prime _ pr]

/-- If omitting one label exposes a common prime and no prime occurs more
than b times, the minimal gcd-one witness has at most b+1 labels. -/
theorem minimal_witness_size (W G : Finset ℕ) {g b : ℕ} (sub : W ⊆ G) (hg : g ∈ W)
    (rest : ∃ p, p.Prime ∧ ∀ h ∈ W.erase g, p ∣ h)
    (cap : ∀ p, p.Prime → (G.filter (fun h => p ∣ h)).card ≤ b) :
    W.card ≤ b + 1 := by
  obtain ⟨p,hp,div⟩ := rest
  have inc : W.erase g ⊆ G.filter (fun h => p ∣ h) :=
    fun h hh => mem_filter.mpr ⟨sub (mem_of_mem_erase hh), div h hh⟩
  have count := (card_le_card inc).trans (cap p hp)
  rw [card_erase_of_mem hg] at count
  omega

/-- The total size of a collection of sets with at most singleton pairwise
intersections is bounded by their union size plus one per unordered pair. -/
theorem singleton_overlap_mass (T : Finset ℕ) (J : ℕ → Finset ℕ)
    (inter : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (J i ∩ J j).card ≤ 1) :
    ∑ i ∈ T, (J i).card ≤ (T.biUnion J).card + T.card.choose 2 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T fresh ih =>
    have overlaps : (J a ∩ T.biUnion J).card ≤ T.card := by
      have inc : J a ∩ T.biUnion J ⊆ T.biUnion (fun j => J a ∩ J j) := by
        intro x hx
        obtain ⟨hx,h⟩ := mem_inter.mp hx
        obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp h
        exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hx,hxj⟩⟩
      calc
        _ ≤ _ := card_le_card inc
        _ ≤ ∑ j ∈ T, (J a ∩ J j).card := card_biUnion_le
        _ ≤ ∑ _ ∈ T, 1 := sum_le_sum fun j hj => inter a (mem_insert_self ..) j
          (mem_insert_of_mem hj) (fun e => fresh (e ▸ hj))
        _ = _ := by simp
    have prev := ih (fun i hi j hj => inter i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    have balance := card_union_add_card_inter (J a) (T.biUnion J)
    rw [sum_insert fresh, biUnion_insert, card_insert_of_notMem fresh,
      Nat.choose_succ_succ, Nat.choose_one_right]
    change (J a).card + ∑ i ∈ T, (J i).card ≤
      (J a ∪ T.biUnion J).card + (T.card + T.card.choose 2)
    omega

/-- If all sets have at least as many elements as there are sets, the
single-intersection estimate gives a uniform factor of two. -/
theorem batch_union_mass (T : Finset ℕ) (J : ℕ → Finset ℕ)
    (room : ∀ i ∈ T, T.card ≤ (J i).card)
    (inter : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (J i ∩ J j).card ≤ 1) :
    ∑ i ∈ T, (J i).card ≤ 2*(T.biUnion J).card := by
  have comb (n : ℕ) : 2*n.choose 2 ≤ n*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      change 2*(n + n.choose 2) ≤ (n+1)*(n+1)
      nlinarith
  have sq : T.card*T.card ≤ ∑ i ∈ T, (J i).card := by
    calc
      _ = ∑ _ ∈ T, T.card := by simp
      _ ≤ _ := sum_le_sum room
  have half := (comb T.card).trans sq
  have inc := singleton_overlap_mass T J inter
  omega

#print axioms batch_union_mass

#print axioms gcd_product_dvd
#print axioms minimal_witness_size
#print axioms singleton_overlap_mass

end DenseIntervalCover
