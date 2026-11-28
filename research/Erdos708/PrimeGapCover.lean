import ProgressionCover

open Finset
namespace DenseIntervalCover

/-- Ordered allocation for finite lists of cells. At each step only the earlier
cells meeting the current one can have taken any of its elements. -/
theorem ordered_hosts (N : ℕ) (J : ℕ → Finset ℕ)
    (room : ∀ i < N, ((range i).filter fun j => ¬ Disjoint (J j) (J i)).card < (J i).card) :
    ∃ f : ℕ → ℕ, (∀ i < N, f i ∈ J i) ∧ Set.InjOn f (range N : Set ℕ) := by
  classical
  induction N with
  | zero => exact ⟨id, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨f, cell, inj⟩ := ih fun i hi => room i (by omega)
    let K := (range n).filter fun j => ¬ Disjoint (J j) (J n)
    have less : (K.image f).card < (J n).card := card_image_le.trans_lt (room n (by omega))
    obtain ⟨b, hb, fresh⟩ := Finset.not_subset.mp (fun h => less.not_ge (card_le_card h))
    have ne (i : ℕ) (hi : i < n) : f i ≠ b := by
      intro eqn
      apply fresh
      apply mem_image.mpr
      refine ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, ?_⟩, eqn⟩
      exact fun dis => disjoint_left.mp dis (cell i hi) (eqn ▸ hb)
    let g := Function.update f n b
    have before (i : ℕ) (hi : i < n) : g i = f i := Function.update_of_ne (by omega) ..
    have atn : g n = b := Function.update_self ..
    refine ⟨g, ?_, ?_⟩
    · intro i hi
      by_cases h : i = n
      · simpa [h, atn] using hb
      · rw [before i (by omega)]
        exact cell i (by omega)
    · intro i hi j hj eqn
      have hi' : i < n+1 := mem_range.mp hi
      have hj' : j < n+1 := mem_range.mp hj
      by_cases a : i = n
      · subst i
        by_contra h
        rw [atn, before j (by omega)] at eqn
        exact ne j (by omega) eqn.symm
      by_cases b' : j = n
      · subst j
        rw [atn, before i (by omega)] at eqn
        exact (ne i (by omega) eqn).elim
      exact inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
        (by rwa [before i (by omega), before j (by omega)] at eqn)

/-- Distinct hosts covering all but one prime power from each input suffice.
A companion with exponent zero contributes nothing to the cardinality bound. -/
theorem companion_cover {x M : ℕ} (A : Finset ℕ) (g q e f : ℕ → ℕ)
    (input : A ⊆ Ioc 0 M) (inside : ∀ a ∈ A, f a ∈ Ioc x (x+M))
    (inj : Set.InjOn f A) (part : ∀ a ∈ A, a = g a * q a ^ e a)
    (pr : ∀ a ∈ A, (q a).Prime) (covers : ∀ a ∈ A, g a ∣ f a) :
    ∃ B ⊆ Ioc x (x+M), B.card ≤ A.card + (A.filter (fun a => 0 < e a)).card ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  let C := A.image f
  let T := A.filter (fun a => 0 < e a)
  let m (p : ℕ) := (T.filter fun a => q a = p).card
  have inc : C ⊆ Ioc x (x+M) := by
    intro b h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    exact inside a ha
  obtain ⟨B, bi, bound, dvd⟩ := prime_repair A C input inc m (by
    intro p hp j _
    let G := A.filter (fun a => p^j ∣ g a)
    have split : A.filter (fun a => p^j ∣ a) ⊆ G ∪ T.filter (fun a => q a = p) := by
      intro a ha
      obtain ⟨ha, div⟩ := mem_filter.mp ha
      rw [part a ha] at div
      by_cases h : p^j ∣ g a
      · exact mem_union_left _ (mem_filter.mpr ⟨ha, h⟩)
      · apply mem_union_right
        have pos : 0 < e a := by
          by_contra! zero
          simp [Nat.eq_zero_of_le_zero zero] at div
          exact h div
        have eqn : q a = p := by
          by_contra neq
          have cop := (Nat.coprime_primes hp (pr a ha)).mpr (Ne.symm neq)
          exact h (((cop.pow_left j).pow_right (e a)).dvd_of_dvd_mul_right div)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha, pos⟩, eqn⟩
    have image : G.image f ⊆ C.filter (fun b => p^j ∣ b) := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      obtain ⟨ha, h⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image_of_mem _ ha, h.trans (covers a ha)⟩
    have cost : G.card ≤ multiples C (p^j) := by
      rw [← card_image_of_injOn (inj.mono (show (↑G : Set ℕ) ⊆ A from filter_subset ..))]
      exact card_le_card image
    exact (card_le_card split).trans ((card_union_le ..).trans (Nat.add_le_add_right cost _)))
  have sum_m : ∑ p ∈ (Icc 1 M).filter Nat.Prime, m p ≤ T.card := by
    unfold m
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_le_card (filter_subset ..)
  exact ⟨B, bi, bound.trans (Nat.add_le_add card_image_le sum_m), dvd⟩

#print axioms ordered_hosts
#print axioms companion_cover

end DenseIntervalCover
