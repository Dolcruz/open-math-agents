import OMAStatements.S_mse_2861089

theorem OMA.solution : type_of% @OMA.S_mse_2861089.main := by
  intro V _ colour hsym
  have single : ∀ (s : Finset V) (c : Bool), 1 ≤ s.card →
      ∃ t ⊆ s, 0 + 1 ≤ t.card ∧ OMA.S_mse_2861089.monochromatic colour c t := by
    intro s c hs
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    refine ⟨{x}, by simpa using hx, by simp, ?_⟩
    intro y hy z hz hyz
    simp only [Finset.mem_singleton] at hy hz
    exact absurd (hy.trans hz.symm) hyz
  have grow : ∀ (s R : Finset V) (v : V) (c : Bool) (t : Finset V), v ∈ s →
      R ⊆ s.erase v → (∀ x ∈ R, colour v x = c) → t ⊆ R →
      OMA.S_mse_2861089.monochromatic colour c t →
      insert v t ⊆ s ∧ (insert v t).card = t.card + 1 ∧
        OMA.S_mse_2861089.monochromatic colour c (insert v t) := by
    intro s R v c t hv hR hc ht hmono
    have hvt : v ∉ t := fun h => by
      have := hR (ht h)
      simp at this
    refine ⟨?_, Finset.card_insert_of_notMem hvt, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · exact Finset.mem_of_mem_erase (hR (ht hx))
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact hc y (ht hy')
      · rw [hsym]; exact hc x (ht hx')
      · exact hmono x hx' y hy' hxy
  have key : ∀ a b : ℕ, ∀ s : Finset V, (a+b).choose a ≤ s.card →
      (∃ t ⊆ s, a+1 ≤ t.card ∧ OMA.S_mse_2861089.monochromatic colour true t) ∨
      (∃ t ⊆ s, b+1 ≤ t.card ∧ OMA.S_mse_2861089.monochromatic colour false t) := by
    intro a
    induction a with
    | zero =>
      intro b s hs
      left
      simpa using single s true (by simpa using hs)
    | succ a iha =>
      intro b
      induction b with
      | zero =>
        intro s hs
        right
        simpa using single s false (by simpa using hs)
      | succ b ihb =>
        intro s hs
        have hpas : (a + 1 + (b + 1)).choose (a + 1) =
            (a + b + 1).choose a + (a + b + 1).choose (a + 1) := by
          rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by omega, Nat.choose_succ_succ]
        have hpos : 0 < (a + b + 1).choose a := Nat.choose_pos (by omega)
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
        set R := (s.erase v).filter (fun x => colour v x = true) with hRdef
        set B := (s.erase v).filter (fun x => ¬ colour v x = true) with hBdef
        have hcard : R.card + B.card = s.card - 1 := by
          rw [hRdef, hBdef, Finset.card_filter_add_card_filter_not,
            Finset.card_erase_of_mem hv]
        have hRsub : R ⊆ s.erase v := Finset.filter_subset _ _
        have hBsub : B ⊆ s.erase v := Finset.filter_subset _ _
        have hRc : ∀ x ∈ R, colour v x = true := fun x hx => (Finset.mem_filter.mp hx).2
        have hBc : ∀ x ∈ B, colour v x = false := fun x hx => by
          simpa using (Finset.mem_filter.mp hx).2
        have hRs : R ⊆ s := hRsub.trans (Finset.erase_subset _ _)
        have hBs : B ⊆ s := hBsub.trans (Finset.erase_subset _ _)
        by_cases hR : (a + (b + 1)).choose a ≤ R.card
        · rcases iha (b + 1) R hR with ⟨t, ht, htc, hm⟩ | ⟨t, ht, htc, hm⟩
          · obtain ⟨h1, h2, h3⟩ := grow s R v true t hv hRsub hRc ht hm
            exact Or.inl ⟨insert v t, h1, by omega, h3⟩
          · exact Or.inr ⟨t, ht.trans hRs, htc, hm⟩
        · have hB : (a + 1 + b).choose (a + 1) ≤ B.card := by
            rw [show a + (b + 1) = a + b + 1 by omega] at hR
            rw [show a + 1 + b = a + b + 1 by omega]
            omega
          rcases ihb B hB with ⟨t, ht, htc, hm⟩ | ⟨t, ht, htc, hm⟩
          · exact Or.inl ⟨t, ht.trans hBs, htc, hm⟩
          · obtain ⟨h1, h2, h3⟩ := grow s B v false t hv hBsub hBc ht hm
            exact Or.inr ⟨insert v t, h1, by omega, h3⟩
  refine ⟨key, ?_⟩
  intro n s hs
  have hle : (n + n).choose n ≤ 4 ^ n := by
    calc (n + n).choose n ≤ 2 ^ (n + n) := Nat.choose_le_two_pow _ _
      _ = 4 ^ n := by rw [← two_mul, pow_mul]; norm_num
  rcases key n n s (hle.trans hs) with ⟨t, ht, htc, hm⟩ | ⟨t, ht, htc, hm⟩
  · exact ⟨true, t, ht, htc, hm⟩
  · exact ⟨false, t, ht, htc, hm⟩
