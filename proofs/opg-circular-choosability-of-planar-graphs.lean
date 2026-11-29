import OMAStatements.S_opg_circular_choosability_of_planar_graphs

theorem OMA.solution : type_of% @OMA.S_opg_circular_choosability_of_planar_graphs.main := by
  refine ⟨?_, ?_⟩
  · intro p L hL
    have pick : ∀ (S : Finset (Fin p)) (v : Fin 4), S.card < 4 → ∃ x ∈ L v, x ∉ S := by
      intro S v hS
      by_contra hcon
      push_neg at hcon
      have := Finset.card_le_card (show L v ⊆ S from hcon)
      have := hL v
      omega
    obtain ⟨x0, hx0, -⟩ := pick ∅ 0 (by simp)
    obtain ⟨x1, hx1, hx1n⟩ := pick {x0} 1 (by simp)
    obtain ⟨x2, hx2, hx2n⟩ := pick {x0, x1} 2 (Finset.card_le_two.trans_lt (by norm_num))
    obtain ⟨x3, hx3, hx3n⟩ := pick {x0, x1, x2} 3 (Finset.card_le_three.trans_lt (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx1n hx2n hx3n
    refine ⟨![x0, x1, x2, x3], ?_, ?_⟩
    · intro v; fin_cases v <;> simpa
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  · rintro ⟨c, hc⟩
    have := Fintype.card_le_of_injective c hc
    simp at this
