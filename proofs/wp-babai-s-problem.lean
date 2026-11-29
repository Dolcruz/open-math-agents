import OMAStatements.S_wp_babai_s_problem

theorem babai_core : ∀ S T : Finset (Fin 5), 0 ∉ S → 0 ∉ T →
    OMA.S_wp_babai_s_problem.symmetric S → OMA.S_wp_babai_s_problem.symmetric T →
    S.card = T.card → ∃ u : Fin 5, u ≠ 0 ∧ ∀ x : Fin 5, x ∈ S ↔ u * x ∈ T := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_wp_babai_s_problem.main := by
  intro S T hS hT sS sT f hf
  apply babai_core S T hS hT sS sT
  have h1 : S.card = Fintype.card {y : Fin 5 // y - 0 ∈ S} := by
    rw [Fintype.card_subtype]; congr 1; ext y; simp
  have h2 : Fintype.card {y : Fin 5 // y - 0 ∈ S} = Fintype.card {y : Fin 5 // f y - f 0 ∈ T} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun y => hf 0 y))
  have h3 : Fintype.card {y : Fin 5 // f y - f 0 ∈ T} = Fintype.card {z : Fin 5 // z - f 0 ∈ T} :=
    Fintype.card_congr (f.subtypeEquiv (fun y => Iff.rfl))
  have h4 : Fintype.card {z : Fin 5 // z - f 0 ∈ T} = Fintype.card {w : Fin 5 // w ∈ T} :=
    Fintype.card_congr ((Equiv.subRight (f 0)).subtypeEquiv (fun z => by simp))
  rw [h1, h2, h3, h4, Fintype.card_coe]
