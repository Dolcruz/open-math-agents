import OMAStatements.S_mse_3145465

theorem OMA.solution : type_of% @OMA.S_mse_3145465.main := by
  intro n D
  have sound : ∀ C, OMA.S_mse_3145465.Marked D C → ∀ x,
      OMA.S_mse_3145465.satisfiesClause C x → ∃ A ∈ D, OMA.S_mse_3145465.satisfiesClause A x := by
    intro C hC
    induction hC with
    | input h => intro x hx; exact ⟨_, h, hx⟩
    | child i b _ _ ih => intro x hx; exact ih x (fun l hl => hx l (List.mem_cons_of_mem _ hl))
    | merge i _ _ ih1 ih2 =>
      intro x hx
      cases hxi : x i
      · apply ih2 x
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hxi
        · exact hx l hl
      · apply ih1 x
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hxi
        · exact hx l hl
  refine ⟨sound, ?_⟩
  intro h x
  let a : Fin (n + 3) := ⟨0, by omega⟩
  let b : Fin (n + 3) := ⟨1, by omega⟩
  let c : Fin (n + 3) := ⟨2, by omega⟩
  have hC := h [(a, x a), (b, x b), (c, x c)] rfl (by
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
    simp [a, b, c, Fin.ext_iff])
  apply sound _ hC x
  intro l hl
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> rfl
