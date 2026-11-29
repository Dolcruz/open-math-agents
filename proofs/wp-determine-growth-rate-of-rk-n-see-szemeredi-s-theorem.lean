import OMAStatements.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem

theorem OMA.solution : type_of% @OMA.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem.main := by
  intro n
  open OMA.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem in
  have mem : ∀ m a, a ∈ ternary (m + 1) ↔ ∃ x ∈ ternary m, a = 3 * x ∨ a = 3 * x + 1 := by
    intro m a
    simp only [ternary, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨x, hx, Or.inl rfl⟩
      · exact ⟨x, hx, Or.inr rfl⟩
    · rintro ⟨x, hx, rfl | rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩
  induction n with
  | zero =>
    refine ⟨by simp [ternary], by simp [ternary], ?_⟩
    intro a ha b hb c hc _
    simp [ternary] at ha hb hc
    omega
  | succ m ih =>
    obtain ⟨hcard, hsub, hap⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp only [OMA.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem.ternary]
      rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun x y h => by omega),
        Finset.card_image_of_injective _ (fun x y h => by omega), hcard, pow_succ]
      · ring
      · rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_image] at ha hb
        obtain ⟨x, -, rfl⟩ := ha
        obtain ⟨y, -, hy⟩ := hb
        omega
    · intro a ha
      obtain ⟨x, hx, h⟩ := (mem m a).mp ha
      have := Finset.mem_range.mp (hsub hx)
      rw [Finset.mem_range, pow_succ]
      omega
    · intro a ha b hb c hc habc
      obtain ⟨x, hx, hxa⟩ := (mem m a).mp ha
      obtain ⟨y, hy, hyb⟩ := (mem m b).mp hb
      obtain ⟨z, hz, hzc⟩ := (mem m c).mp hc
      have key : x + z = 2 * y ∧ ((a = 3 * x ∧ b = 3 * y ∧ c = 3 * z) ∨
          (a = 3 * x + 1 ∧ b = 3 * y + 1 ∧ c = 3 * z + 1)) := by omega
      obtain ⟨e1, e2⟩ := hap x hx y hy z hz key.1
      omega
