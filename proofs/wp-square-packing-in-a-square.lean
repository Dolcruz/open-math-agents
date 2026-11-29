import OMAStatements.S_wp_square_packing_in_a_square

theorem sqpack_nat_sep (m n : ℕ) (h : m ≠ n) : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith

theorem OMA.solution : type_of% @OMA.S_wp_square_packing_in_a_square.main := by
  intro a
  constructor
  · rintro ⟨p, hb, hsep⟩
    by_contra ha
    push_neg at ha
    let bx : Fin 12 → Fin 3 := fun i =>
      if (p i).1 < a / 4 then 0 else if (p i).1 < a / 2 then 1 else 2
    let byy : Fin 12 → Fin 3 := fun i =>
      if (p i).2 < 1 then 0 else if (p i).2 < 2 then 1 else 2
    obtain ⟨i, j, hij, hf⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i => (bx i, byy i)) (by simp)
    have hfx : bx i = bx j := (Prod.ext_iff.mp hf).1
    have hfy : byy i = byy j := (Prod.ext_iff.mp hf).2
    obtain ⟨hi1, hi2, hi3, hi4⟩ := hb i
    obtain ⟨hj1, hj2, hj3, hj4⟩ := hb j
    have hx : |(p i).1 - (p j).1| < 1 := by
      simp only [bx] at hfx
      rw [abs_sub_lt_iff]
      split_ifs at hfx <;> first | exact absurd hfx (by decide) | (constructor <;> linarith)
    have hy : |(p i).2 - (p j).2| < 1 := by
      simp only [byy] at hfy
      rw [abs_sub_lt_iff]
      split_ifs at hfy <;> first | exact absurd hfy (by decide) | (constructor <;> linarith)
    rcases hsep i j hij with h | h <;> linarith
  · intro ha
    refine ⟨fun i => ((((i : ℕ) % 4 : ℕ) : ℝ), (((i : ℕ) / 4 : ℕ) : ℝ)), ?_, ?_⟩
    · intro i
      have hi := i.isLt
      have h1 : (i : ℕ) % 4 ≤ 3 := by omega
      have h2 : (i : ℕ) / 4 ≤ 2 := by omega
      have h1' : (((i : ℕ) % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast h1
      have h2' : (((i : ℕ) / 4 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h2
      exact ⟨by positivity, by linarith, by positivity, by linarith⟩
    · intro i j hij
      have : (i : ℕ) % 4 ≠ (j : ℕ) % 4 ∨ (i : ℕ) / 4 ≠ (j : ℕ) / 4 := by
        by_contra hc
        push_neg at hc
        apply hij
        ext
        omega
      rcases this with h | h
      · exact Or.inl (sqpack_nat_sep _ _ h)
      · exact Or.inr (sqpack_nat_sep _ _ h)
