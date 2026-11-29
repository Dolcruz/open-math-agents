import OMAStatements.S_mse_2271294

namespace OMA.Aux_mse_2271294
open OMA.S_mse_2271294

/-- Sum of `D` over consecutive pairs of a list. -/
def walk {V : Type} (D : V → V → ℝ) : List V → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: l => D x y + walk D (y :: l)

theorem cost_eq_walk {V : Type} (D : V → V → ℝ) (f : V) :
    ∀ (x : V) (l : List V), cost D f x l = walk D (x :: l ++ [f]) := by
  intro x l
  induction l generalizing x with
  | nil => simp [cost, walk]
  | cons y l ih => simp [cost, walk, ih]

theorem walk_append_single {V : Type} (D : V → V → ℝ) :
    ∀ (l : List V) (a b : V), walk D (l ++ [a, b]) = walk D (l ++ [a]) + D a b := by
  intro l
  induction l with
  | nil => intro a b; simp [walk]
  | cons x l ih =>
    intro a b
    cases l with
    | nil => simp [walk]
    | cons y l =>
      have := ih a b
      simp only [List.cons_append, walk] at this ⊢
      rw [this]; ring

theorem walk_reverse {V : Type} (D : V → V → ℝ) (hs : ∀ a b, D a b = D b a) :
    ∀ l : List V, walk D l.reverse = walk D l := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      have e : (x :: y :: l).reverse = l.reverse ++ [y, x] := by simp
      rw [e, walk_append_single, show l.reverse ++ [y] = (y :: l).reverse by simp, ih]
      simp only [walk]; rw [hs y x]; ring

end OMA.Aux_mse_2271294

theorem OMA.solution : type_of% @OMA.S_mse_2271294.main := by
  intro V D hs depot u v hne xs hu hv
  by_cases h : OMA.S_mse_2271294.before u v xs
  · exact ⟨xs, List.Perm.refl _, h, rfl⟩
  · refine ⟨xs.reverse, List.reverse_perm xs, ?_, ?_⟩
    · obtain ⟨a, c, rfl⟩ := List.append_of_mem hu
      have hv' : v ∈ a ∨ v ∈ c := by
        rcases List.mem_append.mp hv with h1 | h1
        · exact Or.inl h1
        · rcases List.mem_cons.mp h1 with h2 | h2
          · exact absurd h2.symm hne
          · exact Or.inr h2
      rcases hv' with hva | hvc
      · obtain ⟨a1, a2, rfl⟩ := List.append_of_mem hva
        refine ⟨c.reverse, a2.reverse, a1.reverse, ?_⟩
        simp
      · obtain ⟨c1, c2, rfl⟩ := List.append_of_mem hvc
        exact absurd ⟨a, c1, c2, rfl⟩ h
    · rw [OMA.Aux_mse_2271294.cost_eq_walk, OMA.Aux_mse_2271294.cost_eq_walk]
      rw [← OMA.Aux_mse_2271294.walk_reverse D hs (depot :: xs ++ [depot])]
      simp [List.reverse_append]
