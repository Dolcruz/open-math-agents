import Unitary625Range

-- uses note #204514
namespace Unitary625Search

def cappedPositiveProducts : List Nat → Nat → List Nat
  | [], B => if B = 0 then [] else [1]
  | c :: xs, B =>
    cappedPositiveProducts xs B ++
      if c > B then []
      else (cappedPositiveProducts xs (B / c)).map (fun d => c * d)

def cappedSubProds (xs : List Nat) (B : Nat) : List Nat :=
  if xs.contains 0 then (subProds xs).filter (fun d => decide (d ≤ B))
  else cappedPositiveProducts xs B

theorem subProd_pos (xs : List Nat) (hx : 0 ∉ xs) : ∀ d ∈ subProds xs, 0 < d := by
  induction xs with
  | nil => simp [subProds]
  | cons c xs ih =>
    have hc0 : c ≠ 0 := fun h => hx (List.mem_cons.mpr (Or.inl h.symm))
    have hc : 0 < c := by omega
    have ht : 0 ∉ xs := fun h => hx (List.mem_cons_of_mem _ h)
    intro d hd
    simp only [subProds, List.mem_append, List.mem_map] at hd
    rcases hd with hd | ⟨k, hk, rfl⟩
    · exact ih ht d hd
    · exact Nat.mul_pos hc (ih ht k hk)

theorem cappedPositiveProducts_eq (xs : List Nat) (B : Nat) (hx : 0 ∉ xs) :
    cappedPositiveProducts xs B = (subProds xs).filter (fun d => decide (d ≤ B)) := by
  induction xs generalizing B with
  | nil => cases B <;> simp [cappedPositiveProducts, subProds]
  | cons c xs ih =>
    have hc0 : c ≠ 0 := fun h => hx (List.mem_cons.mpr (Or.inl h.symm))
    have hc : 0 < c := by omega
    have ht : 0 ∉ xs := fun h => hx (List.mem_cons_of_mem _ h)
    rw [cappedPositiveProducts, subProds, List.filter_append, ih _ ht, List.filter_map]
    by_cases hB : c > B
    · simp only [hB, if_true, List.append_nil, Function.comp_def]
      have hempty : (subProds xs).filter (fun d => decide (c * d ≤ B)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        have hbound := Nat.le_mul_of_pos_right c (subProd_pos xs ht d hd)
        simp [show ¬ c * d ≤ B by omega]
      rw [hempty]
      simp
    · simp only [hB, if_false, ih _ ht, Function.comp_def]
      have hfun : (fun d : Nat => decide (d ≤ B / c)) =
          (fun d : Nat => decide (c * d ≤ B)) := by
        funext d
        simp [Nat.le_div_iff_mul_le hc, Nat.mul_comm d c]
      rw [hfun]

theorem cappedSubProds_eq_filter (xs : List Nat) (B : Nat) :
    cappedSubProds xs B = (subProds xs).filter (fun d => decide (d ≤ B)) := by
  unfold cappedSubProds
  split
  · rfl
  · apply cappedPositiveProducts_eq
    simpa [List.contains_iff_mem] using ‹¬ xs.contains 0 = true›

theorem flatMap_filter_half (xs : List Nat) (B : Nat) (f : Nat → List Nat) :
    (xs.filter (fun d => decide (d ≤ B / 2))).flatMap f =
      xs.flatMap (fun d => if 2 * d > B then [] else f d) := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    by_cases hd : d ≤ B / 2
    · have hnot : ¬ 2 * d > B := by omega
      simp [hd, hnot, ih]
    · have hgt : 2 * d > B := by omega
      simp [hd, hgt, ih]

theorem cappedSubProds_flatMap (xs : List Nat) (B : Nat) (f : Nat → List Nat) :
    (cappedSubProds xs (B / 2)).flatMap f =
      (subProds xs).flatMap (fun d => if 2 * d > B then [] else f d) := by
  rw [cappedSubProds_eq_filter, flatMap_filter_half]

end Unitary625Search
