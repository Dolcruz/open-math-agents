namespace FiniteClassCount

theorem sum_by_class {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]
    (p : A → Prop) [DecidablePred p] (label : A → C) (v : C → ℤ) :
    (∑ x : A, if p x then v (label x) else 0) =
      ∑ c : C, (((Finset.univ : Finset A).filter
        (fun x => p x ∧ label x = c)).card : ℤ) * v c := by
  classical
  calc
    _ = ∑ x : A, ∑ c : C, if p x ∧ label x = c then v c else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : p x <;> simp [h]
    _ = ∑ c : C, ∑ x : A, if p x ∧ label x = c then v c else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      rw [← Finset.sum_boole, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : p x ∧ label x = c <;> simp [h]

end FiniteClassCount

namespace A186564Lumping

open A186564Bridge A186564Quotient

theorem continuations_eq_qvec (label : Triple → Fin 32)
    (hrow : ∀ t, hGood t → ∀ c : Fin 32,
      ((Finset.univ : Finset Row).filter (fun d =>
        nextOK t d ∧ label (TripleWindow.shift t d) = c)).card = weight (label t) c)
    (n : ℕ) (t : Triple) (ht : hGood t) :
    TripleWindow.continuations nextOK n t = qvec n (label t) := by
  classical
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      change (∑ d : Row, if nextOK t d then
        TripleWindow.continuations nextOK n (TripleWindow.shift t d) else 0) =
          qstep (qvec n) (label t)
      calc
        _ = ∑ d : Row, if nextOK t d then qvec n (label (TripleWindow.shift t d)) else 0 := by
          apply Finset.sum_congr rfl
          intro d _
          by_cases hd : nextOK t d
          · simp only [hd, if_true]
            exact ih (TripleWindow.shift t d) hd.1
          · simp only [hd, if_false]
        _ = ∑ c : Fin 32,
            (((Finset.univ : Finset Row).filter (fun d =>
              nextOK t d ∧ label (TripleWindow.shift t d) = c)).card : ℤ) * qvec n c :=
          FiniteClassCount.sum_by_class (nextOK t)
            (fun d => label (TripleWindow.shift t d)) (qvec n)
        _ = qstep (qvec n) (label t) := by
          simp only [hrow t ht, qstep]

theorem count_of_cert (label : Triple → Fin 32)
    (hrow : ∀ t, hGood t → ∀ c : Fin 32,
      ((Finset.univ : Finset Row).filter (fun d =>
        nextOK t d ∧ label (TripleWindow.shift t d) = c)).card = weight (label t) c)
    (hstart : ∀ c : Fin 32,
      ((Finset.univ : Finset Triple).filter (fun t =>
        hGood t ∧ label t = c)).card = classMultiplicity c)
    (n : ℕ) (hn : 1 ≤ n) :
    (OMA.S_oeis_a186564.a n : ℤ) = totalA n := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [a_eq_continuations]
  calc
    _ = ∑ t : Triple, if hGood t then qvec m (label t) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : hGood t
      · simp only [ht, if_true]
        exact continuations_eq_qvec label hrow m t ht
      · simp only [ht, if_false]
    _ = ∑ c : Fin 32,
        (((Finset.univ : Finset Triple).filter (fun t =>
          hGood t ∧ label t = c)).card : ℤ) * qvec m c :=
      FiniteClassCount.sum_by_class hGood label (qvec m)
    _ = totalA (m + 1) := by simp only [hstart, totalA]

end A186564Lumping
