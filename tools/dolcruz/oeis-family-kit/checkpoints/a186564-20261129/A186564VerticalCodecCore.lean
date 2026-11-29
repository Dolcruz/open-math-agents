namespace A186564Vertical

open A186564Bridge

abbrev Quad := Fin 4 → Row

def qColCode (q : Quad) (j : Fin 7) : Fin 81 :=
  finFunctionFinEquiv (fun r : Fin 4 => q r j)

def qColumnsEquiv : Quad ≃ (Fin 7 → Fin 81) where
  toFun q := qColCode q
  invFun w := fun r j => finFunctionFinEquiv.symm (w j) r
  left_inv := by
    intro q
    funext r j
    exact congrFun (finFunctionFinEquiv.symm_apply_apply (fun r : Fin 4 => q r j)) r
  right_inv := by
    intro w
    funext j
    exact (finFunctionFinEquiv (m := 3) (n := 4)).apply_symm_apply (w j)

def qReverseColumns : (Fin 7 → Fin 81) ≃ (Fin 7 → Fin 81) where
  toFun w j := w j.rev
  invFun w j := w j.rev
  left_inv := by intro w; funext j; simp
  right_inv := by intro w; funext j; simp

def quadEquiv : Quad ≃ Fin (81 ^ 7) :=
  qColumnsEquiv.trans (qReverseColumns.trans finFunctionFinEquiv)

def qCode (q : Quad) : ℕ := (quadEquiv q).val

def pairEquiv : (Triple × Row) ≃ Quad where
  toFun p := ![p.1 0, p.1 1, p.1 2, p.2]
  invFun q := (![q 0, q 1, q 2], q 3)
  left_inv := by
    rintro ⟨t, d⟩
    apply Prod.ext
    · funext r
      fin_cases r <;> rfl
    · rfl
  right_inv := by
    intro q
    funext r
    fin_cases r <;> rfl

def pairCodeEquiv : (Triple × Row) ≃ Fin (81 ^ 7) := pairEquiv.trans quadEquiv

def pairCode (t : Triple) (d : Row) : ℕ := (pairCodeEquiv (t, d)).val

@[simp] theorem pairCode_eq (t : Triple) (d : Row) :
    pairCode t d = qCode (pairEquiv (t, d)) := rfl

theorem qCode_lt (q : Quad) : qCode q < 81 ^ 7 := (quadEquiv q).isLt

theorem pairCode_lt (t : Triple) (d : Row) : pairCode t d < 81 ^ 7 :=
  (pairCodeEquiv (t, d)).isLt

theorem pairCode_injective : Function.Injective (fun p : Triple × Row => pairCode p.1 p.2) := by
  intro p q h
  exact pairCodeEquiv.injective (Fin.ext h)

theorem pairCode_surjective (x : ℕ) (hx : x < 81 ^ 7) :
    ∃ t d, pairCode t d = x := by
  let p := pairCodeEquiv.symm ⟨x, hx⟩
  refine ⟨p.1, p.2, ?_⟩
  exact congrArg Fin.val (pairCodeEquiv.apply_symm_apply ⟨x, hx⟩)

theorem qCol_digit (q : Quad) (j : Fin 7) (r : Fin 4) :
    (qColCode q j : ℕ) / 3 ^ (r : ℕ) % 3 = (q r j : ℕ) := by
  exact congrArg Fin.val
    (congrFun (finFunctionFinEquiv.symm_apply_apply (fun r : Fin 4 => q r j)) r)

theorem qCode_column (q : Quad) (j : Fin 7) :
    qCode q / 81 ^ (j.rev : ℕ) % 81 = (qColCode q j : ℕ) := by
  have h := congrFun
    (finFunctionFinEquiv.symm_apply_apply (fun k : Fin 7 => qColCode q k.rev)) j.rev
  change (finFunctionFinEquiv (fun k : Fin 7 => qColCode q k.rev) : ℕ) /
    81 ^ (j.rev : ℕ) % 81 = (qColCode q j : ℕ)
  simpa only [finFunctionFinEquiv_symm_apply_val, Fin.rev_rev] using congrArg Fin.val h

theorem qCol_pair_top (t : Triple) (d : Row) (j : Fin 7) :
    (qColCode (pairEquiv (t, d)) j : ℕ) % 27 = (A186564Codec.colCode t j : ℕ) := by
  have h0 := (t 0 j).isLt
  have h1 := (t 1 j).isLt
  have h2 := (t 2 j).isLt
  have h3 := (d j).isLt
  simp only [qColCode, A186564Codec.colCode, finFunctionFinEquiv_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    pairEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons] at *
  change (((t 0 j : ℕ) * 1 + ((t 1 j : ℕ) * 3 +
    ((t 2 j : ℕ) * 9 + ((d j : ℕ) * 27 + 0)))) % 27) =
      (t 0 j : ℕ) * 1 + ((t 1 j : ℕ) * 3 + ((t 2 j : ℕ) * 9 + 0))
  omega

theorem qCol_pair_bottom (t : Triple) (d : Row) (j : Fin 7) :
    (qColCode (pairEquiv (t, d)) j : ℕ) / 3 =
      (A186564Codec.colCode (TripleWindow.shift t d) j : ℕ) := by
  have h0 := (t 0 j).isLt
  have h1 := (t 1 j).isLt
  have h2 := (t 2 j).isLt
  have h3 := (d j).isLt
  simp only [qColCode, A186564Codec.colCode, finFunctionFinEquiv_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    pairEquiv, Equiv.coe_fn_mk, TripleWindow.shift,
    Fin.cons_zero, Fin.cons_succ, Fin.tail_cons] at *
  change (((t 0 j : ℕ) * 1 + ((t 1 j : ℕ) * 3 +
    ((t 2 j : ℕ) * 9 + ((d j : ℕ) * 27 + 0)))) / 3) =
      (t 1 j : ℕ) * 1 + ((t 2 j : ℕ) * 3 + ((d j : ℕ) * 9 + 0))
  omega

theorem top_pairCode (t : Triple) (d : Row) :
    top 7 (pairCode t d) = A186564Codec.code t := by
  change (∑ i ∈ Finset.range 7, (pairCode t d / 81 ^ i % 27) * 27 ^ i) =
    (finFunctionFinEquiv (fun i : Fin 7 => A186564Codec.colCode t i.rev) : ℕ)
  rw [finFunctionFinEquiv_apply, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have h := qCode_column (pairEquiv (t, d)) i.rev
  simp only [Fin.rev_rev, ← pairCode_eq] at h
  have htop := qCol_pair_top t d i.rev
  congr 1
  omega

theorem bottom_pairCode (t : Triple) (d : Row) :
    bottom 7 (pairCode t d) = A186564Codec.code (TripleWindow.shift t d) := by
  change (∑ i ∈ Finset.range 7, (pairCode t d / 81 ^ i / 3 % 27) * 27 ^ i) =
    (finFunctionFinEquiv (fun i : Fin 7 =>
      A186564Codec.colCode (TripleWindow.shift t d) i.rev) : ℕ)
  rw [finFunctionFinEquiv_apply, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have h := qCode_column (pairEquiv (t, d)) i.rev
  simp only [Fin.rev_rev, ← pairCode_eq] at h
  have hbottom := qCol_pair_bottom t d i.rev
  congr 1
  omega

theorem pair_good (t : Triple) (d : Row) :
    OMA.S_oeis_a186564.Good (n := 2) (pairEquiv (t, d)) ↔
      hGood t ∧ nextOK t d := by
  have hp : pairEquiv (t, d) = TripleWindow.extendRows t (fun _ : Fin 1 => d) := by
    funext r
    fin_cases r <;> rfl
  rw [hp]
  simpa only [TripleWindow.PathOK, and_true] using
    A186564Bridge.good_extend_iff 1 t (fun _ => d)

end A186564Vertical
