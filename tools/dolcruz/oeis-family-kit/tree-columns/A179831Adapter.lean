
theorem OMA.entry_eq56 (n : ℕ) :
    entry n = Nat.testBit (OMA.rv (OMA.rr^[4 * n] OMA.seed56)) (4 * n + 5) := by
  unfold entry
  rw [← OMA.seed56_value, OMA.iter_rv]

def OMA.tbl56 : List Bool := [
  false, false, false, false, true, false, false, true, true, false, false, false,
  true, false, true, true, false, false, false, true, true, false, false, false,
  true, false, false, false, true, false, false, false, true, false, false, false,
  false, false, false, true, true, false, false, false, false, false, false, true,
  true, false, false, false, false, false, true, true, false, false, false, false,
  true, false, false, false, false, false, false, false, false, false, false, true,
  false, false, false, false, false, false, true, false, false, true, true, true,
  false, false, false, false, false, true, false, true, true, false, false, false,
  false, false, false, false, true, true, false, false, false, true, false, false,
  true, false, false, false, true, false, false, true, true, true, false, false,
  false, true, true, false, false, true, false, false, false, false, false, false,
  true, true, false, false, false, false, false, true, true, true, true, false,
  false, false, false, false, false, true, false, false, false, false, true, false,
  false, false, false, false, false, false, false, false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_ok : OMA.chk OMA.tbl56 (OMA.rrF^[4] OMA.seed56) 1 = true := by
  decide +kernel

theorem OMA.iter4 (f : OMA.T → OMA.T) (x : OMA.T) : f^[4] x = f (f (f (f x))) := rfl

theorem OMA.inv56_all : ∀ d : ℕ, OMA.Inv2 (165 + d) (OMA.rr^[4 * d + 660] OMA.seed56) := by
  intro d
  induction d with
  | zero =>
    have h := OMA.base_T2
    rw [show OMA.rrF = OMA.rr from funext OMA.rrF_eq] at h
    exact OMA.isT2_inv _ _ h
  | succ d ih =>
    have h := (OMA.inv_step_T2 _ _ ih).1
    have e : 4 * (d + 1) + 660 = 4 + (4 * d + 660) := by ring
    rw [e, Function.iterate_add_apply, OMA.iter4]
    exact h

theorem OMA.solution : type_of% @OMA.S_oeis_a179831.main := by
  have hok := OMA.tbl56_ok
  rw [show OMA.rrF = OMA.rr from funext OMA.rrF_eq] at hok
  have htab := OMA.chk_spec OMA.tbl56 _ 1 hok
  have hlen : OMA.tbl56.length = 164 := by rfl
  have hent : ∀ i, i < 164 → entry (i + 1) = OMA.tbl56.getD i true := by
    intro i hi
    rw [OMA.entry_eq56]
    have h := htab i (by omega)
    have e1 : 4 * (i + 1) = 4 * i + 4 := by omega
    have e2 : 1 + i = i + 1 := by omega
    rw [e1, Function.iterate_add_apply]
    simpa only [e2] using h
  refine ⟨?_, ?_, ?_⟩
  · have h := hent 163 (by norm_num)
    rw [show (164 : ℕ) = 163 + 1 from rfl, h]
    rfl
  · have hc : (Finset.range 164).filter (fun i => entry (i + 1) = false)
        = (Finset.range 164).filter (fun i => OMA.tbl56.getD i true = false) := by
      apply Finset.filter_congr
      intro i hi
      rw [hent i (by have := Finset.mem_range.mp hi; omega)]
    rw [hc]
    decide +kernel
  · intro n hn
    obtain ⟨d, rfl⟩ : ∃ d, n = 165 + d := ⟨n - 165, by omega⟩
    rw [OMA.entry_eq56]
    have hb := (OMA.inv_step_T2 _ _ (OMA.inv56_all d)).2
    have e : 4 * (165 + d) = 4 * d + 660 := by omega
    rw [e]
    exact hb
