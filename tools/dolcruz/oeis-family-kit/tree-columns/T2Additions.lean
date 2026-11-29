/- New invariant for the seed-56 orbit of OEIS A179757 and column A179831.
   These declarations are original to the A179831 adaptation. -/

def OMA.T2 (x1 x2 P1 P2 : OMA.T) : OMA.T :=
  .n (.n (.n .l .l) (.n (.n (.n x1 x2) (.n (.n .l (.n .l .l)) .l)) .l))
    (.n (.n .l (.n (.n (.n .l (.n (.n .l .l) .l)) (.n P1 P2)) .l)) .l)

theorem OMA.step4_T2 (x1 x2 P1 P2 : OMA.T) : ∃ y1 y2 Q1 Q2,
    OMA.rr (OMA.rr (OMA.rr (OMA.rr (OMA.T2 x1 x2 P1 P2)))) = OMA.T2 y1 y2 Q1 Q2
    ∧ OMA.sz y1 + OMA.sz y2 = OMA.sz x1 + OMA.sz x2 + 2
    ∧ OMA.sz Q1 + OMA.sz Q2 = OMA.sz P1 + OMA.sz P2 + 2 := by
  refine ⟨_, _, _, _,
    by simp only [OMA.T2, OMA.rr, OMA.phi, OMA.psi, OMA.mk, OMA.mir] <;> rfl, ?_, ?_⟩
  · simp only [OMA.sz, OMA.sz_mir, OMA.sz_psi2] <;> omega
  · simp only [OMA.sz, OMA.sz_mir, OMA.sz_psi2] <;> omega

theorem OMA.bit_gen_T2 (X R : OMA.T) :
    Nat.testBit (OMA.rv (OMA.T.n
      (OMA.T.n (OMA.T.n OMA.T.l OMA.T.l)
        (OMA.T.n (OMA.T.n X
          (OMA.T.n (OMA.T.n OMA.T.l (OMA.T.n OMA.T.l OMA.T.l)) OMA.T.l)) OMA.T.l)) R))
      (2 * OMA.sz R + 5) = true := by
  have hR := OMA.bits_lt R
  rw [OMA.wd_width, OMA.wd_bits] at hR
  have e : OMA.rv (OMA.T.n
      (OMA.T.n (OMA.T.n OMA.T.l OMA.T.l)
        (OMA.T.n (OMA.T.n X
          (OMA.T.n (OMA.T.n OMA.T.l (OMA.T.n OMA.T.l OMA.T.l)) OMA.T.l)) OMA.T.l)) R)
      = 2 ^ (2 * OMA.sz R + 1) *
        (32 * (2 ^ (2 * OMA.sz X + 11) + 2 ^ (2 * OMA.sz X + 10)
          + 2 ^ (2 * OMA.sz X + 9) + 4 * 2 ^ (2 * OMA.sz X + 6)
          + 2 ^ (2 * OMA.sz X + 5) + 2 ^ (2 * OMA.sz X + 4)
          + 8 * (OMA.wd X).bits + 6) + 16) + 2 * OMA.hb R := by
    simp only [OMA.rv, OMA.hb, OMA.sz, OMA.wd, fork, leaf, OMA.wd_width]
    ring
  rw [e, Nat.testBit_two_pow_mul_add _ hR, if_neg (by omega)]
  have e4 : 2 * OMA.sz R + 5 - (2 * OMA.sz R + 1) = 4 := by omega
  rw [e4, Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  omega

def OMA.Inv2 (j : ℕ) (m : OMA.T) : Prop :=
  ∃ x1 x2 P1 P2, m = OMA.T2 x1 x2 P1 P2 ∧
    OMA.sz x1 + OMA.sz x2 = OMA.sz P1 + OMA.sz P2 + 1 ∧
    OMA.sz P1 + OMA.sz P2 + 8 = 2 * j

theorem OMA.inv_step_T2 (j : ℕ) (m : OMA.T) (h : OMA.Inv2 j m) :
    OMA.Inv2 (j + 1) (OMA.rr (OMA.rr (OMA.rr (OMA.rr m)))) ∧
      Nat.testBit (OMA.rv m) (4 * j + 5) = true := by
  obtain ⟨x1, x2, P1, P2, rfl, hx, hP⟩ := h
  obtain ⟨y1, y2, Q1, Q2, hS, hy, hQ⟩ := OMA.step4_T2 x1 x2 P1 P2
  constructor
  · rw [hS]
    exact ⟨y1, y2, Q1, Q2, rfl, by omega, by omega⟩
  · have hb := OMA.bit_gen_T2 (OMA.T.n x1 x2)
      (OMA.T.n (OMA.T.n OMA.T.l
        (OMA.T.n (OMA.T.n (OMA.T.n OMA.T.l
          (OMA.T.n (OMA.T.n OMA.T.l OMA.T.l) OMA.T.l)) (OMA.T.n P1 P2)) OMA.T.l)) OMA.T.l)
    have e : 4 * j + 5 = 2 * OMA.sz
      (OMA.T.n (OMA.T.n OMA.T.l
        (OMA.T.n (OMA.T.n (OMA.T.n OMA.T.l
          (OMA.T.n (OMA.T.n OMA.T.l OMA.T.l) OMA.T.l)) (OMA.T.n P1 P2)) OMA.T.l)) OMA.T.l) + 5 := by
      simp only [OMA.sz]; omega
    rw [e]
    exact hb

def OMA.isT2 : OMA.T → ℕ → Bool
  | .n (.n (.n .l .l) (.n (.n (.n x1 x2) (.n (.n .l (.n .l .l)) .l)) .l))
      (.n (.n .l (.n (.n (.n .l (.n (.n .l .l) .l)) (.n P1 P2)) .l)) .l), j =>
      (OMA.sz x1 + OMA.sz x2 == OMA.sz P1 + OMA.sz P2 + 1) &&
      (OMA.sz P1 + OMA.sz P2 + 8 == 2 * j)
  | _, _ => false

theorem OMA.isT2_inv (m : OMA.T) (j : ℕ) (h : OMA.isT2 m j = true) : OMA.Inv2 j m := by
  unfold OMA.isT2 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨_, _, _, _, rfl, h.1, h.2⟩
  · exact absurd h (by simp)

def OMA.seed56 : OMA.T := .n (.n .l .l) .l

theorem OMA.seed56_value : OMA.rv OMA.seed56 = 56 := rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.base_T2 : OMA.isT2 (OMA.rrF^[660] OMA.seed56) 165 = true := by decide +kernel
