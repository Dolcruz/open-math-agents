import OMAStatements.S_oeis_a179831
import Mathlib

/-
The universal tree/word bridge below is adapted from DanielZagaynov's
A179771 proof, upstream PR86804 (open, unmerged when reused), head d7e44733b7b79bf8870dd5ebf72f10fe1b0f98fc,
blob 6b30e93314c5e339eb282a1b9a97b587796de289 (Apache-2.0).
The seed-56 T2 invariant, bit lemma, finite certificate and A179831 adapter
are new here. The original theorem for A179771 is not used.
-/

open OMA.S_oeis_a179831

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
inductive OMA.T : Type
  | l : OMA.T
  | n : OMA.T → OMA.T → OMA.T
  deriving DecidableEq

open OMA OMA.T

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.sz : OMA.T → ℕ
  | .l => 0
  | .n a b => OMA.sz a + OMA.sz b + 1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.wd : OMA.T → Word
  | .l => leaf
  | .n a b => fork (OMA.wd a) (OMA.wd b)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.hb : OMA.T → ℕ
  | .l => 0
  | .n a b => 2 ^ (2 * OMA.sz a + 2 * OMA.sz b + 1) + (OMA.wd a).bits * 2 ^ (2 * OMA.sz b) + OMA.hb b

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.mir : OMA.T → OMA.T
  | .l => .l
  | .n a b => .n (OMA.mir b) (OMA.mir a)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.mk (p : OMA.T × OMA.T) : OMA.T := .n p.1 p.2

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.psi : OMA.T → OMA.T → OMA.T × OMA.T
  | .l, .l => (.l, .l)
  | .l, .n s1 s2 => (.l, OMA.mk (OMA.psi s1 s2))
  | .n .l s2, p2 => (OMA.mk (OMA.psi s2 p2), .l)
  | .n (.n u1 u2) s2, p2 => (OMA.mk (OMA.psi u1 u2), OMA.mk (OMA.psi s2 p2))
termination_by a b => OMA.sz a + OMA.sz b
decreasing_by all_goals (simp only [OMA.sz]; omega)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.phi : OMA.T → OMA.T
  | .l => .n .l .l
  | .n .l q => .n (OMA.phi q) .l
  | .n (.n a b) q => .n (OMA.mk (OMA.psi a b)) (OMA.phi q)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.wd_width (t : OMA.T) : (OMA.wd t).width = 2 * OMA.sz t + 1 := by
  induction t with
  | l => rfl
  | n a b iha ihb => simp only [OMA.wd, OMA.sz, fork, iha, ihb]; ring

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.wd_bits (t : OMA.T) : (OMA.wd t).bits = 2 * OMA.hb t := by
  induction t with
  | l => rfl
  | n a b iha ihb =>
    simp only [OMA.wd, OMA.hb, fork, OMA.wd_width, ihb]
    ring

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.scan_step (q d : ℕ) (st : List Word) (hq : 1 ≤ q) (hd : d < 4) :
    baseFourScan (4 * q + d) st = baseFourScan q (baseFourStep d st) := by
  have h1 : ¬ (4 * q + d ≤ 2) := by omega
  have h2 : (4 * q + d) / 4 = q := by omega
  have h3 : (4 * q + d) % 4 = d := by omega
  conv_lhs => rw [baseFourScan]
  rw [if_neg h1, h2, h3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.scan_one (st : List Word) : baseFourScan 1 st = st := by
  rw [baseFourScan]; simp

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.scan_psi (a b : OMA.T) : ∀ (p : ℕ) (st : List Word), 1 ≤ p →
    baseFourScan (p * 2 ^ ((OMA.wd a).width + (OMA.wd b).width)
        + ((OMA.wd a).bits * 2 ^ (OMA.wd b).width + (OMA.wd b).bits)) st
      = baseFourScan p (OMA.wd (OMA.mk (OMA.psi a b)) :: st) := by
  induction a, b using OMA.psi.induct with
  | case1 =>
    intro p st hp
    have e : p * 2 ^ ((OMA.wd OMA.T.l).width + (OMA.wd OMA.T.l).width)
        + ((OMA.wd OMA.T.l).bits * 2 ^ (OMA.wd OMA.T.l).width + (OMA.wd OMA.T.l).bits) = 4 * p + 0 := by
      simp only [OMA.wd, leaf]; ring
    rw [e, OMA.scan_step p 0 st hp (by norm_num)]
    simp [baseFourStep, OMA.psi, OMA.mk, OMA.wd]
  | case2 s1 s2 ih =>
    intro p st hp
    have e : p * 2 ^ ((OMA.wd OMA.T.l).width + (OMA.wd (OMA.T.n s1 s2)).width)
        + ((OMA.wd OMA.T.l).bits * 2 ^ (OMA.wd (OMA.T.n s1 s2)).width + (OMA.wd (OMA.T.n s1 s2)).bits)
        = (4 * p + 1) * 2 ^ ((OMA.wd s1).width + (OMA.wd s2).width)
          + ((OMA.wd s1).bits * 2 ^ (OMA.wd s2).width + (OMA.wd s2).bits) := by
      simp only [OMA.wd, leaf, fork]; ring
    rw [e, ih (4 * p + 1) st (by omega), OMA.scan_step p 1 _ hp (by norm_num)]
    simp [baseFourStep, OMA.psi, OMA.mk, OMA.wd]
  | case3 s2 p2 ih =>
    intro p st hp
    have e : p * 2 ^ ((OMA.wd (OMA.T.n OMA.T.l s2)).width + (OMA.wd p2).width)
        + ((OMA.wd (OMA.T.n OMA.T.l s2)).bits * 2 ^ (OMA.wd p2).width + (OMA.wd p2).bits)
        = (4 * p + 2) * 2 ^ ((OMA.wd s2).width + (OMA.wd p2).width)
          + ((OMA.wd s2).bits * 2 ^ (OMA.wd p2).width + (OMA.wd p2).bits) := by
      simp only [OMA.wd, leaf, fork]; ring
    rw [e, ih (4 * p + 2) st (by omega), OMA.scan_step p 2 _ hp (by norm_num)]
    simp [baseFourStep, OMA.psi, OMA.mk, OMA.wd]
  | case4 u1 u2 s2 p2 ih1 ih2 =>
    intro p st hp
    have e : p * 2 ^ ((OMA.wd (OMA.T.n (OMA.T.n u1 u2) s2)).width + (OMA.wd p2).width)
        + ((OMA.wd (OMA.T.n (OMA.T.n u1 u2) s2)).bits * 2 ^ (OMA.wd p2).width + (OMA.wd p2).bits)
        = ((4 * p + 3) * 2 ^ ((OMA.wd u1).width + (OMA.wd u2).width)
            + ((OMA.wd u1).bits * 2 ^ (OMA.wd u2).width + (OMA.wd u2).bits))
            * 2 ^ ((OMA.wd s2).width + (OMA.wd p2).width)
          + ((OMA.wd s2).bits * 2 ^ (OMA.wd p2).width + (OMA.wd p2).bits) := by
      simp only [OMA.wd, leaf, fork]; ring
    rw [e, ih2 _ st (Nat.succ_le_of_lt (by positivity)), ih1 (4 * p + 3) _ (by omega),
      OMA.scan_step p 3 _ hp (by norm_num)]
    simp [baseFourStep, OMA.psi, OMA.mk, OMA.wd]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.scan_phi (m : OMA.T) : ∀ (p : ℕ) (st : List Word), 1 ≤ p →
    baseFourScan (p * 2 ^ (2 * OMA.sz m) + OMA.hb m) (fork leaf leaf :: st)
      = baseFourScan p (OMA.wd (OMA.phi m) :: st) := by
  induction m using OMA.phi.induct with
  | case1 =>
    intro p st hp
    simp [OMA.sz, OMA.hb, OMA.phi, OMA.wd]
  | case2 q ih =>
    intro p st hp
    have e : p * 2 ^ (2 * OMA.sz (OMA.T.n OMA.T.l q)) + OMA.hb (OMA.T.n OMA.T.l q)
        = (4 * p + 2) * 2 ^ (2 * OMA.sz q) + OMA.hb q := by
      simp only [OMA.sz, OMA.hb, OMA.wd, leaf]; ring
    rw [e, ih (4 * p + 2) st (by omega), OMA.scan_step p 2 _ hp (by norm_num)]
    simp [baseFourStep, OMA.phi, OMA.wd]
  | case3 a b q ih =>
    intro p st hp
    have e : p * 2 ^ (2 * OMA.sz (OMA.T.n (OMA.T.n a b) q)) + OMA.hb (OMA.T.n (OMA.T.n a b) q)
        = ((4 * p + 3) * 2 ^ ((OMA.wd a).width + (OMA.wd b).width)
            + ((OMA.wd a).bits * 2 ^ (OMA.wd b).width + (OMA.wd b).bits)) * 2 ^ (2 * OMA.sz q)
          + OMA.hb q := by
      simp only [OMA.sz, OMA.hb, OMA.wd, fork, OMA.wd_width]; ring
    rw [e, ih _ st (Nat.succ_le_of_lt (by positivity)), OMA.scan_psi a b (4 * p + 3) _ (by omega),
      OMA.scan_step p 3 _ hp (by norm_num)]
    simp [baseFourStep, OMA.phi, OMA.wd]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.dig_even (q : ℕ) (hq : 1 ≤ q) : Nat.digits 2 (2 * q) = 0 :: Nat.digits 2 q := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * q) % 2 = 0 := by omega
  have h2 : (2 * q) / 2 = q := by omega
  rw [h1, h2]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.dig_odd (q : ℕ) : Nat.digits 2 (2 * q + 1) = 1 :: Nat.digits 2 q := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * q + 1) % 2 = 1 := by omega
  have h2 : (2 * q + 1) / 2 = q := by omega
  rw [h1, h2]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.refl_a (t : OMA.T) : ∀ (q : ℕ) (st : List Word), 1 ≤ q →
    (Nat.digits 2 (q * 2 ^ (OMA.wd t).width + (OMA.wd t).bits)).foldl reflectionStep st
      = (Nat.digits 2 q).foldl reflectionStep (OMA.wd (OMA.mir t) :: st) := by
  induction t with
  | l =>
    intro q st hq
    have e : q * 2 ^ (OMA.wd OMA.T.l).width + (OMA.wd OMA.T.l).bits = 2 * q := by
      simp only [OMA.wd, leaf]; ring
    rw [e, OMA.dig_even q hq]
    simp [reflectionStep, OMA.mir, OMA.wd]
  | n a b iha ihb =>
    intro q st hq
    have e : q * 2 ^ (OMA.wd (OMA.T.n a b)).width + (OMA.wd (OMA.T.n a b)).bits
        = ((2 * q + 1) * 2 ^ (OMA.wd a).width + (OMA.wd a).bits) * 2 ^ (OMA.wd b).width
          + (OMA.wd b).bits := by
      simp only [OMA.wd, fork]; ring
    rw [e, ihb _ st (Nat.succ_le_of_lt (by positivity)), iha (2 * q + 1) _ (by omega), OMA.dig_odd q]
    simp [reflectionStep, OMA.mir, OMA.wd]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.hb_pos (a b : OMA.T) : 0 < OMA.hb (OMA.T.n a b) := by
  rw [OMA.hb]; positivity

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.refl_top (a b : OMA.T) :
    (Nat.digits 2 (OMA.hb (OMA.T.n a b))).foldl reflectionStep [leaf]
      = [OMA.wd (OMA.mir (OMA.T.n a b))] := by
  have hX := OMA.hb_pos a b
  have s1 : (Nat.digits 2 (OMA.hb (OMA.T.n a b))).foldl reflectionStep [leaf]
      = (Nat.digits 2 (2 * OMA.hb (OMA.T.n a b))).foldl reflectionStep [] := by
    rw [OMA.dig_even _ hX]; simp [reflectionStep]
  have e : 2 * OMA.hb (OMA.T.n a b)
      = (1 * 2 ^ (OMA.wd a).width + (OMA.wd a).bits) * 2 ^ (OMA.wd b).width + (OMA.wd b).bits := by
    simp only [OMA.hb, OMA.wd_width, OMA.wd_bits]; ring
  rw [s1, e, OMA.refl_a b _ [] (Nat.succ_le_of_lt (by positivity)), OMA.refl_a a 1 _ le_rfl]
  have d1 : Nat.digits 2 1 = [1] := by
    have := OMA.dig_odd 0
    simpa using this
  rw [d1]
  simp [reflectionStep, OMA.mir, OMA.wd]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.bits_lt (t : OMA.T) : (OMA.wd t).bits < 2 ^ (OMA.wd t).width := by
  induction t with
  | l => simp [OMA.wd, leaf]
  | n a b iha ihb =>
    simp only [OMA.wd, fork]
    have h := Nat.mul_le_mul_right (2 ^ (OMA.wd b).width) (Nat.succ_le_of_lt iha)
    rw [show 1 + (OMA.wd a).width + (OMA.wd b).width = ((OMA.wd a).width + (OMA.wd b).width) + 1 by ring,
      pow_succ, pow_add]
    nlinarith [h, ihb]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.dig_len (a b : OMA.T) :
    (Nat.digits 2 (OMA.hb (OMA.T.n a b))).length = 2 * OMA.sz (OMA.T.n a b) := by
  have hpos := OMA.hb_pos a b
  have hlow : 2 ^ (2 * OMA.sz a + 2 * OMA.sz b + 1) ≤ OMA.hb (OMA.T.n a b) := by
    rw [OMA.hb]; omega
  have hhigh : OMA.hb (OMA.T.n a b) < 2 ^ (2 * OMA.sz a + 2 * OMA.sz b + 1 + 1) := by
    have h := OMA.bits_lt (OMA.T.n a b)
    rw [OMA.wd_bits, OMA.wd_width] at h
    have e : 2 * OMA.sz (OMA.T.n a b) + 1 = (2 * OMA.sz a + 2 * OMA.sz b + 1 + 1) + 1 := by
      simp only [OMA.sz]; ring
    rw [e, pow_succ _ (2 * OMA.sz a + 2 * OMA.sz b + 1 + 1)] at h
    omega
  rw [Nat.digits_len 2 _ (by norm_num) (ne_of_gt hpos), Nat.log_eq_of_pow_le_of_lt_pow hlow hhigh]
  simp only [OMA.sz]; ring

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.rv (m : OMA.T) : ℕ := 2 * (2 ^ (2 * OMA.sz m) + OMA.hb m)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.rr (m : OMA.T) : OMA.T := OMA.mir (OMA.phi m)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.phi_node (m : OMA.T) : ∃ x y, OMA.phi m = OMA.T.n x y := by
  cases m with
  | l => exact ⟨_, _, by rw [OMA.phi]⟩
  | n a q =>
    cases a with
    | l => exact ⟨_, _, by rw [OMA.phi]⟩
    | n a b => exact ⟨_, _, by rw [OMA.phi, OMA.mk]⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.rowStep_rv (m : OMA.T) : rowStep (OMA.rv m) = OMA.rv (OMA.rr m) := by
  obtain ⟨x, y, hxy⟩ := OMA.phi_node m
  have h1 : OMA.rv m / 2 = 2 ^ (2 * OMA.sz m) + OMA.hb m := by
    unfold OMA.rv; omega
  have h2 : baseFourScan (2 ^ (2 * OMA.sz m) + OMA.hb m) [fork leaf leaf] = [OMA.wd (OMA.phi m)] := by
    have h := OMA.scan_phi m 1 [] le_rfl
    rw [one_mul] at h
    rw [h, OMA.scan_one]
  have h3 : (OMA.wd (OMA.T.n x y)).bits / 2 = OMA.hb (OMA.T.n x y) := by
    rw [OMA.wd_bits]; omega
  have h4 : (OMA.wd (OMA.mir (OMA.T.n x y))).bits / 2 = OMA.hb (OMA.mir (OMA.T.n x y)) := by
    rw [OMA.wd_bits]; omega
  have h5 : (Nat.digits 2 (OMA.hb (OMA.mir (OMA.T.n x y)))).length
      = 2 * OMA.sz (OMA.mir (OMA.T.n x y)) := by
    rw [OMA.mir]; exact OMA.dig_len _ _
  unfold rowStep
  simp only [h1, h2, hxy, List.headD_cons, h3, OMA.refl_top, h4, h5]
  rw [OMA.rr, hxy, OMA.rv]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.rowStep_of_scan (k : ℕ) (x y : OMA.T)
    (h2 : baseFourScan (k / 2) [fork leaf leaf] = [OMA.wd (OMA.T.n x y)]) :
    rowStep k = OMA.rv (OMA.mir (OMA.T.n x y)) := by
  have h3 : (OMA.wd (OMA.T.n x y)).bits / 2 = OMA.hb (OMA.T.n x y) := by
    rw [OMA.wd_bits]; omega
  have h4 : (OMA.wd (OMA.mir (OMA.T.n x y))).bits / 2 = OMA.hb (OMA.mir (OMA.T.n x y)) := by
    rw [OMA.wd_bits]; omega
  have h5 : (Nat.digits 2 (OMA.hb (OMA.mir (OMA.T.n x y)))).length
      = 2 * OMA.sz (OMA.mir (OMA.T.n x y)) := by
    rw [OMA.mir]; exact OMA.dig_len _ _
  unfold rowStep
  simp only [h2, List.headD_cons, h3, OMA.refl_top, h4, h5]
  rw [OMA.rv]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.m2 : OMA.T := OMA.T.n (OMA.T.n (OMA.T.n OMA.T.l OMA.T.l) OMA.T.l) OMA.T.l

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.row2 : rowStep 42 = OMA.rv OMA.m2 := by
  have h2 : baseFourScan (42 / 2) [fork leaf leaf]
      = [OMA.wd (OMA.T.n OMA.T.l (OMA.T.n OMA.T.l (OMA.T.n OMA.T.l OMA.T.l)))] := by
    rw [show (42 : ℕ) / 2 = 4 * 5 + 1 from rfl, OMA.scan_step 5 1 _ (by norm_num) (by norm_num),
      show (5 : ℕ) = 4 * 1 + 1 from rfl, OMA.scan_step 1 1 _ (by norm_num) (by norm_num), OMA.scan_one]
    simp [baseFourStep, OMA.wd]
  rw [OMA.rowStep_of_scan 42 _ _ h2]
  simp [OMA.mir, OMA.m2]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.iter_rv : ∀ (k : ℕ) (m : OMA.T), rowStep^[k] (OMA.rv m) = OMA.rv (OMA.rr^[k] m) := by
  intro k
  induction k with
  | zero => intro m; rfl
  | succ k ih =>
    intro m
    rw [Function.iterate_succ_apply, OMA.rowStep_rv, ih, Function.iterate_succ_apply]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.sz_mir (t : OMA.T) : OMA.sz (OMA.mir t) = OMA.sz t := by
  induction t with
  | l => rfl
  | n a b iha ihb => simp only [OMA.mir, OMA.sz, iha, ihb]; omega

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.sz_psi (a b : OMA.T) : OMA.sz (OMA.mk (OMA.psi a b)) = OMA.sz a + OMA.sz b + 1 := by
  induction a, b using OMA.psi.induct with
  | case1 => simp [OMA.psi, OMA.mk, OMA.sz]
  | case2 s1 s2 ih => simp only [OMA.psi, OMA.mk, OMA.sz] at ih ⊢; omega
  | case3 s2 p2 ih => simp only [OMA.psi, OMA.mk, OMA.sz] at ih ⊢; omega
  | case4 u1 u2 s2 p2 ih1 ih2 => simp only [OMA.psi, OMA.mk, OMA.sz] at ih1 ih2 ⊢; omega

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.sz_psi' (a b : OMA.T) :
    OMA.sz (OMA.psi a b).1 + OMA.sz (OMA.psi a b).2 = OMA.sz a + OMA.sz b := by
  have h := OMA.sz_psi a b
  simp only [OMA.mk, OMA.sz] at h
  omega

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.psiF : ℕ → OMA.T → OMA.T → OMA.T × OMA.T
  | 0, _, _ => (.l, .l)
  | _ + 1, .l, .l => (.l, .l)
  | f + 1, .l, .n s1 s2 => (.l, OMA.mk (OMA.psiF f s1 s2))
  | f + 1, .n .l s2, p2 => (OMA.mk (OMA.psiF f s2 p2), .l)
  | f + 1, .n (.n u1 u2) s2, p2 => (OMA.mk (OMA.psiF f u1 u2), OMA.mk (OMA.psiF f s2 p2))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.psiF_eq : ∀ (f : ℕ) (a b : OMA.T), OMA.sz a + OMA.sz b < f →
    OMA.psiF f a b = OMA.psi a b := by
  intro f
  induction f with
  | zero => intro a b h; omega
  | succ f ih =>
    intro a b h
    match a, b with
    | .l, .l => simp [OMA.psiF, OMA.psi]
    | .l, .n s1 s2 =>
      simp only [OMA.sz] at h
      simp only [OMA.psiF, OMA.psi]
      rw [ih s1 s2 (by omega)]
    | .n .l s2, p2 =>
      simp only [OMA.sz] at h
      simp only [OMA.psiF, OMA.psi]
      rw [ih s2 p2 (by omega)]
    | .n (.n u1 u2) s2, p2 =>
      simp only [OMA.sz] at h
      simp only [OMA.psiF, OMA.psi]
      rw [ih u1 u2 (by omega), ih s2 p2 (by omega)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.phiF : OMA.T → OMA.T
  | .l => .n .l .l
  | .n .l q => .n (OMA.phiF q) .l
  | .n (.n a b) q => .n (OMA.mk (OMA.psiF (OMA.sz a + OMA.sz b + 1) a b)) (OMA.phiF q)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.phiF_eq (m : OMA.T) : OMA.phiF m = OMA.phi m := by
  induction m using OMA.phi.induct with
  | case1 => simp [OMA.phiF, OMA.phi]
  | case2 q ih => simp only [OMA.phiF, OMA.phi, ih]
  | case3 a b q ih =>
    simp only [OMA.phiF, OMA.phi, ih]
    rw [OMA.psiF_eq _ a b (by omega)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.rrF (m : OMA.T) : OMA.T := OMA.mir (OMA.phiF m)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.rrF_eq (m : OMA.T) : OMA.rrF m = OMA.rr m := by
  rw [OMA.rrF, OMA.rr, OMA.phiF_eq]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.enc : OMA.T → ℕ → ℕ
  | .l, acc => 2 * acc
  | .n a b, acc => OMA.enc b (OMA.enc a (2 * acc + 1))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.enc_eq (t : OMA.T) :
    ∀ acc, OMA.enc t acc = acc * 2 ^ (OMA.wd t).width + (OMA.wd t).bits := by
  induction t with
  | l => intro acc; simp only [OMA.enc, OMA.wd, leaf]; ring
  | n a b iha ihb => intro acc; simp only [OMA.enc, OMA.wd, fork, iha, ihb]; ring

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.enc_rv (m : OMA.T) : OMA.enc m 1 = OMA.rv m := by
  rw [OMA.enc_eq, OMA.wd_width, OMA.wd_bits, OMA.rv]; ring

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.chk : List Bool → OMA.T → ℕ → Bool
  | [], _, _ => true
  | b :: t, m, i => (Nat.testBit (OMA.enc m 1) (4 * i + 5) == b)
      && OMA.chk t (OMA.rrF (OMA.rrF (OMA.rrF (OMA.rrF m)))) (i + 1)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.chk_spec : ∀ (t : List Bool) (m : OMA.T) (i : ℕ), OMA.chk t m i = true →
    ∀ j, j < t.length →
      Nat.testBit (OMA.rv (OMA.rr^[4 * j] m)) (4 * (i + j) + 5) = t.getD j true := by
  intro t
  induction t with
  | nil => intro m i _ j hj; simp at hj
  | cons b t ih =>
    intro m i h j hj
    simp only [OMA.chk, Bool.and_eq_true, beq_iff_eq, OMA.rrF_eq, OMA.enc_rv] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have h3 := ih _ _ h.2 j (by simpa using hj)
      have e1 : 4 * (j + 1) = 4 * j + 4 := by ring
      have e2 : 4 * (i + (j + 1)) + 5 = 4 * (i + 1 + j) + 5 := by ring
      rw [e1, Function.iterate_add_apply, e2]
      simpa using h3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.sz_psi2 (a b : OMA.T) :
    OMA.sz (OMA.psi a b).2 + OMA.sz (OMA.psi a b).1 = OMA.sz a + OMA.sz b := by
  have h := OMA.sz_psi' a b
  omega



/- New invariant for the seed-56 orbit of OEIS A179757 and column A179831.
   Append after the universal tree core from the attributed A179771 proof.
   These declarations are original to the A179831 adaptation. -/

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.T2 (x1 x2 P1 P2 : OMA.T) : OMA.T :=
  .n (.n (.n .l .l) (.n (.n (.n x1 x2) (.n (.n .l (.n .l .l)) .l)) .l))
    (.n (.n .l (.n (.n (.n .l (.n (.n .l .l) .l)) (.n P1 P2)) .l)) .l)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.step4_T2 (x1 x2 P1 P2 : OMA.T) : ∃ y1 y2 Q1 Q2,
    OMA.rr (OMA.rr (OMA.rr (OMA.rr (OMA.T2 x1 x2 P1 P2)))) = OMA.T2 y1 y2 Q1 Q2
    ∧ OMA.sz y1 + OMA.sz y2 = OMA.sz x1 + OMA.sz x2 + 2
    ∧ OMA.sz Q1 + OMA.sz Q2 = OMA.sz P1 + OMA.sz P2 + 2 := by
  refine ⟨_, _, _, _,
    by simp only [OMA.T2, OMA.rr, OMA.phi, OMA.psi, OMA.mk, OMA.mir] <;> rfl, ?_, ?_⟩
  · simp only [OMA.sz, OMA.sz_mir, OMA.sz_psi2] <;> omega
  · simp only [OMA.sz, OMA.sz_mir, OMA.sz_psi2] <;> omega

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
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

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.Inv2 (j : ℕ) (m : OMA.T) : Prop :=
  ∃ x1 x2 P1 P2, m = OMA.T2 x1 x2 P1 P2 ∧
    OMA.sz x1 + OMA.sz x2 = OMA.sz P1 + OMA.sz P2 + 1 ∧
    OMA.sz P1 + OMA.sz P2 + 8 = 2 * j

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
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

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.isT2 : OMA.T → ℕ → Bool
  | .n (.n (.n .l .l) (.n (.n (.n x1 x2) (.n (.n .l (.n .l .l)) .l)) .l))
      (.n (.n .l (.n (.n (.n .l (.n (.n .l .l) .l)) (.n P1 P2)) .l)) .l), j =>
      (OMA.sz x1 + OMA.sz x2 == OMA.sz P1 + OMA.sz P2 + 1) &&
      (OMA.sz P1 + OMA.sz P2 + 8 == 2 * j)
  | _, _ => false

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.isT2_inv (m : OMA.T) (j : ℕ) (h : OMA.isT2 m j = true) : OMA.Inv2 j m := by
  unfold OMA.isT2 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨_, _, _, _, rfl, h.1, h.2⟩
  · exact absurd h (by simp)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.seed56 : OMA.T := .n (.n .l .l) .l

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.seed56_value : OMA.rv OMA.seed56 = 56 := rfl


/- Generated bounded kernel certificates. No trusted computation or new axioms. -/

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.chk_append_true (t u : List Bool) (m : OMA.T) (i : ℕ)
    (h : OMA.chk t m i = true)
    (hu : OMA.chk u (OMA.rrF^[4 * t.length] m) (i + t.length) = true) :
    OMA.chk (t ++ u) m i = true := by
  induction t generalizing m i with
  | nil => simpa using hu
  | cons b t ih =>
    simp only [List.cons_append, OMA.chk, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    apply ih _ _ h.2
    have e : 4 * (t.length + 1) = 4 * t.length + 4 := by omega
    have ei : i + (t.length + 1) = (i + 1) + t.length := by omega
    rw [List.length_cons, e, Function.iterate_add_apply, ei] at hu
    exact hu



open OMA.S_oeis_a179831
open OMA OMA.T


set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.entry_eq56 (n : ℕ) :
    entry n = Nat.testBit (OMA.rv (OMA.rr^[4 * n] OMA.seed56)) (4 * n + 5) := by
  unfold entry
  rw [← OMA.seed56_value, OMA.iter_rv]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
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


/- Generated bounded kernel certificates. No trusted computation or new axioms. -/

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.treeEq56 : OMA.T → OMA.T → Bool
  | .l, .l => true
  | .n a b, .n c d => OMA.treeEq56 a c && OMA.treeEq56 b d
  | _, _ => false

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.eq_of_treeEq56 (a b : OMA.T) (h : OMA.treeEq56 a b = true) : a = b := by
  induction a generalizing b with
  | l =>
    cases b with
    | l => rfl
    | n c d => simp [OMA.treeEq56] at h
  | n a c iha ihc =>
    cases b with
    | l => simp [OMA.treeEq56] at h
    | n b d =>
      simp only [OMA.treeEq56, Bool.and_eq_true] at h
      rw [iha _ h.1, ihc _ h.2]


set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_0 : OMA.T := .n (.n (.l) (.l)) (.l)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_4 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_36 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.l))) (.l)) (.l)))) (.n (.n (.l) (.l)) (.l))) (.l))) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.l)))) (.l)))) (.l))) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_68 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l)))) (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l))) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.l))) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l)))))) (.l)))) (.n (.l) (.n (.l) (.l))))) (.l))) (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.l) (.l)))) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.n (.l) (.l)))))) (.l))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.l)))))) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_100 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.n (.n (.l) (.l)) (.n (.l) (.l))))) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l))) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.l))) (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.n (.l) (.l))) (.l)) (.n (.l) (.l)))) (.l))))))) (.l))) (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.l)))) (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l)) (.n (.l) (.l)))) (.n (.l) (.l)))))) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l))) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.l)))))))) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_132 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.l) (.l))))) (.l))) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l))) (.l))) (.n (.l) (.l))) (.l)) (.l)) (.n (.l) (.n (.l) (.l)))) (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l))))) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.l))))) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l))))) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l))))) (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l)) (.n (.l) (.l))) (.l))) (.l))) (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.l)))))) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))) (.l)) (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)) (.l)) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l))))) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l))))))) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.l)) (.l)) (.n (.l) (.l)))) (.l)))) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_164 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l))))) (.l)) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.n (.l) (.l))))))) (.l)))) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)) (.l)) (.l))) (.n (.l) (.l))))) (.l)) (.l)) (.l)))) (.l)))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.l) (.l)) (.l))) (.l)))) (.l))) (.l)) (.l)) (.l)) (.n (.l) (.l))) (.l))))) (.n (.l) (.l))) (.l)) (.n (.l) (.l))) (.l))) (.l))) (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.l) (.n (.l) (.l))))) (.l)) (.n (.l) (.n (.l) (.l)))) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l))))) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l)))))))) (.n (.l) (.n (.l) (.l))))) (.l))) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l)))) (.n (.l) (.l))) (.l))) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))))) (.l)))) (.l))))))) (.l)) (.n (.l) (.l))) (.l)))) (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.l)))))) (.l)) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_196 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.l)) (.l)) (.l))) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l)))))) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))))) (.l)) (.n (.l) (.l)))) (.l)))) (.l))) (.n (.n (.l) (.l)) (.n (.l) (.l))))) (.l)) (.n (.l) (.l))))) (.l)) (.n (.l) (.l))) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l))) (.n (.l) (.l)))) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.l))))))) (.n (.l) (.l))))) (.l)) (.l)) (.l)) (.n (.l) (.l))) (.l))) (.l))) (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l))) (.l)) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.l)) (.l)) (.n (.l) (.l)))) (.l)) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.n (.n (.l) (.l)) (.l)))) (.l))) (.l)) (.l)) (.l))) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.n (.l) (.l))))) (.n (.l) (.l)))))) (.n (.l) (.l)))))) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.l))) (.n (.l) (.l))) (.n (.l) (.l))) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.l) (.l))))))))))) (.l)) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_228 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))))) (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l)) (.n (.l) (.n (.l) (.l)))) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))))) (.n (.l) (.l)))) (.n (.l) (.l)))))) (.l)) (.l))) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l))) (.n (.l) (.n (.l) (.l))))) (.l)) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.l)))))) (.n (.l) (.l)))) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l))))))) (.l))) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l))) (.l)))) (.l))))) (.l)) (.l))))) (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.l))) (.l))) (.n (.l) (.n (.l) (.l))))) (.l))) (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l))))) (.n (.n (.l) (.n (.l) (.l))) (.l)))) (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.l)))))) (.l)) (.n (.l) (.l))) (.l)) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.l)) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.l)))) (.l)) (.l)) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.l)) (.l))) (.n (.l) (.l)))))) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l))) (.l)))))) (.l)) (.n (.n (.l) (.l)) (.l))))) (.n (.l) (.l))))))) (.n (.l) (.l))) (.l)))) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l)) (.l)))) (.l)) (.l))))) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_260 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l)))))))) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l))))) (.l))) (.l)) (.n (.l) (.n (.l) (.l)))))) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l))) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)) (.l)))) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.l))) (.l)))))) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.l)) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))))))) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l))) (.l)) (.l)) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.n (.l) (.n (.l) (.l))))))))) (.l))) (.l)))) (.l)) (.l)) (.l)) (.l))) (.l))) (.n (.l) (.n (.l) (.l)))))))))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l)))) (.l))) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.l)) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.l)))))) (.n (.n (.l) (.l)) (.l)))) (.n (.l) (.l)))))))))) (.l))) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l)))) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l)))) (.n (.l) (.n (.l) (.l)))) (.l)) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.l)))) (.l)))) (.l)))))) (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l)) (.n (.l) (.l)))) (.l)) (.l))) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))))) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.l))))) (.l)) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.l)))))) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.l)) (.n (.l) (.n (.l) (.l)))) (.l)) (.n (.l) (.l))))) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_292 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l)) (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)) (.l)) (.l))))) (.n (.l) (.n (.n (.l) (.l)) (.l))))) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.l)))) (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l)) (.l)) (.l)) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l))))))) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l))))) (.l))) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l))))) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)) (.l)))) (.n (.l) (.l)))))) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l))))))) (.l))) (.l)))) (.l)) (.l)) (.l))) (.l)))))) (.n (.l) (.n (.l) (.l)))) (.l)))) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)))) (.l))) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.n (.l) (.l)))) (.l)) (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)) (.l)) (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l)) (.l)) (.l)) (.l)) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))))) (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))))) (.n (.n (.l) (.n (.l) (.l))) (.l)))))) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.l)) (.l))) (.l)) (.n (.l) (.l)))) (.l)) (.l)) (.l))))) (.l))) (.n (.l) (.l)))))))))) (.n (.l) (.n (.l) (.l)))) (.l)) (.l))) (.l)) (.l))) (.n (.l) (.l))) (.l)))))) (.l)) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.l)) (.l)) (.l)) (.l))) (.n (.n (.l) (.l)) (.l)))) (.l)) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l)))) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.l))))) (.l))) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_324 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.l))))) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)) (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)) (.n (.l) (.l))) (.l))) (.l))) (.l)) (.l))))) (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.l)))) (.l)) (.l))))) (.l))) (.l)) (.l)) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l))))) (.l)) (.l))) (.n (.l) (.n (.l) (.l)))) (.l))) (.l)) (.l)) (.l)))) (.l))) (.n (.l) (.l))) (.l)) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l))))))) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.l) (.l)))) (.n (.n (.l) (.l)) (.n (.l) (.l)))))) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.l))) (.l)) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.l)))) (.l)) (.l)))) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)))) (.n (.l) (.n (.l) (.l)))) (.l)) (.l))) (.l))) (.n (.l) (.n (.l) (.l)))) (.l))) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.l) (.l))))))) (.l))) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l)))) (.l)) (.l)) (.l)) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.n (.l) (.n (.l) (.l))))) (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l)))) (.l)) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))) (.l)) (.l))) (.l)) (.l)) (.l)) (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.l)) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l))))) (.l))))) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l)))) (.l)))) (.l)) (.l)) (.l)) (.l)))))))))) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.l)))))))) (.l)))))) (.n (.l) (.n (.l) (.l))))) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.l)))))))) (.l)) (.l))) (.n (.n (.l) (.l)) (.l)))) (.l))) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)) (.l)) (.l))))) (.n (.l) (.n (.l) (.l)))) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.n (.l) (.l)))))) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_356 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.l))))) (.l)) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l))) (.l)) (.l)) (.l)) (.l)) (.l)) (.l))) (.l)))))) (.n (.l) (.l))))) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)) (.l))) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l)) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.l) (.l))) (.n (.l) (.n (.l) (.l)))) (.l))) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.n (.l) (.l))) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l)))) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.l))))) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)))))) (.n (.l) (.n (.l) (.l)))) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))) (.l)))) (.l)) (.l)) (.l))))) (.l)) (.n (.l) (.l)))) (.n (.n (.l) (.l)) (.l))))))) (.l))) (.n (.l) (.n (.l) (.l))))))))) (.l)) (.l))) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)) (.l)))) (.l))))))) (.l)))))) (.l)) (.n (.l) (.l)))) (.l)) (.n (.l) (.l)))))))) (.l))) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))))) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l))))) (.l))) (.l)) (.n (.l) (.l)))) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l))) (.l)) (.l))) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l))))))) (.l))))) (.n (.l) (.l)))) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l)))) (.l))) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.l))))) (.n (.l) (.l))) (.l)) (.l)) (.l)) (.l))) (.l))) (.l)))) (.n (.l) (.l))) (.l)))) (.l)) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l)))))) (.l))))) (.l)) (.l))) (.l))) (.n (.l) (.l))) (.l)))) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l))))))))) (.l))))))) (.l)) (.l)) (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l)))) (.l)) (.n (.n (.l) (.l)) (.l))) (.l)) (.l)) (.l)) (.l))) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_388 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.l))) (.l)) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.l) (.l)))))) (.l)) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.l) (.n (.l) (.l)))))) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)) (.l)))))))) (.l))) (.l))))))) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l))))) (.l)) (.l))) (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.l) (.l)))) (.l))) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.l) (.l)))))) (.l)) (.l)) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l)) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.n (.l) (.l))) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l))))))) (.l)))))))) (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.l) (.l)))) (.l)) (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.l))))))) (.n (.l) (.l)))) (.l))) (.l))) (.l)) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)) (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l))))))))) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.l) (.l)))))) (.l)) (.l))))))) (.l)) (.n (.l) (.n (.l) (.l)))))) (.n (.l) (.l))))) (.l))) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l))) (.l)))) (.l)) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.l))) (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)) (.l))) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l)) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l)))))) (.n (.l) (.l))) (.l)))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.l))) (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)))))) (.l))) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l))))) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.l)) (.l)) (.l))))) (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l)) (.l)) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.l)))))))) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.n (.l) (.l))))) (.l))) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.l)))) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)))) (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l))))) (.l))) (.l)) (.n (.l) (.n (.l) (.l)))))) (.l)))) (.l))) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.l) (.l)))) (.l))) (.l))) (.l)))) (.l)))) (.l))) (.n (.l) (.n (.l) (.l)))) (.l)) (.l))) (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.l) (.l))))) (.l)) (.l)) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l))) (.l)))))) (.n (.l) (.l))) (.l)) (.l)) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_420 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l)))) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.l) (.l))))))) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l)))) (.l)) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.l))) (.n (.l) (.l)))) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))))) (.l))) (.l)) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l))))))) (.n (.l) (.l))))))) (.l))) (.l)) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.l))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.l) (.l))) (.l))) (.n (.n (.l) (.l)) (.l))) (.l))) (.l)) (.l))))) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l))))) (.l)) (.l))))))))))))) (.l)) (.l)))) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.l))))) (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l))))) (.n (.l) (.l))))) (.l))) (.n (.l) (.n (.l) (.n (.l) (.l)))))))) (.l))) (.l)) (.l)))) (.l)))) (.l)) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.l)))))))) (.n (.l) (.l))))) (.n (.l) (.l))) (.l))) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l))) (.n (.l) (.l))) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.n (.l) (.l)))) (.l)) (.n (.n (.l) (.l)) (.l))) (.l))) (.l)))) (.l))))) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l)) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)))) (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.l) (.l)))))) (.l)) (.n (.l) (.l))))) (.l)) (.l)) (.l))) (.l))))) (.n (.l) (.l))) (.l)) (.l)) (.l)) (.l))) (.l)) (.l)) (.n (.l) (.n (.l) (.l)))) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.l)))) (.n (.l) (.n (.l) (.l)))) (.l)) (.l)))) (.l))) (.l))) (.l))) (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)) (.n (.l) (.n (.l) (.l)))) (.l)) (.n (.l) (.l)))))) (.n (.l) (.l))) (.n (.l) (.l))) (.l)) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.l) (.l)))) (.l)) (.l))) (.l)) (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)) (.l))) (.n (.l) (.l)))) (.l)) (.l)))) (.l)) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l))))) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l)))) (.l)) (.l))) (.l)) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))))) (.n (.l) (.l)))) (.l))) (.l))) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l)))))))))) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_452 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.l))))) (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.l)))))) (.l))) (.l)) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.l))) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.l)) (.l)) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.l))))) (.n (.l) (.n (.l) (.l)))) (.n (.n (.l) (.n (.l) (.l))) (.l))))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)) (.n (.l) (.l))) (.l))))))))) (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)) (.n (.l) (.n (.l) (.l)))) (.l)) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l))))))) (.l))) (.n (.n (.l) (.l)) (.l)))))) (.n (.l) (.l)))) (.l)))) (.l)) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l))) (.l))) (.l)))) (.l)) (.n (.l) (.l)))))) (.l)) (.l))) (.l)))) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))))) (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)))) (.l)) (.n (.n (.l) (.l)) (.l))) (.l)) (.l))) (.n (.l) (.n (.l) (.n (.l) (.l)))))))) (.n (.l) (.l)))))) (.l)) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.l)))) (.l))) (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.n (.l) (.l)))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l)))))) (.n (.n (.l) (.l)) (.l)))))) (.l))) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)))))) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l))))) (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.l) (.l)))) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l)) (.l))))) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l)) (.n (.n (.l) (.l)) (.l)))))))) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.l)))) (.l)) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l)))) (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.l)) (.l)) (.l)) (.l)) (.l))) (.l))))) (.n (.l) (.l)))) (.l)) (.l)))) (.l)) (.l)) (.l)) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l))))) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.l))) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l)))) (.l)) (.l)) (.n (.l) (.l))) (.l))))))) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l)))))) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l)))))) (.l)))) (.l)) (.l))) (.l)) (.l))) (.l)))))) (.l))) (.l)))) (.l))) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.l))))) (.n (.l) (.l))) (.l)) (.l))) (.n (.l) (.n (.l) (.l)))) (.l)))) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.n (.l) (.l))) (.l))))) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l))) (.n (.l) (.l))) (.l)) (.l)) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_484 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.l) (.l))) (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)) (.l)) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.l))))) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l)))) (.l)) (.l))) (.n (.l) (.l))))) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))))))))))) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))))) (.n (.l) (.l)))))) (.l))) (.l)) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)))) (.n (.l) (.l)))) (.l)) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.n (.l) (.l)))))))) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l))))) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l)))) (.l))) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.l)) (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)) (.n (.l) (.l))))) (.l)))) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.l))) (.l)) (.l)))) (.l))))))) (.l)) (.l))))) (.l))) (.l)) (.l)) (.l)) (.l))))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.n (.n (.l) (.l)) (.l)))) (.n (.l) (.l))))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l)) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.l)))))) (.n (.l) (.l))))) (.l))) (.l))))) (.n (.n (.l) (.l)) (.l))) (.l))))) (.n (.l) (.n (.n (.l) (.l)) (.l))))) (.n (.l) (.l))) (.l))))) (.n (.l) (.l))))) (.n (.l) (.l))) (.l))) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l))) (.l))) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.l)) (.l)) (.l))) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.l)))))) (.l)) (.l)) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)))))) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.n (.n (.l) (.n (.l) (.l))) (.l)))) (.l))))) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l))) (.l)) (.l)) (.n (.l) (.l))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l))) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.l))) (.l)))) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.l))))) (.n (.l) (.l)))) (.l)) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.l)))))) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l)))) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.l))) (.l)) (.l)))))) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.l)))))) (.l)) (.n (.l) (.n (.l) (.l)))) (.l)) (.l)) (.l))))))) (.l)))) (.l))) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.l)))))) (.l))) (.n (.l) (.l))))))) (.l)) (.l)) (.l)) (.l)) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l))))))) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.l))) (.l)))) (.l)) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))))) (.n (.l) (.n (.l) (.l)))))) (.n (.l) (.l)))) (.n (.n (.l) (.l)) (.l)))))))) (.n (.n (.l) (.l)) (.l)))) (.n (.l) (.l)))))))) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_516 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l)) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.l)) (.l)) (.l)) (.l)) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.l)))) (.l)) (.l))) (.l))) (.l)) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l))))))) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.l))))) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l)))) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l)))))))) (.l)))) (.n (.l) (.n (.l) (.l)))) (.l)) (.l)) (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.l)) (.l)) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.l) (.n (.l) (.l)))))) (.l)) (.l)) (.n (.l) (.l))) (.l)) (.n (.l) (.l)))) (.n (.l) (.l))))) (.l))) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))))) (.n (.l) (.l))) (.l)) (.l)) (.l))) (.l))) (.n (.n (.l) (.l)) (.l))) (.l))) (.l)))) (.l)))) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))))) (.n (.n (.n (.l) (.l)) (.l)) (.l))))) (.l)))) (.l))) (.l)) (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l))) (.l)) (.l)) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.l))))) (.n (.l) (.l)))) (.l))) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.l)))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.l) (.l))))) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.l))) (.n (.l) (.l))) (.l)) (.n (.l) (.n (.l) (.n (.l) (.l)))))) (.n (.l) (.n (.l) (.l))))))))) (.l))) (.l))))))))) (.n (.l) (.n (.l) (.n (.l) (.l)))))) (.n (.l) (.n (.l) (.l)))) (.l))) (.n (.l) (.l))) (.n (.l) (.l)))))) (.n (.l) (.l))) (.l))) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l)))) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.n (.l) (.l)))) (.l))))) (.l)) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l))) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.l) (.l))) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l))) (.l))) (.l)))) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)))) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l))))))) (.l)) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))))) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.l))) (.l)) (.l))) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l))) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l)) (.n (.l) (.l))))) (.n (.l) (.l)))))) (.l)) (.l)))) (.l)) (.n (.l) (.l)))) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.l)))))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.n (.l) (.n (.l) (.l)))))))) (.l))) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l)))))) (.l)))) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.l)) (.l)) (.l)) (.l)) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.l)) (.l)))) (.n (.l) (.l))))) (.n (.n (.l) (.l)) (.l))))) (.n (.n (.l) (.l)) (.l))))))) (.l)) (.l)) (.l)) (.l)) (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.l) (.l)))) (.l)) (.l)) (.l))) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.n (.l) (.l)))))) (.l)) (.l))) (.l)) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))))))) (.n (.n (.l) (.n (.l) (.l))) (.l))))))) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))))) (.l)))))))) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_548 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l))))) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l))) (.l)) (.l)) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.l)))) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))) (.l)) (.l))) (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l))))) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.l))) (.l)))) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.n (.l) (.l))))) (.l))))) (.n (.l) (.l)))))) (.l)) (.l))))) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)))) (.l)) (.l)) (.l)))))))) (.n (.l) (.l)))) (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l)))) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)))) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l)) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.l) (.l)))))) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.l) (.l))) (.l)) (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.l)) (.l)) (.l))) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.l) (.l))))))))))) (.l))) (.n (.l) (.l))) (.n (.l) (.n (.l) (.l)))) (.l)) (.l)))) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l))))) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.l) (.l)))) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.l)))) (.l))) (.l)) (.l)))))) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l))))) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l)))) (.l)))) (.l)) (.l)) (.n (.l) (.n (.l) (.l))))))) (.l)))) (.l)))))))) (.l)))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l))))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))))))) (.n (.l) (.l)))))) (.n (.l) (.l))) (.l))) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)) (.l))) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.l) (.l))))))) (.l))))) (.l)))) (.l)) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.n (.l) (.n (.l) (.l)))) (.l)))) (.n (.l) (.l))) (.l)) (.n (.n (.l) (.l)) (.l))) (.l)) (.l)) (.n (.n (.l) (.l)) (.l)))) (.n (.n (.l) (.l)) (.l))) (.l)) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.l))) (.l))) (.l)) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.l))))))) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l))))))) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.l)) (.l))))) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.l)) (.l)) (.n (.l) (.l))) (.l))))) (.l)))) (.l))) (.l)) (.l)) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l)) (.l)) (.n (.l) (.n (.l) (.l))))) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.n (.n (.l) (.l)) (.l))) (.l)) (.l))) (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.n (.l) (.l)))) (.l)))) (.l)) (.l))))) (.n (.l) (.l))) (.n (.l) (.n (.l) (.l)))) (.l)))) (.l)) (.l)) (.n (.l) (.n (.l) (.n (.l) (.l)))))) (.n (.l) (.l))) (.l)) (.l))))) (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l)))) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l))))) (.l)))) (.n (.l) (.l))) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)))))) (.l))) (.n (.l) (.l))))) (.l)) (.l)))) (.l)) (.n (.n (.l) (.l)) (.l))) (.l)) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.n (.n (.l) (.l)) (.l))) (.l))))))) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_580 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l)))) (.l)) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l)))))))) (.l)) (.n (.l) (.l))))) (.n (.l) (.l))) (.l))) (.l))) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l)) (.n (.l) (.n (.l) (.l)))) (.l)))))) (.n (.n (.l) (.l)) (.l))) (.l))) (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)) (.l)) (.l)) (.l)) (.l))) (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l))))) (.n (.l) (.l))) (.n (.l) (.n (.l) (.l)))) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.l))))) (.n (.l) (.l))) (.n (.l) (.l))))) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l)))) (.n (.n (.l) (.l)) (.l))) (.l)) (.n (.l) (.l))))) (.l))) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l))))))) (.n (.l) (.n (.l) (.l)))) (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l))))) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l))))) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l))))))) (.l)))))))) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.l)) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.l))))) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l))) (.l)) (.l)))) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))))) (.n (.l) (.n (.n (.l) (.l)) (.l))))) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.l))))) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.l))) (.n (.n (.l) (.l)) (.l))))))) (.n (.l) (.l)))) (.n (.l) (.n (.l) (.l))))) (.l)))) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.l))) (.l)) (.l))) (.l)))))) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.n (.l) (.n (.l) (.n (.l) (.l)))))))))))) (.n (.l) (.l)))))) (.l))) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l)))) (.l)) (.l))) (.l)) (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l))) (.l)))) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.l))) (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.l))) (.n (.l) (.n (.l) (.l)))) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l)) (.l)) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)) (.n (.l) (.n (.l) (.l)))))) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l))))) (.l)))) (.l))) (.l))) (.l)) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.l) (.l))))) (.n (.l) (.n (.l) (.l))))) (.l)) (.n (.n (.l) (.l)) (.l)))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l)))) (.n (.l) (.l)))) (.l)) (.n (.l) (.l))) (.l))) (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l))))))) (.l))) (.n (.l) (.n (.l) (.n (.l) (.l))))))) (.l)) (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.n (.l) (.l)))) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l))))))) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.l)) (.n (.l) (.l)))))))))) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l)) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l)))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.l)) (.l)) (.l)))))) (.n (.l) (.n (.l) (.l)))) (.l))))) (.n (.l) (.n (.l) (.l)))) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l))))))) (.l))) (.n (.l) (.l))) (.n (.l) (.n (.l) (.l)))))) (.l)))) (.n (.l) (.l)))) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.l) (.n (.l) (.n (.l) (.l)))))) (.n (.l) (.l))) (.l)) (.l))) (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)) (.n (.l) (.l))) (.l)) (.l))) (.n (.l) (.l)))) (.l))) (.n (.l) (.l))))) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l))))) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))) (.l)))) (.l)) (.l))) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l))))) (.l)) (.l))) (.l))) (.l)) (.l)))))) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_612 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l)) (.n (.l) (.l))) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)) (.n (.l) (.l)))) (.n (.n (.l) (.l)) (.l))) (.l)) (.l))) (.l))) (.l)) (.l))) (.l)))) (.l)) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l)))) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.l)) (.l))) (.n (.l) (.l))) (.l))) (.l)) (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l))) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l))) (.l)) (.n (.l) (.l))) (.l)) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))))) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l))))))) (.n (.l) (.l))) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.l)))) (.l))) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.l))) (.l)) (.l)) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l))))))))) (.l))) (.n (.l) (.l)))) (.l))) (.n (.l) (.l))) (.l)) (.l))))))) (.l)) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.l)) (.l))) (.l))) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.n (.n (.l) (.l)) (.l)))) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.l))) (.l))))) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)) (.l)) (.l)))) (.l)))) (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)) (.l)) (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l))) (.l)) (.l)))) (.l)) (.l))) (.l))) (.l)) (.l)) (.l)))) (.l)))) (.l))) (.n (.l) (.l))))) (.n (.n (.l) (.l)) (.l))))) (.l))) (.l))) (.n (.n (.l) (.l)) (.l))))))))))) (.l))) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.l)) (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))))) (.l))) (.l)) (.l))) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.l))))) (.l)) (.l)))) (.n (.l) (.l))))))))) (.n (.l) (.l))))) (.n (.l) (.l))) (.l))) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l))))) (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.l))) (.l))) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.l))) (.l)) (.n (.l) (.l)))))) (.l))) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)) (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)))))) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))))) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.l))))) (.n (.l) (.n (.l) (.l)))) (.l))) (.l))) (.l))) (.n (.l) (.l)))))) (.l))) (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l))))) (.l)) (.l))) (.l)) (.l)) (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.l) (.l)))) (.l))) (.l)) (.l)))) (.l))) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.l) (.l)))) (.n (.l) (.n (.l) (.l)))))))))))) (.n (.l) (.l))) (.l)) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.l))) (.l)) (.l)) (.l)) (.l)) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.l)) (.l))) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l)))) (.l)))))) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)) (.l)))))) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l)))))) (.l))) (.l))) (.l)))) (.n (.l) (.n (.l) (.l)))) (.l)) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l)))) (.l)))) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l))))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.l))) (.l)))) (.l)) (.n (.l) (.l)))) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.n (.n (.l) (.n (.l) (.l))) (.l)))))) (.l)) (.l))))) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.l)))))))) (.l))) (.l)))) (.l)))) (.l)) (.l))))))) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_644 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.l))) (.l)) (.l))))) (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.n (.n (.l) (.l)) (.l)))) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.n (.l) (.l))) (.l))))) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.l))))) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))))) (.l)) (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l)))) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))))))) (.l))) (.l)) (.n (.l) (.n (.l) (.l))))) (.n (.l) (.n (.l) (.n (.l) (.l))))))) (.n (.n (.l) (.l)) (.n (.l) (.l))))) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)) (.l)))) (.l)))) (.n (.l) (.l))) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l))) (.n (.l) (.n (.l) (.l))))) (.l)) (.l)))) (.n (.l) (.l))))) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l)) (.l))))) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l))))))) (.l)))))) (.l)))))))) (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.l)) (.l)))) (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l))) (.l)))) (.l)) (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l))) (.n (.l) (.l))))) (.n (.l) (.n (.n (.l) (.l)) (.l))))) (.l)))) (.l)) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.n (.l) (.l))) (.l)))))) (.n (.l) (.l))) (.l))) (.n (.l) (.l))) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.n (.l) (.n (.l) (.l))) (.l)))) (.l))) (.l)) (.l)) (.l)) (.l)) (.n (.l) (.l))) (.l))) (.l)) (.l)) (.l))) (.l))) (.l))) (.l))) (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l)) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.l)))) (.n (.n (.l) (.l)) (.l))) (.l))) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l))) (.l)) (.l))))) (.l))) (.l)))))))) (.n (.l) (.l))) (.l))))) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l))) (.l)) (.l))))) (.l))) (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)))) (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)))) (.l))) (.n (.l) (.l)))) (.l))) (.l)))) (.n (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.l))) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l))) (.l))) (.l)) (.l)) (.l)) (.l)) (.l)))) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.l))) (.l)) (.l)) (.n (.l) (.l))) (.n (.l) (.l))))) (.l))) (.l)) (.n (.n (.l) (.l)) (.l))))) (.l)))) (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l))) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l))) (.n (.n (.l) (.l)) (.l))) (.l)) (.n (.n (.l) (.l)) (.l))))) (.l)) (.l))))))) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.l)))) (.l)))))))) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.l))) (.l)) (.n (.l) (.l))) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.l)) (.l)) (.n (.l) (.l)))) (.l))) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)))) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l)))))))))))) (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.l)) (.n (.l) (.l)))) (.l)) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))))) (.l)))) (.n (.l) (.l))))) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.l)) (.l)) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l))))))) (.l)))) (.l)))) (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)) (.l))) (.l))) (.l))) (.l)) (.l)))) (.l)) (.l)))) (.l)) (.l)) (.l)))) (.l))) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.l)))) (.l))) (.l)))) (.l)) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.l)))))) (.l))) (.l)))))) (.n (.l) (.l)))) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l)))) (.l)) (.l)))) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.l)) (.l))))) (.n (.l) (.l))) (.l)))) (.n (.l) (.n (.l) (.l)))) (.l)) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.cp56_660 : OMA.T := .n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.l) (.l)))) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l))) (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l))))) (.l)))) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l)))) (.l)) (.l)) (.l)) (.l)) (.l))) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.l)) (.l)) (.l)) (.l)))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.l)))) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.l)))) (.l)) (.l)) (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.l) (.l))) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.l)) (.l))) (.l))) (.n (.n (.l) (.l)) (.l))))))) (.n (.l) (.l))) (.l)) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.l))) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l)))))) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.l))))) (.l))))) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.l) (.l))) (.l)))) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.l)) (.l))) (.l)))) (.l)))) (.l))) (.n (.l) (.n (.l) (.l))))) (.l)))) (.n (.l) (.l))) (.l))) (.n (.l) (.l))))))) (.n (.n (.n (.l) (.l)) (.l)) (.l)))) (.l)) (.l)) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))))) (.n (.n (.l) (.l)) (.n (.l) (.l))))) (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.l))) (.l)) (.l)))) (.l)) (.n (.l) (.l))) (.l)) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l)))) (.n (.n (.n (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.n (.l) (.l))))) (.l)) (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.n (.l) (.n (.l) (.l))) (.l)))) (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.l)) (.l)) (.n (.l) (.l))) (.n (.l) (.l)))) (.l))) (.l)) (.l))) (.n (.l) (.l)))) (.l)) (.n (.n (.l) (.l)) (.l)))) (.l)) (.l)))) (.n (.l) (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l)))))))) (.l))))) (.n (.l) (.l))) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l)))) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.l))))) (.l)) (.n (.n (.l) (.l)) (.l))) (.l)))) (.l)) (.l)))) (.n (.n (.l) (.l)) (.l)))) (.l)) (.l)) (.n (.l) (.l)))) (.l))))))))) (.l)) (.l))) (.n (.l) (.l))) (.l))) (.n (.l) (.n (.l) (.n (.l) (.l))))))) (.l))) (.n (.n (.l) (.n (.l) (.l))) (.l))) (.l))) (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.n (.l) (.n (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.l) (.l)) (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)))) (.l)))) (.l)) (.l)))) (.n (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))) (.n (.l) (.l))))) (.l)) (.l)) (.l)))) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.n (.l) (.l)))))) (.n (.n (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.l)))) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.n (.n (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))))) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.l))))) (.n (.l) (.l)))) (.l)) (.n (.n (.l) (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.l) (.l)) (.l)))) (.l))))) (.n (.l) (.n (.l) (.l))))) (.n (.n (.l) (.l)) (.l))) (.l)) (.l))) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.n (.l) (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l)))))))))) (.n (.l) (.l))))) (.l)) (.l)) (.l)) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.l)) (.l)) (.n (.n (.n (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.l)) (.l)) (.n (.l) (.n (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.l) (.n (.l) (.n (.n (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l)))) (.n (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.l) (.l))))) (.n (.l) (.l))) (.l)))) (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))) (.l))) (.n (.l) (.n (.l) (.n (.l) (.l)))))))) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)))) (.l))) (.n (.l) (.l))) (.l)) (.n (.n (.l) (.l)) (.l))) (.n (.n (.n (.l) (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.l)))) (.n (.n (.l) (.l)) (.n (.l) (.n (.l) (.l))))) (.l)))))) (.n (.l) (.l))) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.n (.n (.n (.l) (.l)) (.n (.n (.n (.l) (.n (.n (.n (.l) (.n (.n (.l) (.n (.l) (.l))) (.n (.n (.l) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.l) (.l)))) (.n (.n (.n (.l) (.n (.l) (.l))) (.l)) (.n (.l) (.l)))))) (.l)) (.n (.n (.l) (.l)) (.n (.n (.l) (.l)) (.l))))) (.l)) (.l))) (.l)))))) (.l))) (.n (.l) (.l))) (.l))) (.l)))) (.l))) (.n (.l) (.n (.n (.n (.n (.n (.l) (.l)) (.n (.l) (.l))) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l)))) (.n (.n (.n (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.l)) (.n (.l) (.l))))))) (.n (.l) (.l))) (.n (.l) (.n (.l) (.n (.l) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.l)) (.l))) (.n (.l) (.l)))))))) (.n (.l) (.l)))))) (.l)))) (.l)) (.l)) (.n (.n (.l) (.l)) (.l))) (.l)) (.l))) (.l)) (.n (.l) (.n (.n (.l) (.n (.n (.l) (.n (.l) (.n (.l) (.l)))) (.n (.n (.l) (.n (.l) (.l))) (.l)))) (.l)))) (.n (.l) (.l)))))) (.n (.n (.l) (.l)) (.n (.l) (.l))))))) (.l))) (.n (.n (.n (.l) (.l)) (.l)) (.n (.l) (.l))))) (.l))) (.l))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_0_eq : OMA.rrF^[0] OMA.seed56 = OMA.cp56_0 := rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_0_4 :
    OMA.rrF^[4] OMA.cp56_0 = OMA.cp56_4 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_4_eq : OMA.rrF^[4] OMA.seed56 = OMA.cp56_4 := by
  change OMA.rrF^[4 + 0] OMA.seed56 = OMA.cp56_4
  rw [Function.iterate_add_apply, OMA.cp56_0_eq]
  exact OMA.cp56_step_0_4

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_4_36 :
    OMA.rrF^[32] OMA.cp56_4 = OMA.cp56_36 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_36_eq : OMA.rrF^[36] OMA.seed56 = OMA.cp56_36 := by
  change OMA.rrF^[32 + 4] OMA.seed56 = OMA.cp56_36
  rw [Function.iterate_add_apply, OMA.cp56_4_eq]
  exact OMA.cp56_step_4_36

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_36_68 :
    OMA.rrF^[32] OMA.cp56_36 = OMA.cp56_68 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_68_eq : OMA.rrF^[68] OMA.seed56 = OMA.cp56_68 := by
  change OMA.rrF^[32 + 36] OMA.seed56 = OMA.cp56_68
  rw [Function.iterate_add_apply, OMA.cp56_36_eq]
  exact OMA.cp56_step_36_68

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_68_100 :
    OMA.rrF^[32] OMA.cp56_68 = OMA.cp56_100 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_100_eq : OMA.rrF^[100] OMA.seed56 = OMA.cp56_100 := by
  change OMA.rrF^[32 + 68] OMA.seed56 = OMA.cp56_100
  rw [Function.iterate_add_apply, OMA.cp56_68_eq]
  exact OMA.cp56_step_68_100

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_100_132 :
    OMA.rrF^[32] OMA.cp56_100 = OMA.cp56_132 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_132_eq : OMA.rrF^[132] OMA.seed56 = OMA.cp56_132 := by
  change OMA.rrF^[32 + 100] OMA.seed56 = OMA.cp56_132
  rw [Function.iterate_add_apply, OMA.cp56_100_eq]
  exact OMA.cp56_step_100_132

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_132_164 :
    OMA.rrF^[32] OMA.cp56_132 = OMA.cp56_164 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_164_eq : OMA.rrF^[164] OMA.seed56 = OMA.cp56_164 := by
  change OMA.rrF^[32 + 132] OMA.seed56 = OMA.cp56_164
  rw [Function.iterate_add_apply, OMA.cp56_132_eq]
  exact OMA.cp56_step_132_164

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_164_196 :
    OMA.rrF^[32] OMA.cp56_164 = OMA.cp56_196 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_196_eq : OMA.rrF^[196] OMA.seed56 = OMA.cp56_196 := by
  change OMA.rrF^[32 + 164] OMA.seed56 = OMA.cp56_196
  rw [Function.iterate_add_apply, OMA.cp56_164_eq]
  exact OMA.cp56_step_164_196

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_196_228 :
    OMA.rrF^[32] OMA.cp56_196 = OMA.cp56_228 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_228_eq : OMA.rrF^[228] OMA.seed56 = OMA.cp56_228 := by
  change OMA.rrF^[32 + 196] OMA.seed56 = OMA.cp56_228
  rw [Function.iterate_add_apply, OMA.cp56_196_eq]
  exact OMA.cp56_step_196_228

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_228_260 :
    OMA.rrF^[32] OMA.cp56_228 = OMA.cp56_260 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_260_eq : OMA.rrF^[260] OMA.seed56 = OMA.cp56_260 := by
  change OMA.rrF^[32 + 228] OMA.seed56 = OMA.cp56_260
  rw [Function.iterate_add_apply, OMA.cp56_228_eq]
  exact OMA.cp56_step_228_260

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_260_292 :
    OMA.rrF^[32] OMA.cp56_260 = OMA.cp56_292 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_292_eq : OMA.rrF^[292] OMA.seed56 = OMA.cp56_292 := by
  change OMA.rrF^[32 + 260] OMA.seed56 = OMA.cp56_292
  rw [Function.iterate_add_apply, OMA.cp56_260_eq]
  exact OMA.cp56_step_260_292

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_292_324 :
    OMA.rrF^[32] OMA.cp56_292 = OMA.cp56_324 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_324_eq : OMA.rrF^[324] OMA.seed56 = OMA.cp56_324 := by
  change OMA.rrF^[32 + 292] OMA.seed56 = OMA.cp56_324
  rw [Function.iterate_add_apply, OMA.cp56_292_eq]
  exact OMA.cp56_step_292_324

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_324_356 :
    OMA.rrF^[32] OMA.cp56_324 = OMA.cp56_356 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_356_eq : OMA.rrF^[356] OMA.seed56 = OMA.cp56_356 := by
  change OMA.rrF^[32 + 324] OMA.seed56 = OMA.cp56_356
  rw [Function.iterate_add_apply, OMA.cp56_324_eq]
  exact OMA.cp56_step_324_356

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_356_388 :
    OMA.rrF^[32] OMA.cp56_356 = OMA.cp56_388 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_388_eq : OMA.rrF^[388] OMA.seed56 = OMA.cp56_388 := by
  change OMA.rrF^[32 + 356] OMA.seed56 = OMA.cp56_388
  rw [Function.iterate_add_apply, OMA.cp56_356_eq]
  exact OMA.cp56_step_356_388

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_388_420 :
    OMA.rrF^[32] OMA.cp56_388 = OMA.cp56_420 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_420_eq : OMA.rrF^[420] OMA.seed56 = OMA.cp56_420 := by
  change OMA.rrF^[32 + 388] OMA.seed56 = OMA.cp56_420
  rw [Function.iterate_add_apply, OMA.cp56_388_eq]
  exact OMA.cp56_step_388_420

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_420_452 :
    OMA.rrF^[32] OMA.cp56_420 = OMA.cp56_452 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_452_eq : OMA.rrF^[452] OMA.seed56 = OMA.cp56_452 := by
  change OMA.rrF^[32 + 420] OMA.seed56 = OMA.cp56_452
  rw [Function.iterate_add_apply, OMA.cp56_420_eq]
  exact OMA.cp56_step_420_452

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_452_484 :
    OMA.rrF^[32] OMA.cp56_452 = OMA.cp56_484 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_484_eq : OMA.rrF^[484] OMA.seed56 = OMA.cp56_484 := by
  change OMA.rrF^[32 + 452] OMA.seed56 = OMA.cp56_484
  rw [Function.iterate_add_apply, OMA.cp56_452_eq]
  exact OMA.cp56_step_452_484

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_484_516 :
    OMA.rrF^[32] OMA.cp56_484 = OMA.cp56_516 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_516_eq : OMA.rrF^[516] OMA.seed56 = OMA.cp56_516 := by
  change OMA.rrF^[32 + 484] OMA.seed56 = OMA.cp56_516
  rw [Function.iterate_add_apply, OMA.cp56_484_eq]
  exact OMA.cp56_step_484_516

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_516_548 :
    OMA.rrF^[32] OMA.cp56_516 = OMA.cp56_548 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_548_eq : OMA.rrF^[548] OMA.seed56 = OMA.cp56_548 := by
  change OMA.rrF^[32 + 516] OMA.seed56 = OMA.cp56_548
  rw [Function.iterate_add_apply, OMA.cp56_516_eq]
  exact OMA.cp56_step_516_548

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_548_580 :
    OMA.rrF^[32] OMA.cp56_548 = OMA.cp56_580 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_580_eq : OMA.rrF^[580] OMA.seed56 = OMA.cp56_580 := by
  change OMA.rrF^[32 + 548] OMA.seed56 = OMA.cp56_580
  rw [Function.iterate_add_apply, OMA.cp56_548_eq]
  exact OMA.cp56_step_548_580

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_580_612 :
    OMA.rrF^[32] OMA.cp56_580 = OMA.cp56_612 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_612_eq : OMA.rrF^[612] OMA.seed56 = OMA.cp56_612 := by
  change OMA.rrF^[32 + 580] OMA.seed56 = OMA.cp56_612
  rw [Function.iterate_add_apply, OMA.cp56_580_eq]
  exact OMA.cp56_step_580_612

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_612_644 :
    OMA.rrF^[32] OMA.cp56_612 = OMA.cp56_644 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_644_eq : OMA.rrF^[644] OMA.seed56 = OMA.cp56_644 := by
  change OMA.rrF^[32 + 612] OMA.seed56 = OMA.cp56_644
  rw [Function.iterate_add_apply, OMA.cp56_612_eq]
  exact OMA.cp56_step_612_644

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_step_644_660 :
    OMA.rrF^[16] OMA.cp56_644 = OMA.cp56_660 := by
  apply OMA.eq_of_treeEq56
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_660_eq : OMA.rrF^[660] OMA.seed56 = OMA.cp56_660 := by
  change OMA.rrF^[16 + 644] OMA.seed56 = OMA.cp56_660
  rw [Function.iterate_add_apply, OMA.cp56_644_eq]
  exact OMA.cp56_step_644_660

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.cp56_base_ok : OMA.isT2 OMA.cp56_660 165 = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.base_T2 : OMA.isT2 (OMA.rrF^[660] OMA.seed56) 165 = true := by
  rw [OMA.cp56_660_eq]
  exact OMA.cp56_base_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_0 : List Bool := [false, false, false, false, true, false, false, true]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_0_ok :
    OMA.chk OMA.tbl56_chunk_0 OMA.cp56_4 1 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_1 : List Bool := [true, false, false, false, true, false, true, true]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_1_ok :
    OMA.chk OMA.tbl56_chunk_1 OMA.cp56_36 9 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_2 : List Bool := [false, false, false, true, true, false, false, false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_2_ok :
    OMA.chk OMA.tbl56_chunk_2 OMA.cp56_68 17 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_3 : List Bool := [true, false, false, false, true, false, false, false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_3_ok :
    OMA.chk OMA.tbl56_chunk_3 OMA.cp56_100 25 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_4 : List Bool := [true, false, false, false, false, false, false, true]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_4_ok :
    OMA.chk OMA.tbl56_chunk_4 OMA.cp56_132 33 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_5 : List Bool := [true, false, false, false, false, false, false, true]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_5_ok :
    OMA.chk OMA.tbl56_chunk_5 OMA.cp56_164 41 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_6 : List Bool := [true, false, false, false, false, false, true, true]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_6_ok :
    OMA.chk OMA.tbl56_chunk_6 OMA.cp56_196 49 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_7 : List Bool := [false, false, false, false, true, false, false, false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_7_ok :
    OMA.chk OMA.tbl56_chunk_7 OMA.cp56_228 57 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_8 : List Bool := [false, false, false, false, false, false, false, true]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_8_ok :
    OMA.chk OMA.tbl56_chunk_8 OMA.cp56_260 65 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_9 : List Bool := [false, false, false, false, false, false, true, false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_9_ok :
    OMA.chk OMA.tbl56_chunk_9 OMA.cp56_292 73 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_10 : List Bool := [false, true, true, true, false, false, false, false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_10_ok :
    OMA.chk OMA.tbl56_chunk_10 OMA.cp56_324 81 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_11 : List Bool := [false, true, false, true, true, false, false, false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_11_ok :
    OMA.chk OMA.tbl56_chunk_11 OMA.cp56_356 89 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_12 : List Bool := [false, false, false, false, true, true, false, false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_12_ok :
    OMA.chk OMA.tbl56_chunk_12 OMA.cp56_388 97 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_13 : List Bool := [false, true, false, false, true, false, false, false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_13_ok :
    OMA.chk OMA.tbl56_chunk_13 OMA.cp56_420 105 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_14 : List Bool := [true, false, false, true, true, true, false, false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_14_ok :
    OMA.chk OMA.tbl56_chunk_14 OMA.cp56_452 113 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_15 : List Bool := [false, true, true, false, false, true, false, false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_15_ok :
    OMA.chk OMA.tbl56_chunk_15 OMA.cp56_484 121 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_16 : List Bool := [false, false, false, false, true, true, false, false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_16_ok :
    OMA.chk OMA.tbl56_chunk_16 OMA.cp56_516 129 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_17 : List Bool := [false, false, false, true, true, true, true, false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_17_ok :
    OMA.chk OMA.tbl56_chunk_17 OMA.cp56_548 137 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_18 : List Bool := [false, false, false, false, false, true, false, false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_18_ok :
    OMA.chk OMA.tbl56_chunk_18 OMA.cp56_580 145 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_19 : List Bool := [false, false, true, false, false, false, false, false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_19_ok :
    OMA.chk OMA.tbl56_chunk_19 OMA.cp56_612 153 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_chunk_20 : List Bool := [false, false, false, false]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_chunk_20_ok :
    OMA.chk OMA.tbl56_chunk_20 OMA.cp56_644 161 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_21 : List Bool := []

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_21_ok :
    OMA.chk OMA.tbl56_tail_21 OMA.cp56_660 165 = true := rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_20 : List Bool :=
  OMA.tbl56_chunk_20 ++ OMA.tbl56_tail_21

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_20_ok :
    OMA.chk OMA.tbl56_tail_20 OMA.cp56_644 161 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_20_ok
  change OMA.chk OMA.tbl56_tail_21 (OMA.rrF^[16] OMA.cp56_644) 165 = true
  rw [OMA.cp56_step_644_660]
  exact OMA.tbl56_tail_21_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_19 : List Bool :=
  OMA.tbl56_chunk_19 ++ OMA.tbl56_tail_20

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_19_ok :
    OMA.chk OMA.tbl56_tail_19 OMA.cp56_612 153 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_19_ok
  change OMA.chk OMA.tbl56_tail_20 (OMA.rrF^[32] OMA.cp56_612) 161 = true
  rw [OMA.cp56_step_612_644]
  exact OMA.tbl56_tail_20_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_18 : List Bool :=
  OMA.tbl56_chunk_18 ++ OMA.tbl56_tail_19

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_18_ok :
    OMA.chk OMA.tbl56_tail_18 OMA.cp56_580 145 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_18_ok
  change OMA.chk OMA.tbl56_tail_19 (OMA.rrF^[32] OMA.cp56_580) 153 = true
  rw [OMA.cp56_step_580_612]
  exact OMA.tbl56_tail_19_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_17 : List Bool :=
  OMA.tbl56_chunk_17 ++ OMA.tbl56_tail_18

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_17_ok :
    OMA.chk OMA.tbl56_tail_17 OMA.cp56_548 137 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_17_ok
  change OMA.chk OMA.tbl56_tail_18 (OMA.rrF^[32] OMA.cp56_548) 145 = true
  rw [OMA.cp56_step_548_580]
  exact OMA.tbl56_tail_18_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_16 : List Bool :=
  OMA.tbl56_chunk_16 ++ OMA.tbl56_tail_17

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_16_ok :
    OMA.chk OMA.tbl56_tail_16 OMA.cp56_516 129 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_16_ok
  change OMA.chk OMA.tbl56_tail_17 (OMA.rrF^[32] OMA.cp56_516) 137 = true
  rw [OMA.cp56_step_516_548]
  exact OMA.tbl56_tail_17_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_15 : List Bool :=
  OMA.tbl56_chunk_15 ++ OMA.tbl56_tail_16

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_15_ok :
    OMA.chk OMA.tbl56_tail_15 OMA.cp56_484 121 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_15_ok
  change OMA.chk OMA.tbl56_tail_16 (OMA.rrF^[32] OMA.cp56_484) 129 = true
  rw [OMA.cp56_step_484_516]
  exact OMA.tbl56_tail_16_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_14 : List Bool :=
  OMA.tbl56_chunk_14 ++ OMA.tbl56_tail_15

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_14_ok :
    OMA.chk OMA.tbl56_tail_14 OMA.cp56_452 113 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_14_ok
  change OMA.chk OMA.tbl56_tail_15 (OMA.rrF^[32] OMA.cp56_452) 121 = true
  rw [OMA.cp56_step_452_484]
  exact OMA.tbl56_tail_15_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_13 : List Bool :=
  OMA.tbl56_chunk_13 ++ OMA.tbl56_tail_14

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_13_ok :
    OMA.chk OMA.tbl56_tail_13 OMA.cp56_420 105 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_13_ok
  change OMA.chk OMA.tbl56_tail_14 (OMA.rrF^[32] OMA.cp56_420) 113 = true
  rw [OMA.cp56_step_420_452]
  exact OMA.tbl56_tail_14_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_12 : List Bool :=
  OMA.tbl56_chunk_12 ++ OMA.tbl56_tail_13

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_12_ok :
    OMA.chk OMA.tbl56_tail_12 OMA.cp56_388 97 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_12_ok
  change OMA.chk OMA.tbl56_tail_13 (OMA.rrF^[32] OMA.cp56_388) 105 = true
  rw [OMA.cp56_step_388_420]
  exact OMA.tbl56_tail_13_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_11 : List Bool :=
  OMA.tbl56_chunk_11 ++ OMA.tbl56_tail_12

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_11_ok :
    OMA.chk OMA.tbl56_tail_11 OMA.cp56_356 89 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_11_ok
  change OMA.chk OMA.tbl56_tail_12 (OMA.rrF^[32] OMA.cp56_356) 97 = true
  rw [OMA.cp56_step_356_388]
  exact OMA.tbl56_tail_12_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_10 : List Bool :=
  OMA.tbl56_chunk_10 ++ OMA.tbl56_tail_11

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_10_ok :
    OMA.chk OMA.tbl56_tail_10 OMA.cp56_324 81 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_10_ok
  change OMA.chk OMA.tbl56_tail_11 (OMA.rrF^[32] OMA.cp56_324) 89 = true
  rw [OMA.cp56_step_324_356]
  exact OMA.tbl56_tail_11_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_9 : List Bool :=
  OMA.tbl56_chunk_9 ++ OMA.tbl56_tail_10

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_9_ok :
    OMA.chk OMA.tbl56_tail_9 OMA.cp56_292 73 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_9_ok
  change OMA.chk OMA.tbl56_tail_10 (OMA.rrF^[32] OMA.cp56_292) 81 = true
  rw [OMA.cp56_step_292_324]
  exact OMA.tbl56_tail_10_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_8 : List Bool :=
  OMA.tbl56_chunk_8 ++ OMA.tbl56_tail_9

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_8_ok :
    OMA.chk OMA.tbl56_tail_8 OMA.cp56_260 65 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_8_ok
  change OMA.chk OMA.tbl56_tail_9 (OMA.rrF^[32] OMA.cp56_260) 73 = true
  rw [OMA.cp56_step_260_292]
  exact OMA.tbl56_tail_9_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_7 : List Bool :=
  OMA.tbl56_chunk_7 ++ OMA.tbl56_tail_8

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_7_ok :
    OMA.chk OMA.tbl56_tail_7 OMA.cp56_228 57 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_7_ok
  change OMA.chk OMA.tbl56_tail_8 (OMA.rrF^[32] OMA.cp56_228) 65 = true
  rw [OMA.cp56_step_228_260]
  exact OMA.tbl56_tail_8_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_6 : List Bool :=
  OMA.tbl56_chunk_6 ++ OMA.tbl56_tail_7

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_6_ok :
    OMA.chk OMA.tbl56_tail_6 OMA.cp56_196 49 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_6_ok
  change OMA.chk OMA.tbl56_tail_7 (OMA.rrF^[32] OMA.cp56_196) 57 = true
  rw [OMA.cp56_step_196_228]
  exact OMA.tbl56_tail_7_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_5 : List Bool :=
  OMA.tbl56_chunk_5 ++ OMA.tbl56_tail_6

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_5_ok :
    OMA.chk OMA.tbl56_tail_5 OMA.cp56_164 41 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_5_ok
  change OMA.chk OMA.tbl56_tail_6 (OMA.rrF^[32] OMA.cp56_164) 49 = true
  rw [OMA.cp56_step_164_196]
  exact OMA.tbl56_tail_6_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_4 : List Bool :=
  OMA.tbl56_chunk_4 ++ OMA.tbl56_tail_5

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_4_ok :
    OMA.chk OMA.tbl56_tail_4 OMA.cp56_132 33 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_4_ok
  change OMA.chk OMA.tbl56_tail_5 (OMA.rrF^[32] OMA.cp56_132) 41 = true
  rw [OMA.cp56_step_132_164]
  exact OMA.tbl56_tail_5_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_3 : List Bool :=
  OMA.tbl56_chunk_3 ++ OMA.tbl56_tail_4

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_3_ok :
    OMA.chk OMA.tbl56_tail_3 OMA.cp56_100 25 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_3_ok
  change OMA.chk OMA.tbl56_tail_4 (OMA.rrF^[32] OMA.cp56_100) 33 = true
  rw [OMA.cp56_step_100_132]
  exact OMA.tbl56_tail_4_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_2 : List Bool :=
  OMA.tbl56_chunk_2 ++ OMA.tbl56_tail_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_2_ok :
    OMA.chk OMA.tbl56_tail_2 OMA.cp56_68 17 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_2_ok
  change OMA.chk OMA.tbl56_tail_3 (OMA.rrF^[32] OMA.cp56_68) 25 = true
  rw [OMA.cp56_step_68_100]
  exact OMA.tbl56_tail_3_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_1 : List Bool :=
  OMA.tbl56_chunk_1 ++ OMA.tbl56_tail_2

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_1_ok :
    OMA.chk OMA.tbl56_tail_1 OMA.cp56_36 9 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_1_ok
  change OMA.chk OMA.tbl56_tail_2 (OMA.rrF^[32] OMA.cp56_36) 17 = true
  rw [OMA.cp56_step_36_68]
  exact OMA.tbl56_tail_2_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
def OMA.tbl56_tail_0 : List Bool :=
  OMA.tbl56_chunk_0 ++ OMA.tbl56_tail_1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_tail_0_ok :
    OMA.chk OMA.tbl56_tail_0 OMA.cp56_4 1 = true := by
  apply OMA.chk_append_true _ _ _ _ OMA.tbl56_chunk_0_ok
  change OMA.chk OMA.tbl56_tail_1 (OMA.rrF^[32] OMA.cp56_4) 9 = true
  rw [OMA.cp56_step_4_36]
  exact OMA.tbl56_tail_1_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.tbl56_ok : OMA.chk OMA.tbl56 (OMA.rrF^[4] OMA.seed56) 1 = true := by
  rw [OMA.cp56_4_eq]
  change OMA.chk OMA.tbl56_tail_0 OMA.cp56_4 1 = true
  exact OMA.tbl56_tail_0_ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem OMA.iter4 (f : OMA.T → OMA.T) (x : OMA.T) : f^[4] x = f (f (f (f x))) := rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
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

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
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
    simpa only [e2, e1] using h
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
    simpa only [e] using hb

