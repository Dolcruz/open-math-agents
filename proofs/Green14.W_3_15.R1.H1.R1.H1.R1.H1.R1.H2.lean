import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1

/-!
This closes an existing restricted leaf using @xor2k's accepted verifier and
finite certificate from PR #61848:
https://github.com/lefttosolve2/open-math-agents/pull/61848

The shared certificate proves the stronger coloring assertion before the
91/93/95 case split. The new `forces` bridge exposes that assertion directly.
The verifier is preserved. The same search branches are divided into 1,341
checks of at most 128 initial lanes, retaining all 94,397 original collected
cases. Every check is verified with `decide +kernel`; compact path codes
reconstruct each initial state by definitional reduction. The unused Fin 217
extension bridge is omitted. The leaf-specific assumption is unnecessary.
-/

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H1.R1.H1`

We prove that no 2-coloring of `{0, ..., 216}` avoiding red 3-term arithmetic progressions
and blue 15-term arithmetic progressions can satisfy `r 108 = true`, `r 120 = true`,
and `r i = false` for `108 < i < 120`, unless some red 2-term arithmetic progression
completes a red 3-term arithmetic progression at `217`.

Verification uses 512-bit-lane SIMD unit propagation (`step` / `advance`) with 3 stages
of bit-parallel `2`-AP auto-splitting (`splitLanes`) on collected subtrees, checked by
`decide +kernel`.
-/

namespace OMA.W315RestrictedCertificates

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

private lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

private lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
private def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

private lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

private lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))

private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx

private def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false

private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb

private lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this

private def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true

private lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))

private lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)

private lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]

private lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)

private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

private lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct

private def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)

private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))

private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))

private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h

private def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)

private def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)

private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)

private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩

private lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz

private def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

private lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩

private lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩

private def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]

private lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

private lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


private def rootR : Nat := 0x2000000000000000000000001001000000000000000000000000000
private def rootB : Nat := 0xffe000000000000000000000000000

private lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 108 ∨ x.val = 120 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → 108 < x.val ∧ x.val < 120 := by
  dsimp only [Bit]
  decide +kernel

private def state : Nat → Nat → Nat × Nat
  | 0, _ => (rootR, rootB)
  | n + 1, c =>
    let s := state n (c >>> 9)
    let p := (c >>> 1) &&& 255
    let bit := 1 <<< p
    if c &&& 1 == 1 then (s.1 ||| bit, s.2) else (s.1, s.2 ||| bit)

private abbrev CS : Nat × Nat → Prop := ClosedState 218

set_option maxHeartbeats 0 in
private theorem c0 : CS (state 5 0xf389c5e3ad7) :=
chk 6 4 2 3 5 11 0x7cce52d2cede5a969205757f8baadea54958e57d2c14a8923cada59562acad5796a56480d2d173f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1 : CS (state 6 0x1e7138bc75acd1) :=
chk 6 4 2 3 5 12 0xb37e94a7cd2d374c56ea30892f56e5696a59a4a172b54953153aec7ca7e6695a2cc4c91a44a72ab067359329325ca329d4a2b466bf64ac7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c2 : CS (state 6 0x1e7138bc75acd0) :=
chk 7 4 2 3 5 13 0xaf1322968b28d454854a2254f9b8a79fd56c701214ba96b3319fa829badc18e5b9776952a62a72ae98a8652e6e2a256b1e7e0569433f55eeb31515375bacc95a862b2a7a94c32de6e97852d455296b39145a5cdd2f8c842eb2aecfe623dca330caf166c714a44aee4ab9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c3 : CS (state 6 0x1e7138bc724ad5) :=
chk 6 3 2 4 5 12 0x1315045254156be4538a522c897bb0cbb13a296a3dbd4315da3cfca763bec29ead94f454c56152541638a5a3c8729ca5abd7608ba0b167f07 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c4 : CS (state 7 0x3ce27178e495a929) :=
chk 6 3 2 4 5 9 0x2d697d14628a79f4cd5d92f30c83b368b6f29e2baa1be4b15693953c3e5ae61966af4e99b4b05bd3e96f7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c5 : CS (state 8 0x79c4e2f1c92b525141) :=
chk 7 3 2 4 5 16 0x166b50ad5b97215b5153aec5d94e2dcbb2ceb74f0a315b44a46bea0e59a752d62854aecc528ea8adcb95699aaf2c27d862966b735ea21af5147cc52ccfb57d5e30eb652c1f58a56abc5699ab75dcfc2d4b3b0a9e296559f6b3a8c9c4ada2549124a9622dd270894c9565b9625cd455a1a25cd455b53d9a3e58ac71561865ba24b307f21ca72dd3af94ad8af7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c6 : CS (state 8 0x79c4e2f1c92b525140) :=
chk 7 3 2 4 5 14 0x1ae2bc8f5c8b7a9ea18919fb1cb70fe5baed5a5aac493a969fb0c8396645df4272a4abac52dd5e1394eaba56a56c57b829cafb0d1d459387d88b2ac77346bec30c5a3adc2beae93d8a7d8b756abe7e3454f1faadabac5058696add1cab9fa62ad638fd2bc9887723e7e57ab576f9292b4ac22ed61514a349df32f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c7 : CS (state 7 0x3ce27178e4925ad7) :=
chk 5 4 3 2 5 11 0x18697a9541055aee8d2c52f52b3441d5931caf5052948e969395956d1147e7ec5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c8 : CS (state 8 0x79c4e2f1c924b5acd1) :=
chk 6 4 3 2 5 10 0x949464392ef70a7926c594a7e2b54f316821ae5ec7095315296397abb0bd33682948a0a34bd5658a234972ad4ab7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c9 : CS (state 10 0x1e7138bc72492d6b3418ab7) :=
chk 5 4 3 2 5 9 0x2bf1120eb5e2451ab6988ad4c57655917411065d93f45a6ec3119948a528481ac97a28e830b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c10 : CS (state 10 0x1e7138bc72492d6b3418ab6) :=
chk 7 4 3 2 5 17 0x9ca9417c3fdbd4a7f9499fa0e91852d253fad95b98b544c6fabd19152a7e55a6211e83a7e9595aa585d645e9569fab311166458569f57a498fd2b5574126f2f0a5ab6559467f7b87f42c23e9e44d6ca791e95916b357a0ec30d616db7cfc0fefb3ed6d23638894fd5e15e893fd1e15e7d59888d45590fb5b4e421e976d83859d6e32565575455b57e62bb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c11 : CS (state 9 0xf389c5e392496b59a0c4) :=
chk 6 4 3 2 5 13 0x176d5ced25310a4d8559858bb2f632af8bd5b931a8acc14a8cab5492858e4c59a0bb4bd2e5289fa46c798ab5195e89fa9ea0a462b69f9227fa46a1a4a6253e32c76a8aca8586fb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c12 : CS (state 7 0x3ce27178e49258fd) :=
chk 7 4 3 2 5 14 0x91a4e9fb142ee4631cc32ec8b5cadb451410af4fdab5d05654b6957d16024fd6d0f928d5e9f93a45d3c27f47b6a249795e55cad8a2bb594457268ce488a8aa58316a311292d551656162af93851697119ba5f19 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c13 : CS (state 7 0x3ce27178e49258fc) :=
chk 7 4 3 2 5 13 0x83c04bd25230e564488d8397a24e53df632c5112838c5958952c632939194c53f5eacc3154f48d313de52908af2c28b8c8a7a2d073fd2329caf5dab49896e224914ad07808f71aaa0c84992c42de93294455a1397ccc47ca4652a56989238395b294458a16e5597659cc52116f2ccb72aea32901fdf2a52f566f76894144572cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c14 : CS (state 6 0x1e7138b4ad8f2f) :=
chk 6 3 2 3 5 14 0x125454779b3792e6894f7b4dc68868bf4bd4767e5b1ae172caac345123a098a5ea3b51566cea794157515495515651d9fa2c3f4d52f51d3790b4747f29d2e9bb0c4951d456f6cb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c15 : CS (state 7 0x3ce271695b1e5cff) :=
chk 6 3 2 3 5 12 0x53ab6499111c6969f992fd0cb2b68a98a7ea5c74bd9427ec144c59656a7ed527e9dad6aaaa232e9f2d0d14a5114b5565154ec5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c16 : CS (state 8 0x79c4e2d2b63cb9fd4f) :=
chk 6 3 2 3 5 10 0x14b0de2ccc33f9592023fc8d11c189dab2b3326b73f27e6488e9bcab52a5223b7732559504c559bdc80a2b2724ea2a2b47 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c17 : CS (state 9 0xf389c5a56c7973fa9d3f) :=
chk 7 3 2 3 5 14 0x2957745c746a95a5498a5caa3593064caa323247472ab1120a1fa95156cd35496a3a25a955e9566aab6024b5056b83ea5ab32b49baf4ab4458a4749898aaaaf5734120a7e8939527eb5cb9a098a2d2c56aa3b250fd4151d6b8fd474a3a4a6f5cb0c514c5a0885d64566f74151d23829419285755925eeaa515b454963ad1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c18 : CS (state 9 0xf389c5a56c7973fa9d3e) :=
chk 5 3 2 3 5 12 0x5168ef712da8c9c1bd234ec2964a94a334755d7f7ba9622b472cd41938c35060eaf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c19 : CS (state 6 0x1e7138b4ad8cf7) :=
chk 6 3 3 2 6 13 0x252cd1195cc742ae7f2525a504a592b149ea3a9689e98a8ea4af925cab52c64acd5e283254b44cc74c92da56a3af9a791d545fecb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c20 : CS (state 7 0x3ce271695b19ed27) :=
chk 7 3 3 2 6 13 0x2173f57ccb20e1ed0b1bc975989e9fa82a2a3164a7b53820b69a5854a3c956a8ad6493216d2eb341c59a4a4a895acc5596af186a89592826698a3e4934855e68aa35f20b3f9e85055f5f283512be7ca7f4792892be4ac987058a82cc972bebe9fd065ad7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c21 : CS (state 8 0x79c4e2d2b633da4d1b) :=
chk 5 3 3 2 6 11 0x1fc7e5497a57a9c22c53957477f9665dcc18abadd042a55661966a8d1d599fa6e22d3730e5ed7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c22 : CS (state 8 0x79c4e2d2b633da4d1a) :=
chk 7 3 3 2 6 14 0x17b0ed2d4f4bda8ec304b9ed4e5a956d753c4ba8e285a25798a17a4554551d6668a5cc52be0e24a5b1ec46aba8b2d41fa96d047b2d59252962b31a2578a94548d112234be7fa4c8aa7a7ed1d16ab11e2f91a9b8fe1ec2cdfa5a952434bb0daf3f07cd1c8aa7b1d1053f68f412a3596b853b2c4f451d5f62a3b257cb5d4f0a3bfd96acc1d5f4b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c23 : CS (state 7 0x3ce2716953457af7) :=
chk 5 3 3 2 6 9 0x2832d484971413e67a4fcc525ca59681f858a590adca7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c24 : CS (state 8 0x79c4e2d2a68af5eca7) :=
chk 6 3 3 2 6 11 0x14b1ecbb155371462f731618ff5da6e791234c61e26d768b14a3cc844761e51a74215727ca729794a8e8a8c753d98c6ca5a3727 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c25 : CS (state 8 0x79c4e2d2a68af5eca6) :=
chk 7 3 3 2 6 13 0x8ea7a4be0b0f41d274b4569327f9058388196aec4b5215192da78244a59da172d14b059f850d314dd173f24690a62bb7f8ab091558554da5a4baec96a62a2a8e3e156599fc2ad6641a5c264979b96690a2c2ac8b8ea949f92145a6e1e244a521696a8c51a5e4e4fc22c93a0acc82be5212951d4b636b7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c26 : CS (state 8 0x79c4e2d2a68af23ac7) :=
chk 7 3 2 2 6 15 0x1f29fd149da5a9b93b97a82265859fc1451939488a2d0ca34c53250b343fd562872327eb3a2ab41fd0f5992e2969b966979fc202a8d2c979fa5e6b45835cfd2f116ff4994e27290aaea5bfcd19673f43d562332f51830cb71bd162735d598b3132469bd262347755d573f85a94335512961e272a52b45595a5492659d4ab39f9455465f25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c27 : CS (state 9 0xf389c5a54d15e4758cd7) :=
chk 6 3 2 2 6 14 0x3150cb630cb32d6b69d84687f0ff6fa5a7ac30a53f9265691a1fd6a2ce7a4f66eb72ad173f13b3d956a5a8c55dfe296b32ac3f916b79fa5f1b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c28 : CS (state 9 0xf389c5a54d15e4758cd6) :=
chk 7 3 2 2 6 16 0x17b61d3728a8faecb513a618cd829665a94b0f049af68b56e7e1376727ea14c576285318d841532548a95a95a4b9259894220c8b528a525d667f08a9088e50a624baee1e20a5a94a9b1acab1965ed363b9570f0ee1c51a5155a5a92ebb27298a7aa38fadca89162a9233e47122d3782a36243234950f46cf9569664e84dadcb35a91b172a191b0f4dc46c9b1668b87add4aa7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c29 : CS (state 9 0xf389c5a54d15e4725b2f) :=
chk 5 3 2 4 6 9 0x31ca0cfc54b0c292a325dae25c7f2a53b0ada4ca5655658ea5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c30 : CS (state 9 0xf389c5a54d15e4725b2e) :=
chk 7 3 2 4 6 13 0xc728eee4ba9431c9752c1d2714b2ee92505ee237059ba4f5f1569194a31d4149d6e7b87f3dd23aed3c639865b84925c2cd762770b25c8d5656f072c2316b246a4658676c70acab64bb0d4a12f595596ed782866a4a59a0a62b1cf724625cc3b2ab6d720a5995a26d8ab7a0cfc2ad415992e4a4629224b95b412344d9573f0930b5b8f7415964fd771f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c31 : CS (state 10 0x1e7138b4a9a2bc8e4b20b1b) :=
chk 5 4 3 4 6 12 0x55d6cb315652cfc19a5492741929259d91a94a6e2cd3f9eadc59986469377c94aa7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c32 : CS (state 10 0x1e7138b4a9a2bc8e4b20b1a) :=
chk 7 4 3 4 6 13 0x2bb3f28c5756f372ba9f93761cbc2ee7e1773f29d51879ae21eb72ac51d595b9af3f8f829dfec397cf45984396741558ab5292f618991168d2cccd5b91f2ecb31767fdb68a43cff53d5110f53ebb85a5a7b2904caecc32961e14a45c3d6e8395f6b8ab2947f30c5dade7e3f4c3051acd9a5492b4114b2f63c9433682133414953da88fd03fa8ecda5c94a5cf54525e7f27 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c33 : CS (state 10 0x1e7138b4a9a2bc8e4b208fd) :=
chk 7 4 3 4 6 12 0x28f452da3aa8b394f4a5a1e9397743c2fb5e7f251455767228b759896591a4e8d844d15399fa34929255156647c955d865c3c62a8a92b1d2735d5627f3146d256190f49d4f23545050c3d2762a8a31444d149b9fcc428c9b62c7d1b27e8fc956ef9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c34 : CS (state 11 0x3ce271695345791c96411f925) :=
chk 7 4 3 4 6 14 0x10f26cd73342dc9918ea5a7853b0c872ec2a6826193252b1c2d4ad33531aeab6b7879ae31cbb18f0f5260e2dca529ea1bde3e0c34f54f0f97ca42ce8752819502875a8b750c51d415b91f5d848adca52ad8f3f11f5bc6d275685d24cab0b77b8499f94e93ab67a29452b0d3af9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c35 : CS (state 11 0x3ce271695345791c96411f924) :=
chk 7 4 3 4 6 11 0xff9fc84f74c47b9375b9565da7e97be44b96e25cb77fa5e8fa96938b3524b747d317bca411a9d22e4259a6248d434c4b394a7e30cbb2acd71755155122d3f42adc12e8561976559ae2156f297c82cebb2913a6ba4e3dc56c9c2856e55c3d1f4be62f94fd8b3d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c36 : CS (state 8 0x79c4e2d2a684864b3b) :=
chk 5 3 3 2 5 7 0x51c2b5528cb5cb7056be5965296ef70b79f9ee6aa32c7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c37 : CS (state 8 0x79c4e2d2a684864b3a) :=
chk 7 3 3 2 5 16 0x15af965d7def431534b0cda2c9c52cab2ed6e6394b938b916e5595ed72eebf3f196444b7594f95682b56264883acdab653e67a0f96596e5cbdcb2c3c6bd2eba1ae659764598f113130766d1c2ec9ea4ecb20ed75a95f27a7d6a87d07f3d90e4a9f24cabc9b1aa4c89957aec1530720adca4b5c5b61e9fb1d5a15f2726cb735d9a16e2eab42eb3431c8b26d9a0bb0f56ac57341 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c38 : CS (state 8 0x79c4e2d2a68486491d) :=
chk 7 5 3 4 5 15 0x5153b05dd2d4553bfd3f17b56e7ea1a1657d43538bd14ea5a624fd3950497bdbfd370a7599263b8294a6472ccc345c3d6e14e8b3fca95d8f729cb52cd5eb9057c5531a5a6e4dc2b62b312e4141cbdd54baf8af276ae9bcf61e4c4b37bb2c4dd5a3fe623dc56cde029f93f42d72c70894fd4a2256aa095a236ff186a0ab73f2bd6e4fcafa1852dfe9f95a57ade7ad7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c39 : CS (state 9 0xf389c5a54d090c92392d) :=
chk 6 5 3 4 5 10 0x2851659b1c6ad0442e7eafb0c574c35ec0488a82a197a7fa6e8fbec5ba0e4ba6e8f95f4c52347daacb14aaa96ed7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c40 : CS (state 10 0x1e7138b4a9a1219247258d5) :=
chk 7 5 3 4 5 13 0x57c83c053f30ca108b2a5418388b2eca9989f221f752625594ef713691abc9895f431234dd1719107a0c9e7a2330f47d278ab2c2333d87a3e5064e8d84f61ecb4fc5aa9250c9b9ea7ea0c1c1dd324a90e465872757acc80a7e22d414fd5a282ad14e2bc6f22d5a7fa62cb24ea1a7f01a2a32c7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c41 : CS (state 11 0x3ce27169534243248e4b1a8cd) :=
chk 7 5 3 4 5 11 0xc32650ab72544cb5c41d2a30d662ac9b235f2af20e20e1d8ff49add434de968b0b55bc6c2ed117dcfc156af4aa624c4c747cb75984ad86021f7273fd0720e9f90745c2c5d9ec9fac541568bd2dcb15057345 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c42 : CS (state 12 0x79c4e2d2a68486491c96351993f) :=
chk 5 5 3 4 5 12 0x46b24bd1fe584c28b3d14ba91ab489639ae9ebec172bd234a1839ae9eb0c5c86198eb95e91b41 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c43 : CS (state 12 0x79c4e2d2a68486491c96351993e) :=
chk 7 5 3 4 5 15 0x5d8c965cec2cb4b45d1c65ca4162b95555a9ed04524a0cf519099578994c6ca1f5315051a5896ead6582dd5b415cc3c55e8ea5a529e8afcf68307083d154356a625b45cc3c5ea1f199d83fe92ada0b1c52a762b652a0a7ad72761970fa3857cf6831f0ad2f4fe4b8a51f6a1a8214a556d6c92df1a7cab456966bd1413e4bd59cf55f27 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c44 : CS (state 9 0xf389c5a54d0904fdaeb3) :=
chk 7 4 2 2 5 14 0x15a5bc75054f53b0c99da464ed23177afa8e8b2dcab8295156d3b2ae221f455a4663ab53d8ec945488d9f64e122c97e8a38fe40a2d6f4108b2be4a98a7a3f51d2bd8e9920e15a839ee4a8aa3a9e8feb507d52a5a15f1fe0aa3a94b5b08b70d688bf4b51fe7a83912c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c45 : CS (state 10 0x1e7138b4a9a1209fb5d64b5) :=
chk 3 4 2 2 5 4 0x495112b51d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c46 : CS (state 11 0x3ce271695342413f6bac968c3) :=
chk 6 4 2 2 5 12 0x13d1417ecc445a8255c949392e44c549e96f1d11a52c8f25d375292555b1c3b83ec944590e92ae4977e822d72658a9426288b839151fd12a9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c47 : CS (state 11 0x3ce271695342413f6bac968c2) :=
chk 7 4 2 2 5 13 0x13d64c94992f692a3a8b0936499afb1924c92e7d92547516ab25e8e845a94b6919f64187da4a8b5c85cd04a5a77253ed1d588c92832d0f913341b6a23254bc9bc755a1fefd3147dcb4a0c9d231413b95b2547556c72220c596a6297bec44d05fa3e4c922cad1f4b18a89313a50a46af2ae4a0a53bae4892b63aa915e47516495150fd23b2545ae552b7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c48 : CS (state 10 0x1e7138b4a9a1209fb598f1d) :=
chk 6 4 2 2 6 11 0x6aa255d2949b8b34dd328588348d371ad6e2454f5593752ab452cbb50c4694b0b2255bc294156955a788322c910a5adace4ab9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c49 : CS (state 11 0x3ce271695342413f6b31e3925) :=
chk 7 4 2 2 6 13 0x16f2ec7ed1d3b5446a8d54486aded4715244cec54d06c288acc3f527a3961919438896da094122523a8ab454aa297a8224cf72ed6f545670707d2948324d47123236a947294b724c56c54ab7c86aa465e53d5120eb32b68225a873349188b147e8939fab130e0a122b130ca588a82b9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c50 : CS (state 12 0x79c4e2d2a684827ed663c72492f) :=
chk 4 4 2 2 6 5 0x1735849910e6295b410a9829fac3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c51 : CS (state 13 0xf389c5a54d0904fdacc78e4925d23) :=
chk 6 4 2 2 6 11 0x59dbe9f2d51d1554496d24ae8b39ca9e968fb07f7e99a6aace83011117e8b1504bd8aa0ab926ea795a968ae967155147dcb692c5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c52 : CS (state 14 0x1e7138b4a9a1209fb598f1c924ba4527) :=
chk 6 4 2 2 6 11 0x5985c92a97314adbd859ae70122a59ae4c2ae6c5a5856b15574153c3f8a1191bd8bd9dc9721c96b32ae1652e8efb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c53 : CS (state 14 0x1e7138b4a9a1209fb598f1c924ba4526) :=
chk 7 4 2 2 6 15 0x14115aa0b54f913bbeab25947d2959d2255a2b57a596ba3ecb92f58615a59dec89a0c544e4b951c29573612b6b27c844accbd264ab2b682fd216a7a229d931a08acd3d5a0d585953310266ca44c2d4a7f93b8882ec2ca920caf24488cdeb2a0ab4565aa4ec85d655aa4a85f615b5d0c95697a7dd04a5808fb15aa79f73b08d4397a5b95a55d04a095b592ca85c458b2d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c54 : CS (state 11 0x3ce271695342413f6b3196eb9) :=
chk 6 4 3 2 6 10 0x23647a2d5d18630d2e45c1422cd261c743f58645a2ab10f761a9423b5950662938a2a2e4a8daa44ea6e7b9234c498ac259cec7ba469ba374f12648a624ea6f4142d16bd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c55 : CS (state 12 0x79c4e2d2a684827ed6632dd70b3) :=
chk 6 4 3 2 6 13 0x66c14bd26c4b4c54057a88a0a41d0152a2cb10aeaf6029908188a0a5281b6cb11505474ee0f2517b6694a41449eb244a0ea521e7ba6d8a50b0c1be827b9171d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c56 : CS (state 12 0x79c4e2d2a684827ed6632dd70b2) :=
chk 7 4 3 2 6 17 0x12346ca52748d9ca2a88a8a4564e98a7a52cab24caf15e9b23ebb46e4a50c9ecc51b20f2545516c512d4de822bc8529e38c54a58092d08d4da753709d478d64189d4dd0b4d89b9851152a2d8a5aaf421d4f649765a84c585a0c54b54960ea9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c57 : CS (state 11 0x3ce271695342413f6b3196cbb) :=
chk 7 4 3 2 6 13 0xb32a4fb314b91aa8a91a569f696a7a2b64a8715d62a7b47152629361f6878a8a510e3d9aab392a3a2e52f0f17207f2d2645b65a35662c519d8a8b33148d2a65aad2e68225cad4f56aa7856aa47c91ca10c564881255624c92d2b5527ca3e4b070877d942415723555a88a3a41c9b5e92eff (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c58 : CS (state 11 0x3ce271695342413f6b3196cba) :=
chk 7 4 3 2 6 16 0x1429ea1eaf3fc1495654157d669ea8e5ec9cff4bd5e03ec465a92acc4952dbda6e9b2b2a0aac55952877bb14479525e95e4444b4bd5066250c2d4759c1c1fe52cc5374bd2742d2e1155ec2d5b4960e25ca52f5eeb9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c59 : CS (state 9 0xf389c5a54d0904f9f2d7) :=
chk 7 2 2 2 5 14 0x45cbc2728ad765e8e9474bd4392dbc47d2f0f661c55464e8979bcb12dc772549913d7ea2a629ed5e55d5c5855f18aae952af929895453d948b7abf258387ea7b4798a6e8ed2c4695630cab628ab18e5290e5892655ab64a52d3911b3d4963af70a09f6cd30cc59e8648b361aa33d828a0abe2a0f72bebf4150c7dd1c31f47afd2e4b27 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c60 : CS (state 10 0x1e7138b4a9a1209f3e5ad07) :=
chk 7 4 3 4 6 15 0x2360a66b2c5ba6e23471071468379659b45276da9185ed565e93b141fca8abd8a53e0a50c4e96e61b16522830f97a4f3d02bd67053167aaaa847b99a14562aae61de54152cafdae7b3116b98a9e55e5297a4ead18a5998e514b79e93a568354c921d5b6d29e5791e2b6cec50a0ab74f2953156adc2955a3ed7c9da5a4f25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c61 : CS (state 11 0x3ce271695342413e7cb5a0cc7) :=
chk 7 4 3 4 6 13 0xc52b4a4c5410e46a6ec5a796b08baaa82a4ab62aa2ca4112c587a8b3110f56a6257c7429e7f2ad5a53caf2ad395154162c9482941494ad42ca724afb57c9c56a4a11e8b5d487224af1174f2b414a6fa795a93c958b2f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c62 : CS (state 12 0x79c4e2d2a684827cf96b4198cf7) :=
chk 7 4 3 4 6 11 0x16f312d44496e26485568ad2acaf6acf44c55a5ac744d9521f45bd2d6a16645add5b2507d30e7a0ff5f29c5695618542d05475b887a9655d04a161cf6622229c946c3057d9e825b68e19d435ba74a3d7453845a74a16196d5156e55cf448d475bab64ac5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c63 : CS (state 13 0xf389c5a54d0904f9f2d683319ed27) :=
chk 5 4 3 4 6 7 0x3ec928531254ea243ecf58aaf0ad4f52559ace13d5eb7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c64 : CS (state 14 0x1e7138b4a9a1209f3e5ad06633da4d2f) :=
chk 6 4 3 4 6 11 0x125053d5ece4784da9e1ec525c15f39ab8b52a4c90fa2c4ad354919ea2a8ea9ca891d5467aa38c962abe1ecb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c65 : CS (state 15 0x3ce271695342413e7cb5a0cc67b49a5d0f) :=
chk 7 4 3 4 6 14 0x454192b35d67a9baa229e720914e6ea316bcbf55ea8cf6461374ddb5519489ba7657ab456a6f3d8e8ad234cd1fa950a92b5fa8ea9e62cb2763f67211a8b2b49b948cb30c9355e7a2473911aa793a4dca418659d1e52a1c542ce52a8a464e8cb50d169bcf43089d26d519ecc54ec510a469165a89b2bd5a52c8b98852d8528926a7dec4394a29cce4d926b30ad23652a1a4610e49cf66252a2d8ab7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c66 : CS (state 15 0x3ce271695342413e7cb5a0cc67b49a5d0e) :=
chk 5 4 3 4 6 8 0x8757ce4859394a5314f57629c9c8ab9ea52af65d5c2ad6f1b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c67 : CS (state 11 0x3ce271695342413e7c31ebb2f) :=
chk 6 4 3 4 6 13 0x1512b5434643f5194e50f5290fa88bb3c856493bdbf5432f7194588b57ae42eca7a633b66cde21ca78783c916bb35e464c66ec52de24b0fa198a21f433162a334d59890f4ba32cb1160f257a65970b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c68 : CS (state 12 0x79c4e2d2a684827cf863d765d37) :=
chk 5 4 3 4 6 9 0x459ef1d0858ff6b52eef2d1458e98a5ea8f1921f3112953d1d466df23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c69 : CS (state 13 0xf389c5a54d0904f9f0c7aecba6d31) :=
chk 6 4 3 4 6 11 0x11d50696475413de869dbfc2a28e8b765ab5193de86464176adbba3375125476ef51056dde4af7a587ba3e770f23ab2a8357 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c70 : CS (state 13 0xf389c5a54d0904f9f0c7aecba6d30) :=
chk 7 4 3 4 6 17 0x14343cd752c6453eab3b0b0ce541515fe7ba1e5058a56a22a7a3a294fd254c58cc8c2a285b2cd52955a2b50b356922cca5454ff2342948b42e2aad629ee2bd47476332913b0bf23b785b941a1a331516ea896fa1c8cc511556cedfe1231f51d2955a14a8d3ecd562bfe9f2d0b3b79114a5232549929458ab453e729dc74d5315ee32cc528e9198a6ace46ad0c5cc761f25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c71 : CS (state 11 0x3ce271695342413e7c31eb925) :=
chk 6 4 3 4 6 11 0x43d4f0d76695a58893b35ab471622b5ab3b1221930743d5b292a27ea5b050fda5ab69392d15ab7315273f69ea3d04c385c98abb32e1ea2a4e35cc5504cb48e5b2f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c72 : CS (state 12 0x79c4e2d2a684827cf863d724905) :=
chk 6 4 3 4 6 10 0xaf4aa1ea8db4cd31442d86a7a52a094f62cbc2cc8d1aa58b2cab56e9e25d4197cb45e83fcb69f23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c73 : CS (state 12 0x79c4e2d2a684827cf863d724904) :=
chk 7 4 3 4 6 14 0x20e93ca53748d3b3fd2f4c40b75698b4f94a62cd246bd0af53e5e25ed5596321ab593fc8d2f662354bda0bf40a787a9f415688394f3550b3ea94c521618b4f50d4142d16ad948a588d30cc92f61e8b55e620fb4f30ca73ee4f1512a6295a1155691556d1a6ad3c285aa66b0e52116ac9f6add3e461928395b5715a3f4b75983ab54bd2347d3348b56d8b4fa09072b45eeb74f30e5f2d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c74 : CS (state 11 0x3ce271695342413e7c31966d5) :=
chk 5 5 3 3 5 10 0x1938da46bb0875d94b42d2393abd37096a3e969192952d414953b51d2357a4f07 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c75 : CS (state 12 0x79c4e2d2a684827cf8632cda8f7) :=
chk 5 5 3 3 5 8 0x14526cb794a62cd29e4a9235058b2d0a191e4da52a0b356325 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c76 : CS (state 13 0xf389c5a54d0904f9f0c659b51ecd7) :=
chk 5 5 3 3 5 8 0x334c30b1414fe45d7c3baee41682569631f092916ad2d4a929592af (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c77 : CS (state 13 0xf389c5a54d0904f9f0c659b51ecd6) :=
chk 7 5 3 3 5 15 0x2b44b61694b0c5795614e439ec9742d771f2c53712e3f4ad65856b2cf629c7b5587b5e94a51c94a4e7ea72a749493a8e9292794cf4a3a0a8926c53a2a94c65862b5630f0915792e5890529f294c494cb494a0a96d0415ea53d8ad5892da0c957628693a4aa3abc8f43c8b61c1c5e96214a85a825897a7f938c5282cd2c4bd2954630d2e458c5334ad08b56ac4a5044b14cd3fb0c56af61eb7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c78 : CS (state 10 0x1e7138b4a9a1209f3e18cb2) :=
chk 6 5 3 3 5 11 0x971dc3ba362469894ac5879313edfea711656c1c46d4e55d2e4c4a74561e938a749d5e2e5274b60e7bb0c2353652919314454d696a6262a35162e4c54b44d88b4c55a53b248dcde828596ab7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c79 : CS (state 6 0x1e71283c562f31) :=
chk 6 4 3 2 7 14 0x12ebb35cb3023e169552a8218a56a553e5b90b4c94f5049f5e98759216638bb27ec62ee66aba8ca184fcb32b6daa515a4aa86bdacc84b1a9e172d331cc357e8aa197d2b55935e7f2f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c80 : CS (state 7 0x3ce25078ac5e60b9) :=
chk 7 4 3 2 7 15 0x27d6b4d2b4950698f511aca4a564859664fc8422c75acaa44389293e5e479b69a42d2f56a9450e9aa08ff5145b6229599a565049597a349284592ad33e94d468539fe8b24ca325c8f21c9f2dd0b24abb56ac4b0966a1a668f945958c32be5e22e9ebd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c81 : CS (state 8 0x79c4a0f158bcc170d7) :=
chk 6 4 3 2 7 13 0x5295ac74cc5895928c9f5296a6283255a62cb51a34ca32d65f4b296a3a669fa8692a2294a821595854b4b97a2c5367ea09255691a0a34fb1452b0e5a1173fa1bec51e4a2cd2a4584f95e45b16b32b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c82 : CS (state 8 0x79c4a0f158bcc170d6) :=
chk 7 4 3 2 7 12 0x2b529167b59f6adc954b2f52b0b0af55928d8a2d55b2f14b8093314e499466985eadcc7253434589fa668b29d7749568d52dc56a87295085db4c1765bd2ec2a0cb52962bfc9694643a4a3ecbd53851cb5434fd334ad250a769cbd8a4ad66c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c83 : CS (state 7 0x3ce25078ac5a573b) :=
chk 6 4 2 3 5 9 0x61d2a5997ab516a2d596326af57d9f271f692857bec9958a0a97b1c8b0fb92859cb145bed254bd8f3f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c84 : CS (state 8 0x79c4a0f158b4ae7531) :=
chk 5 4 2 3 5 10 0x90b0cb335418e67a952a61c2ca5a7f2f02958e4d94e65ab4c52cd2b29 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c85 : CS (state 9 0xf38941e2b1695cea6127) :=
chk 7 4 2 3 5 12 0x29d5e698b361cf52d0aacfe5b0b16714ea19cc53a4b4b5ad5e28525968cf6996758492b1cbdb0c85dacc898662972d39fd345398a535721619fa96b4acf4d92c444f86ae4a7dcfd8e6794e24a67a4c9714aa76984bcfd875f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c86 : CS (state 9 0xf38941e2b1695cea6126) :=
chk 7 4 2 3 5 15 0x1029f93334d4a548b32c55596a7aa127eaba665ed7ab913f45b1427e69c948d17267a2e9a2bc9eb4e2222ca52349f116c3828d34fe520c74aab4c514d5295a58ae48f8b918ead589165353f3309f5ca669698ac3acb5ca68a592aa523eb1136bd6988923e7e32cb9534b34fcd3314a722d4b03fb1e7ea5bec0f2d52c69a27ed394c955e51c485724be4b4d1a73d13ebd27e9eb158745 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c87 : CS (state 8 0x79c4a0f158b4aa7ec3) :=
chk 7 4 3 3 5 15 0x2c4872a53d099a85255282a542975ab5c35e92486622d67a2d67dd353d2c64ab324254ada29a58421b6a872149d2f4c52552888a8321143270fb254bd6a9eae44595e41552c51065844fc85272872f07942cc493a873d5c84d90a5f11eb94c58abd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c88 : CS (state 9 0xf38941e2b16954fd84d7) :=
chk 6 4 3 3 5 11 0x9b24caf22c9f03fa1d3e2551a1725aa94c997962a9035a4c9f1624b9727b528a69ec9f62862bed2f18b3350531468af4583e9acb129ea0a4a4a9ec9f22d5ac714b568a631cfa4592e27ac95a93eb3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c89 : CS (state 10 0x1e71283c562d2a9fb09acb3) :=
chk 6 4 3 3 5 13 0x11e4f94a9ecc415b4910b43953212f53d45a4a23e76af09549d4f52824e9645a166f57b1c2c49f42c8352892a2d36b714a589211215d9f43eac69a2c67a22d7ab9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c90 : CS (state 11 0x3ce25078ac5a553f6135964c7) :=
chk 7 4 3 3 5 12 0x30ea5050642979f4957f8a4dac3692e85a552f48527528a2c952f116aba555ead3361a6ff998ffa08a5929f64585d22d0b3ed5ec5276a4a823ed4124e4e24eb14cd4190959235419893197a4a53d2749441bee9ab9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c91 : CS (state 12 0x79c4a0f158b4aa7ec26b2c98cb7) :=
chk 5 4 3 3 5 11 0x4c4d324e4c545506429eaf4a92c457a7c136971366f26282a428b5eae440516c5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c92 : CS (state 12 0x79c4a0f158b4aa7ec26b2c98cb6) :=
chk 7 4 3 3 5 13 0x1354abd2844bd3d279161f4234b90e508c923c8798a6c2a49508d54a1c43b15fe5089792a9887f9372142d7aad4baec2b52e12abb1471ecad34d16975295214d18921255f6a0a7a975eae4a09f697a4a22d294bd25629425c84b47d9282ec849556942a92e4556ca174ad23d3d7d8faa7932bd69abc1fe98af52521d8a266a0c140fb6d338e3214f5729f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c93 : CS (state 9 0xf38941e2b16954fa4331) :=
chk 5 3 3 3 6 8 0x28aa1a970b145326fa56ab2a1cbcac933187655ea7b47 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c94 : CS (state 10 0x1e71283c562d2a9f486613d) :=
chk 6 3 3 3 6 12 0x32445ad408ba6b4d4199abea3bfcb096b27cbdc08619ae5b96324ab32f495579a781a08d3af8bd5cc9c3036ba1a8f45 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c95 : CS (state 11 0x3ce25078ac5a553e90cc278bd) :=
chk 6 3 3 3 6 12 0xa192b2729699a87010a51f666a2a82a18d3292bda94af93ab40f7611882934d7fbed1f99a8e97927a0a86b9286a096eb3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c96 : CS (state 12 0x79c4a0f158b4aa7d21984f1796d) :=
chk 5 3 3 3 6 9 0x1a64593ead2e5fe5355927c52a2d296bccc524d72d55e61a6743 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c97 : CS (state 13 0xf38941e2b16954fa43309e2f2d8ad) :=
chk 6 3 3 3 6 12 0x4954b1472f141978a4d3666ff09796e1753eaf658cb3ed0b28d8e1f6972dc6392aaf295a727031e666f2d4fb495924f89f31c975893327d4ad724e5154367445d35595889f888a1a2cc727d4ab9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c98 : CS (state 13 0xf38941e2b16954fa43309e2f2d8ac) :=
chk 7 3 3 3 6 12 0x50449cd324e4d12959d554a6a8a59f665c9e32294b314a7d99659c9c14a5ad2e4f459289996ea19332dd4e59a96020ea58d3e579f42696624f194cd0b1165daa44bce645952d33ea957246422d6aa0822e2258d8541524fab926650a8aa1c051b4d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c99 : CS (state 9 0xf38941e2b16954fa40bd) :=
chk 7 3 3 3 6 13 0x2bc8b4c49ea4f010b72550b93a5a29541216a0a6e6249d3161acc0bb331f5fe25c05751a3e66d327cb74d84f96f3352893d048b5792727d4ead15e5ba826990b2b2a0cf434d6251d366628c95988519624992afb42e4eb9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c100 : CS (state 9 0xf38941e2b16954fa40bc) :=
chk 7 3 3 3 6 13 0x10b4ec9f13b4ce9a5ca1656a942e5255295a14d5ca94c2ab61664ac429d924f95e4588d42d4a950d32866696c14b18a52d54f30cd59492935662a59434945ac9e9a0f29b2d52509b43b549da4a9393ea51366ba4eb156849d62ad1275798645b544dc167a30c58df685abf2752c93d0e5ab3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c101 : CS (state 7 0x3ce25078a4959ac5) :=
chk 6 4 2 3 5 13 0xd36128531095c0599a8a0481a2e4ee7e50a56d114d23ca12bd2b6192f31cb31ecc319b3b9e44dceea11165dc5d2b52ca45b98618e68a94b70d1458f65db0c9b9f8c395c142052bcc92b11 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c102 : CS (state 8 0x79c4a0f1492b3588b7) :=
chk 7 4 2 3 5 16 0x1b488ab53b2042c5114593e1176b4da76b32a2294ad2c69a27a99a9aa2e14814fcbb88a77031625290253d4743d4549ede2c65b4924e6b9720b91cd8c99cc54549e9a04fa6ab6a5a5a4e932ad2e6220ca8ba3c841068b1acd261840932428f743d2149d374cc9e48a7e0ad10b1a484c8af65132c315abb28da3290d65d88b2e5629498717 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c103 : CS (state 9 0xf38941e292566b116d27) :=
chk 7 4 2 3 5 13 0x31c14ad59dd9427d66479f6102b3142cbb595a09d509068158946485490d7599866395ea1106ad18e61b454b4d166618639acc39f8f65aca527c7b90832caf7bd3555959470515e81844a92958fb4d0d5a4ced665354956828e77654ab24a5933274952a345484af65a76081b5a96afd465711 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c104 : CS (state 10 0x1e71283c524acd622da4c9b) :=
chk 6 4 2 3 5 12 0x91d7d6b4ec35ebe2bd3727c6fb5a773f05c8c7234453e2a220622529329f32576246afa53514fdae61c0c08164d349bca511b689dcfebf2b28a1874fccd3f43e9a4bd114dc2ec8b4453f3f4aebf21 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c105 : CS (state 10 0x1e71283c524acd622da4c9a) :=
chk 7 4 2 3 5 13 0x1315dd1f18565cdd294bc4c6967d9428198e29b4b3ed5f6bcfc48c711ee81a1d315092951d4628d0331d9229eb30f6d7529654153f4914a4c93e508b3264a121c9f5d8fb52daf1713e1ecc752b441a259d368b2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c106 : CS (state 8 0x79c4a0f1492b3262d5) :=
chk 6 5 2 3 5 10 0x28a96a6d2715252b0c5d93e25ec561cfc27ef725aa4a554a61b1c5693a9393f52696b31454b55152c5c59976548cb619374fd3721 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c107 : CS (state 9 0xf38941e2925664c5a8ad) :=
chk 7 5 2 3 5 14 0xc72cccb26c8b3ed236b92126cf749d6e5dbe448491a82c724eb36b83bbe5214d96e5da6422ca3484c72924da42a8cbca2136699ecb79489fb1490a669f9eeb749df2a503fa6c8f6b843cd34865e9b5389926d6e1fd661f6d729cb3518a34bc4ee5e7ca958ec9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c108 : CS (state 9 0xf38941e2925664c5a8ac) :=
chk 6 5 2 3 5 13 0x14f15253cbc54a8cde508f30325f1728e69a969f93f49d331674b4e92f49c5bd2e9af909d28a99a1f4d5296f2909d4a89d4cc6bd2d277c8a92dcbb2ce7e8bb244fd932d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c109 : CS (state 9 0xf38941e2925664c17305) :=
chk 7 3 3 2 5 13 0x12a54cfd21099a772b0f73f2eca15481272b6ba94a190852aa6922424fc8f29cbb54ad4d30b54f90e52b14fb4d24e5ac9b314d395cf44a89dd35524fc52d2a2674d57d5252c9e5650427ca12ce9a9c94b16565a574da0c9e429d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c110 : CS (state 9 0xf38941e2925664c17304) :=
chk 7 3 3 2 5 16 0x95a2ec2827cb34e94e5192727908679265393f214ad5227a5d4aad435c8f4587d2a4754fab45a87b515215684fbdd2f21f3f21d170e621cde1747b2ed6aa928c5455ad10512b65f490b324ca3939525d94e5696e4d9a650c869aa5116538b76393e2de2e223272dcbb22c9b3694d26ca69f443a3c43b5d1fa484fc9cd329cc72dcbb22c9b9089b27cbb23d2ab1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c111 : CS (state 10 0x1e71283c524acc982e24f2b) :=
chk 7 3 2 2 6 11 0x1aa5a94a266cfb595e18669cf4c73de7e30ec1d44a8d14b0b2b3db3d3431cd3bf8c7056d9cd1a8b5cc39fd04b58cbbca025356b9ecec56986528524fa5aac429d112d562a530ea219662b5ccf2d4a71aaa094e649625ab0c67b4e7b5f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c112 : CS (state 11 0x3ce25078a49599305c49e553b) :=
chk 6 3 2 2 6 11 0x2b59227d8a5298ea299ef916a296af6a94b4927a1eca53559e6396f030629669f2bcc9b2a3e3246b2951f5b8244a5a5dad8f3f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c113 : CS (state 12 0x79c4a0f1492b3260b893caa74fb) :=
chk 6 3 2 2 6 11 0xd72958a5396a504af61966f916229592a289f1664fd356b210d35798659cfc628579236b3255a14aa8cfd6729d3315e52c869ac7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c114 : CS (state 12 0x79c4a0f1492b3260b893caa74fa) :=
chk 7 3 2 2 6 14 0x274d518ead2dcb529467a8a52d9df22b4b519e69a964214b2f2de9216e62b5c52a7a5090ed314ac79f86ba8b7d2957b0ad97a8a59a823267b210c75cd5a2d683490c294b65544ad63cfcf74b29a4a9454e537504d57b85ad067a5ad3e314b5324d3979334dd3919547eaaa58d3414f43e8d514e49ad4adc0d3457d16421234d4bcc92bc1f6825997b4ce9ad529a59a82b5a49a2cb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c115 : CS (state 10 0x1e71283c524acc982e24d3b) :=
chk 7 5 3 2 5 14 0x4e5334fd0302eac49f536da31d1128cc956aa4588b15ac6481a562a47ba6681ad481a8d3ec50c52b606968b2d2c839fadc62a5e7b8c54f849c0d6640d495182c73327d2d8cab46b9f6a90c54a526b363854c0cd54ac9b5259e0b34a48f3f40d492b5762c4f713f012a43dd3e589532d5ba942b6969c8833ec5eccfa5a8aa927a28f4b4e6f6272a5db682c57c818ec5a2a72f795850b1c47aec54ade7eaf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c116 : CS (state 11 0x3ce25078a49599305c49a7545) :=
chk 7 5 3 3 5 13 0x294a910259d2f1e4f73e8a94ae5a3e4919eb1462852bdcb128cfa26ca327d2b9ead420c11656909f490a46992a5962332112d54d2d234f56626d3f2dd6a28295d2ca33dd1103de5697a25f20bb2f5486acad632ee7f4d1524acf75fd3f6aa232d2529597913e957ccf58a31c65a3e7b891d24a3c84a93d94b20c6f43926d5044b4d2a2ecd34a492990a5d06224cadc90a5ea6919242d35d98a5ba955aaf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c117 : CS (state 13 0xf38941e2925664c171269d511af6d) :=
chk 7 5 3 3 5 13 0x4e427e832151d0328e3e45496e5788b5a9a62057762d045a95a68d36971714726cd3b58a38f99e94ad327cb5ad95127cb71a66493e52ab43d916b513e52b169629421da6c527cc32d5477dcfc9fab6a38c93ec4fcfccfa58a5b1d3d2d49fc0ebe2b4a512a26d5ab130da72b2a2a78a92dcd14aca327c26d4ab519252ab42a49f2b4fa69ac69a59cb131d4f4acb5cfe524fd2b28e8f33 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c118 : CS (state 14 0x1e71283c524acc982e24d3aa235ed963) :=
chk 7 5 3 3 5 15 0x7d69be48b1a73f27c18eb169a548b89f24cc9192439174b28c4d91e579164993e9d12288cb55222ca340d6ec50d122cb77ca224c96218af72cc174f649abca30f6c722c4c9625192645b4cfa3e46598eb126522ad2429f9213451740d330d123cff02b512969a464f8d333c3fa58b32d4c327ccf167774a51618b5b24281a9262d2c4a5a73f3d9034fc81916d34da9452d3e678b59f95efb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c119 : CS (state 14 0x1e71283c524acc982e24d3aa235ed962) :=
chk 6 5 3 3 5 15 0x31caf2a49f2de928bad691cb5034e456e9234682b397d295512828b8b85496b493071797a7b4b29233abd9165b93ec57c8a8ab58e27b232f74d81cccb5ab62a2a0d6da6323895453d596973f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c120 : CS (state 12 0x79c4a0f1492b3260b8934ea88d6) :=
chk 6 5 3 3 5 15 0xf64f95e1ee6994a579773f29a9eccdf2444f728e0697a2ec503dd039fdad164dacc5465a5ac9fa2e4f9475b2ed8ad11f24dd2f819a2cb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c121 : CS (state 7 0x3ce25078a4920b3d) :=
chk 7 3 3 2 5 12 0x23e42ae4b1ad6a08a7d44b7918d796a5261acc21e91a4f3b5155e25a99504c548c8b6b986f904a98a94accb988869a6cbb8fa4f3f14512f11ab8f750696254bd69a7e998659925e98a5cd65410b95aef75f34e4e2b3334fcc534d872b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c122 : CS (state 9 0xf38941e292482cf17349) :=
chk 6 3 3 2 5 16 0x4ad5b50d33619634d5296aa294150d4d469415ec845aa66534b396f332d672a7c8c5e96a46a6613e5b97b6da0c7c56642cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c123 : CS (state 10 0x1e71283c5249059e2e69139) :=
chk 5 3 3 2 5 10 0x14328aa19776161866d856a53666a0c8440521a6a8a4eca0d157a6694d9992b2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c124 : CS (state 11 0x3ce25078a4920b3c5cd227141) :=
chk 6 3 3 2 5 12 0xa6c2d1f04693a68c2ec25ea3e97cfc88a9a2174d5655f93a66a5cac4684f9264a962699f4a29334feb69ba3ea1a34b7b688523447e8aa18fb6d5e93b21 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c125 : CS (state 11 0x3ce25078a4920b3c5cd227140) :=
chk 7 3 3 2 5 15 0xc793a7f2b12a2fa80b0d334e8a1b0d7a3459a0619375f9fa968fa576d03ed852f6192728cd32dda2bd13e68936cda281a70b1ecbb6196b3f216698b12870f2f13f34d01b586193e7d68cac68d6c1ee8b61a024fd27b593f565632dd2768d0c16fa2ab2c3286b735c85a7cb19fdb47fab25092fa1cce9b21 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c126 : CS (state 9 0xf38941e292482cf170c5) :=
chk 7 3 1 2 5 13 0x534955544de7f3943ccb0b6cfe7699a4f1f48c4ec236db3f504a7ba96d389aa9cca45a9868fa5299917110a52beda34d4130c61cde4e2dcb32ee3e5bcc35055b88cb47b89f93a664fcaf4a51148d8e2bca76985a9a245a7ca56b8af13747c9c4dd3e4795f1129d872b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c127 : CS (state 11 0x3ce25078a4920b3c5c311a32d) :=
chk 7 4 2 3 6 15 0x29b4528497a7ed3116525464fc2c4fa3e30cd71061e91e8f922cd4c94227cc311291a2d2724e8fa86a4c2d3b52adc5091f30c9f23e7f4ad3b13bacc2c959472752acc61a760d644c85274ed4aa911f50c8f2cca114247a659abb1168589923d762cd4361a761fc932dc488fe992469728e4ebd0a332e4e6b97695 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c128 : CS (state 12 0x79c4a0f149241678b86234658bd) :=
chk 5 4 2 3 6 9 0x18653c9c95a160839f916b76688b214991a69729c8d618b716ed30fa4faedff21 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c129 : CS (state 12 0x79c4a0f149241678b86234658bc) :=
chk 7 4 2 3 6 18 0x14a276a58593f50d370a546d144ccd62a5372d49f3ebfcd79084f941116afbfd1b2195db40fb6d284508fab50a325c832ab331073f49d4329ca1619275a8a1db5552856e49d66a512b49d4ad790d3430c9fa1ea2a4eb3529761666188b1fe16a528d6e1bd0f10bb390645a6e95d55320359429f20c9761a9442d4a4facc990fa5088d4caec116895285dcfc6b9068b4c8599073f4dc8b4f93351ade42cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c130 : CS (state 11 0x3ce25078a4920b3c5c311a0a1) :=
chk 7 4 2 3 6 11 0x5659a46a5a30ca7a6c844869a96a7693cac48c7f9ae5a91b21a6863b5c8b08d90a9ec34ce5a53cc329f5150c47ea2a192161acd9b4910a2172705561c85335280f6a1a565359b0d4f4cd9a19f214cd3f16654b0c90add3b55 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c131 : CS (state 11 0x3ce25078a4920b3c5c311a0a0) :=
chk 7 4 2 3 6 13 0x121b6d04a712d58abcb50356da7d57acc48d41484fa4588d5ab5cbd25a999276188b5a92704ca355245abccd0a2a2e42b59598e14b57c84136cd2bf2727e42b550450c6f27d2b2872790b0d235984e53f90ad54f24ec3505ae25e9ba863fd374593350d6f21149bca9e99aa2a1c8c5e98ea196ea2c9c31dfe61a8293cad4f01 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c132 : CS (state 9 0xf38941e2924824b58b2b) :=
chk 6 3 3 3 5 15 0xa0abc21699d65233fd414452a7bb1c52a8264b5c5455e93a76b31ee378af6a9164fa66cb30c27c8b4cd8e6188bcde9a26ea50e265a3622cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c133 : CS (state 9 0xf38941e2924824b58b2a) :=
chk 7 3 3 3 5 14 0x19b6d0a513efb5058e5056e2bc9f4dc8f61c9c9b8b72ccc727dee2be7a13d9bacc9f6683eaf4c92cd2b111f61369569c7c095c8c2cbbac95b29eadd2d5957816e7d976a8d86da9bd2dfe3ec4fa83590a553edb4b04fa8cd75b6b89f274a10be478afac93ea36185da32950fb61d6d3797888a528fdb43454a8897661d6c1ad4645a7c5c50b10e8b5b96661cdc235592ceda954c59b17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c134 : CS (state 10 0x1e71283c52490496b11ab17) :=
chk 6 3 3 3 6 12 0xcd4c442d9a7f9060d6cd1dc8f14ba7a9a08d23d166ba4a62ff5d88ca624852eff698d32d745544cd08fa2a9f1957ab45789f464af5d986b3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c135 : CS (state 11 0x3ce25078a492092d623562d19) :=
chk 3 3 3 3 6 6 0xa797aff2bcc326721 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c136 : CS (state 12 0x79c4a0f14924125ac46ac5a30c3) :=
chk 5 3 3 3 6 11 0xa48972cc8723e4e2b24ea624592e4facd2f3fe42a1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c137 : CS (state 13 0xf38941e2924824b588d58b46184b3) :=
chk 5 3 3 3 6 11 0x4c54b7d93290aec9dcfc91a42c714f4cabc5792e9883f9424794ac77dc9c5255f41 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c138 : CS (state 13 0xf38941e2924824b588d58b46184b2) :=
chk 7 3 3 3 6 13 0x4843fc9b4aaa47fac41a691c7d3245abc2bd315e9162648fa46cd11f4cabcfb22c8fa82999172b6589889b53d419fc7d4913b2bdf254c8d7627e5791755524524954acf798c8d8e33531294ff098aed2f4b9fe4c52f698ff3358e4fccca2d0642ad0cd3fe42439f219b21588458b17d9f295c8c999972149d8e12753d96995255ea1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c139 : CS (state 11 0x3ce25078a492092d623517ad1) :=
chk 6 3 2 3 6 11 0x4b99e4fa54b32dc23d2a4fa86858519956ecd2163fa4e97a7625d0b12f27698a19fc811067b91e40c2c970968ca468b4ed6ea511e2334532847a8c8b1bc83232d324e8ca5d4ac3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c140 : CS (state 12 0x79c4a0f14924125ac46a2f5a0ad) :=
chk 7 3 2 3 6 13 0x25e9731ca491a97aec4f427cfb909ee59dae8a04fdae8a329e43ea8d2faa93b45c995048cae2a4882a0d1493d652aaf0955783a9852e2a49912199a46ff4ad31699331acf75ba6c08345bfd8e1e55e7b9663dd175b87fa2caf2b2a09bcf945cb34aa4448d11c2a768c93631d455253f2ed179789b7c96b0c790a96a6cc4f74bd3b49e1613d3e1acb322e998f23fcaf41937213dd6ea5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c141 : CS (state 12 0x79c4a0f14924125ac46a2f5a0ac) :=
chk 5 3 2 3 6 10 0xa525c5253685a6248c97216a7bed7693a2e9514f45d165ba4e9dc64505274a98701 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c142 : CS (state 11 0x3ce25078a492092d623517917) :=
chk 6 3 2 3 6 16 0x58a62ad3442b66e508112588c24fa668b2ed5b5bab48d286920fb5192ec31fc5ba16b368a94262bb859ae5796695 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c143 : CS (state 12 0x79c4a0f14924125ac46a2f22cd1) :=
chk 6 3 2 3 6 13 0x19448a469384fa2d2349d3b13e9fc2d1f5b8b7106113212848322c734fc2c8f618b748c5b67e4fc2d1f59a942657695 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c144 : CS (state 13 0xf38941e2924824b588d45e459a095) :=
chk 6 3 2 3 6 12 0x1bc4d99663d3c4da16fb4442bf3d4c54965aec2ed2b21693b1d4a06f48d965da4ef94a5322662228d92ad196114fa15952c2d27445f6b3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c145 : CS (state 13 0xf38941e2924824b588d45e459a094) :=
chk 7 3 2 3 6 14 0x3288f47c6f52acccb7c9924c8fb312e20a7a649f918ad9964fc7eaa750998f9f647c8348e62a57c9552965627ab70fac70d652aec16e75aa8b720d3152ccc2c6aaa293720d4afb90845c8c8f8f931d4aa28a55152f4fcce92ad090d352b2cd4b0114d2cd2b47caac2c4a516599124093720d3246c854aa1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c146 : CS (state 9 0xf38941e2924824b27ac5) :=
chk 7 4 3 2 5 14 0x234b7176598cb5ba7e69a6c266cb254de45b5c21f633249d91a86959a6b5a9cc309f6694e6ba7e6985dabc57b5ca705da7d9a6bc0e4627c61c0caf1fe57cfd4b34e571126e7d92a2bd2727e93a8ab730df227ed52ccc3958b5b0cd581ca41a5364ccd35c9474dd8653cc388a5230dab19 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c147 : CS (state 10 0x1e71283c524904964f588d5) :=
chk 7 4 3 2 5 14 0xa2a7f4334c819f29fc9cc30f96582b6469fa6d766181fc972ec8b66936f94fd660a2c8d769b49cc334d7b310bb81a5659c04a18a1a8f453fd4e335450a7a6d7c12e4fb2e9b2715e7fb4ed61674319650a532734d864fccf27c679772399a832128a998a5bfd2753986091d3e8a93abcc3599632d47fd1ca3dac43cbba3b0d3390849d3759b0e0719 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c148 : CS (state 10 0x1e71283c524904964f588d4) :=
chk 7 4 3 2 5 12 0x32c992ec8d12abd09922d0ab71765bd14c317a95c045da4e58e6616b5a986b750e8e196fb142c313e56972b5a6c84818b5514b127e429588b7c92b2d5724852b0b54c8994f9035f256515f2b295f432be6595ea19f62e4af6b9468d4ac445095a26c9712eaf2ed322c52750ca2a4ef9a781032759a85861f34f2d56f29 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c149 : CS (state 10 0x1e71283c524904964f1ab19) :=
chk 6 4 3 3 6 10 0x14b3b3fc25ea5a4c9d3125e06f26d66712b4a198c8424ead13149d6656863ab4d394a56ce17b6545d4d40e960d353ab54b255371a7272be4345 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c150 : CS (state 12 0x79c4a0f1492412593c6ac624345) :=
chk 6 4 3 3 6 11 0x5d9522f4a5255673104acbd4e13e4dacc9566859a167da6c0457abe9fa627f93e4c4af2aa98c9d4325e2cb2f989fea3de54e2a47faec9f5a8419747fa4653662bb0977f94957b4e2e49d7d5e682ad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c151 : CS (state 12 0x79c4a0f1492412593c6ac624344) :=
chk 7 4 3 3 6 11 0x29c6192b20d9b490468d64eac849d867f9f45996a99916cdaab2c528a5524b32d64e196a4a864d9773345d9aad2664f92f4cca1d8d9a34d337fc0421d16508bb2a59630d1743d6649c63c5cf74cd5b31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c152 : CS (state 11 0x3ce25078a492092c9e3563120) :=
chk 7 4 3 3 6 12 0x43d2719a568598d5233364f495b497b146998e81893a9eb596a8bab4c322e598f20f6792952a46b36925652f62d147c917b695212b174ac7b90e548a53dedb29568a5a55660c72ed4926e52ad1f294acd9a19ab34bca75e90f2cca10f68595963e6e53c9c7b9665052991a4f2b25242e4e59d2499c5e9b31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c153 : CS (state 10 0x1e71283c524904964f1a911) :=
chk 5 4 3 3 6 9 0x127819f4fb4841ed3eb51173edb44ccaf8ba5231c654b51f5f32347ec2c5172ad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c154 : CS (state 10 0x1e71283c524904964f1a910) :=
chk 7 4 3 3 6 14 0x1bd37629671749d4d524568b7688b7a4e2dd27acb44af26cb95e9172e5620fb6d2c420d4a4fab6d12b46895a4dc069b213e49083164690a169f26c33c9f4892ab3127619364a8975da9491923689371c58a65addf22148ba5493a42d12e57a16e2ee462dd96f94ccc42cd2a48ca4b1d210a5a4a42b12649096a4cadd5a2b4a508d52b0cb311e659062956656adda20bf6d32c9548d8b29 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c155 : CS (state 6 0x1e712833edaf19) :=
chk 7 2 2 2 4 16 0x28d2fb7a8f1725a139a5c5d3b4acd653b1c97b444095e5698e8aa5b21117538a55495e5696a2ac1027da4a4aa525a92c5cb5345463f4ad494b597ca462cf46394f6296a0a3a958b4d4c53b48d1b123a7ccd462d5179093346caf9e8a7a4699b165f352369d9334ed25b3a469ec4434e2a88a5a4a55224f152a52d908af4b4ad63a2eb1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c156 : CS (state 8 0x79c4a0cfb6bc622b3d) :=
chk 6 4 3 3 5 10 0x5395e9f88b28c27e4ea72bdf222c4aabc1ee4ea795b142542c33562a7cd23ead44fac44f9623256d7c8f9324b150642ad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c157 : CS (state 9 0xf389419f6d78c4567921) :=
chk 7 4 3 3 5 13 0xb9a6cfc3e936af49c3e93f4c45367f434d4aea6a65b084592b3f4d85c9f5554484ee4a5cd35319582d53f2b2264ea5063cfd414ed274fa863fd41495921fc3ee149b588c2ac57234c9f49caa9724d26d4a56662ad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c158 : CS (state 10 0x1e712833edaf188acf240b1) :=
chk 6 4 3 3 5 10 0x31c791f2654ac9b0a63ea4e4d83d9272b26e4aa112ba4a4a4da546393e51ae42349b8d95eb50974fc8f4b5250fe87639272349b0fe428f6d325d2a18f3f1e52d32df2ad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c159 : CS (state 11 0x3ce25067db5e31159e48160a3) :=
chk 6 4 3 3 5 12 0x2d495202989722e506a51fa31c8d2bcb95296a22e93aa493b1d866511762a7699846d345c93efd9a8a5968a198a249b0f6529614c498a9a512962ead1124d9275555af9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c160 : CS (state 12 0x79c4a0cfb6bc622b3c902c14487) :=
chk 7 4 3 3 5 13 0x1f33f1f2a51527cd2c1ad3e3f99e295412357217317619574f14a5399427ca924c7f30ca7a5a2422d8a13f99a364fb14c3aca6c22e9e0fa61cfc8d225522262eb5099d3df22668b06b63a5c7f24e7e14b50c939fa2e2e04f45c5e36ad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c161 : CS (state 12 0x79c4a0cfb6bc622b3c902c14486) :=
chk 7 4 3 3 5 16 0x314c3284b914af90b952a7c7c8f94f94aad14a4fa823d9f26496a15ea5324b53281ed4a49ddc3154a88a7ccf0fd1f54a3aae4b5252b3a34f932656282fd4b5314482db14c94d8751164d8f6c927c8d14b3d95e2e53ea524e57be55a95 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c162 : CS (state 9 0xf389419f6d78c4522efd) :=
chk 6 4 3 2 6 11 0x43b0c8b11e27916ab24c9f2b52f1724fc8d29eee1023f8bea361a72286654ac0fd474f9789aa4b014f92956a9413e4bd5b2551ab93366a96a2289 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c163 : CS (state 9 0xf389419f6d78c4522efc) :=
chk 7 4 3 2 6 13 0x59f3661a948915e9fa372313f52cbccd4c44ad2f27d4a91a9a0a59fa1c3f93e91a8ca8cbc9393e97cad8a0fec7163a594793847b1e7e57be52f1f34127d5a5052f2c4af050ac52fa6a6aa566c94a6a8ea0ab6a885796292c9c55cd59a15f232244fe229f19a2beeeac820eb6a34fa8ea50aca4d4b2f6281d4772252552a8c874bd872d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c164 : CS (state 8 0x79c4a0cfb6bc622916) :=
chk 7 4 3 2 6 14 0x4aaab2b19a554954ac9fb34a362cb42ad9a5ccd52118a9682eea8d65819bcfcd32be569a8569625594657b36433d18e2566998f479982d53ea1a94cf9095e09ead3149ab34b085b19a5a93f33459a65795b639fc9416da4a632949511505fa262fd14d62cb49695ecd14b259582e5fa5796b4b1554c5fab096b2f564444fd4fcf4cd9a8969fa0ab5cbf66a8d264a52d5296884de6a58a5ecd496431b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c165 : CS (state 8 0x79c4a0cfb6b31d9b11) :=
chk 6 4 3 2 5 10 0x27e7b4de8a750fea54ac33cf643962469354aec2b911a4aa7e9189fcb5234ad4ac507fa1996599721c53b9a98b25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c166 : CS (state 9 0xf389419f6d663b36210f) :=
chk 6 4 3 2 5 11 0x4d4af0a5284b92ce6a14955cd5f257c9c2ca774fe624fcb368973210b6d94ab9aa82a6861a668f2cd3503bd1dfaab316c62ccab9395f25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c167 : CS (state 10 0x1e712833edacc766c421d17) :=
chk 7 4 3 2 5 11 0x1aaa1132d12e4c52162cdaaa0c042b751509495350b545a22b2a4a958b2d0a0d7d3f53c5592759be68a2a34f15d566173f96cc414aa0b44ad2e4afa2c840532d508a1142ab18685a42a507ea7acda2216a54dd8a5ca6335044acd924c893ab49aa56b328c22c8e95aadaa29495a85860b33fc9d6325 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c168 : CS (state 10 0x1e712833edacc766c421d16) :=
chk 6 4 3 2 5 13 0x1ec951bc971fc96ac5664dd860a5629a2568ff554ad573f1325693f95abc29ad1098a86adaacb36893150cd452a62add147cab2a096232541a2ab458ae67f21 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c169 : CS (state 9 0xf389419f6d663b3242bd) :=
chk 7 3 2 2 4 13 0x971632b2148d1fe9194a42c64a325449e4695a9c4ad3ba2a8298a661614bae4a54c4ab2ee7e20d1622c832555ead20245d43515234ce3248cb288329d8442e1e0e7438b92a42a4699c65733513bb5a6f2d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c170 : CS (state 9 0xf389419f6d663b3242bc) :=
chk 7 3 2 2 4 15 0x9fa66ff4ac2c6333b4945d91b3149c1a6c214643d8525214fab9232938fe808a948c894c51949cfab31272163295912a716222ed34650f49d4a45d3b444a53e55e27e9dc452727e48d5993a769911641b248d29c2176d4ee7e87a4ea50b1b0ae44f8abaaa329da82ff0b5a96b3318aab44ee7e9ba632d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c171 : CS (state 9 0xf389419f6d663b3240b1) :=
chk 7 3 2 2 4 13 0x454af2f408a2be9aa8c9d4e9d89da9496aa32759c644cd3b4a49dcaeda174858ca4e22b49273270a51fe5aff6a85295f2748d3b7ea8425b154456146527528aaa332d7fab4959239c93b8c856ccca6a932704799e69a6caca6c662ab9054cfe2a8c856cfd512bc3f682a4a54b2a5a57c644669a8792a7ed9e4f25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c172 : CS (state 11 0x3ce25067db598ecc902c146ff) :=
chk 6 4 2 3 5 11 0x5ed4915a50a7298d3c8a92d51cbe53d2c2f94e14da4c56ce56c9c4b5194a511629355c9199891556cec59e6a14ea4cd54f4ee2a96c8c53ca78aa6333 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c173 : CS (state 11 0x3ce25067db598ecc902c146fe) :=
chk 7 4 2 3 5 12 0x9a97261c453153d2317a92ab28a879284a53458629e222fd2f6973526b154c5255cc5c5647ea7e163f5518c91759e4a1734d22abd22ead495196990b22b4f262354ad316168ad651996c9c5bc8f29d5b49523a28b323583a78a74943db06a583295a3da475f53c544b555a595b0b14f192964eaf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c174 : CS (state 12 0x79c4a0cfb6b31d99205828ab311) :=
chk 4 4 3 3 6 6 0xaacfc4ac4aab54b3b26695ae4c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c175 : CS (state 13 0xf389419f6d663b3240b051566210f) :=
chk 6 4 3 3 6 10 0xa71954b31344b90a549ca198b544a9315caf47eab429f313e95a42ca95c9310bb5295f4f1315295ead49d2b15 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c176 : CS (state 13 0xf389419f6d663b3240b051566210e) :=
chk 7 4 3 3 6 16 0x1fb311427eb0ca4abc7c8876a8a4a549595e5093ec53465a166a527ca4abcd12e5fa56c9c4a97253c57ab4d10a7cd54ab97e9290af859274fa72a525abd3e58b171015993f1314cedaa549d4214b2714f3f8ca85abd8a5b5455c92d29485abcb956810b95dd4993f67e096a66172b53c7b27cfd988fd93a94294fa53dfa5eabc2573f5294f7e90ab901ee633f49c9f5282da8f85a948727d7257ab52b15 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c177 : CS (state 13 0xf389419f6d663b3240b05156296af) :=
chk 6 4 3 3 6 11 0xb323c46a229510e3d93b49c7b0f2439fca752b148a87f8889502ed152b154c887649254ed2752a167cab4294a78ca5a22e85a828b49d1120d2abd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c178 : CS (state 14 0x1e712833edacc76648160a2ac52d5cff) :=
chk 6 4 3 3 6 13 0xd501fc87a7c5c4465b334a5763db143d89f62ae48c89f14f458f641a1e2a53c8ab54992965aad18a14a88a7d2abd01fa347b458f2a7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c179 : CS (state 15 0x3ce25067db598ecc902c14558a5ab9fcb9) :=
chk 6 4 3 3 6 11 0x4fd1749c46487225fa7929a2254f4adfa21d498a895bf498a56a7a931546cd541062db5559aa7e9ba4a4dd3f56a5711085a2e8b5293e14a8b4fe224653110f8ca4e8bcd4f2bd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c180 : CS (state 15 0x3ce25067db598ecc902c14558a5ab9fcb8) :=
chk 7 4 3 3 6 12 0x10e29daa46ab4bd14f7e8b32b64a96a56216b32b45693e958a89ac3e3213588cdd154fd191294652a19f73a4a9e9bc3e7642c9f1ecb303dcfe164f9e487939370f2af93e69c9d4ea5015daa85a656629f2d3f46aacd422cc8d0ca59a94284a54947f59b54f24657ac3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c181 : CS (state 12 0x79c4a0cfb6b31d99205828ab14a) :=
chk 6 4 3 3 6 13 0x5267e56c55114949f464888a0a233f8aa3215b1192ae445646af2330f26a929258c852c54876983f62a5995a5e95d5e19235dbe7e454b385c9c4ad279aa460af9da872926aa4a8256c8ca4c9e2aff (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c182 : CS (state 8 0x79c4a0cfb6b3199ecd) :=
chk 7 4 4 3 6 13 0x12a22c9b88c84b113a4453557887a2291a5d1b4daf49f83f4919f8ef11b3935222379fa9ac6e6e254b9a39373f93b0911ed122c6893bcd43da6e1e090d9e7e874dc90c3e16b31478da6a07b4966a58ace1e12e4aa6b214ae16a1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c183 : CS (state 9 0xf389419f6d66333d98b9) :=
chk 7 4 4 3 6 16 0x10b4bc9f222572b216785cfd3743c54c7e424c54597a5ca5d1c216425165ea702e3019a89b2f6b2954be3e097a9c959acc636097a9692a292abd8c8aaa3691d654b2973588bf4b12d45856a27d4a0a55166a87a58bd1fa34a35114a84ba56560ffb090e42a94998951ec854baf4bd8d28d90814f3348d7b4914b21276a7cad631524297a6a4a89ba7d458896325 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c184 : CS (state 10 0x1e712833edacc667b3170ff) :=
chk 6 4 4 3 6 11 0x3552a58aa44cd3f28422d4e9fa962b2109ac64f215e8d12e57a6c1c51a34a326aa228b4a962bd11a61a36d1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c185 : CS (state 11 0x3ce25067db598ccf662e1fcaf) :=
chk 5 4 4 3 6 10 0x29ea2858e771f4652f43ece8725e1679dc55429712fa2a1ea7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c186 : CS (state 11 0x3ce25067db598ccf662e1fcae) :=
chk 7 4 4 3 6 15 0x4852b256b110b43a1eb317ad114211b6a97a90cdc9d5984dd3d45c6d1512b0f538a4a6a5490b1fa8acfd352372b4a82a50ed50ca4fc5494a2b0b4652ba5acd2108b9b87e99c992154ebd216d152cc469868d663616722b3185a6a9ea3692a84d19f8d128e9fa571b4d43393598c6496c85259791b485254466e153294bd211fad10f2a5a8627a97cd4f9a3a7e9bcc61ec3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c187 : CS (state 9 0xf389419f6d6633394eff) :=
chk 7 4 2 2 5 13 0x43d4546e327928d7b350bd2a54687b5451c848d9314862e9e93f1513d8ca2a456621aa8d27a9991997967a5a7c254e2bd9a94552c515494cd1f506c6a5a1f159092152c1615364335ada8ea5c648a931a6a245051a6aa96ad8baec2ec8b4f9351524f95e45ab642cb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c188 : CS (state 10 0x1e712833edacc66729dfd0f) :=
chk 7 4 2 2 5 13 0x136b94f4132a59163c9173e55aa530e9b5d89d4f5151fa297194f57a7c992791355ec843f6324d912a561cc4af2c610a4fa548d4be6a2c55e2c48718a6a93a7c97a2753e90cf42957a4f825d0252d362e90c64896195b27 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c189 : CS (state 11 0x3ce25067db598cce53bfa1d27) :=
chk 6 4 2 2 5 12 0x2b48a8952b54ac52e45ea569aa422ccbd8a8bd7c915112234a1295aa4bc9f28d8b4d12f28c519fdaa9d0792c54a5989d4bbf457a32a2a624d515398734faf62ec3021d4b8aa32b31dc952c55ecb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c190 : CS (state 11 0x3ce25067db598cce53bfa1d26) :=
chk 7 4 2 2 5 13 0x8d4bcad34c12eb6958f643a5eaf097a8ebb2ccb99a8b995a427c84ad653d4bd215ecc418b2b27e2a173354bd397e843d8cd315a4c94a4a8c526446a952f18abd0952f68250e5ead46576af0909475f3b9478c8872951297857d2e56c3a285da9429b1b5165ed51a68dc5461af66317 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c191 : CS (state 11 0x3ce25067db598cce532be2eb9) :=
chk 4 4 3 4 5 9 0x13f9a8938aaf44d6ce4fa225891e5995abb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c192 : CS (state 12 0x79c4a0cfb6b3199ca657c5d70ad) :=
chk 5 4 3 4 5 9 0x22497295254bc8ca549098a38a5e8092a8c852d164abb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c193 : CS (state 13 0xf389419f6d6633394caf8bae158b3) :=
chk 6 4 3 4 5 12 0x14a5da59264fb14fd25a21e9e4b8ca92a55190674a89f8caf450a0292b346297a232bd2d49d90816cfea5284976685320d0ec3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c194 : CS (state 13 0xf389419f6d6633394caf8bae158b2) :=
chk 7 4 3 4 5 13 0x8b0fd52b0c9d255252d426a892b80ee67a4a4aa525d76cd14a919f28f88b1265291245974929121d852b4c3b24d062ec8b24ce287a587e8ba9ca4aa526a891258aa52f90772ce919f34fa2a32bb4a94f56c27cba4a90e49916a53e65e5352511a44d147f14f1fd1fa2a4e831dcf910b3b8fec348d460ce92a941dd4a4e90ec33e59ac5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c195 : CS (state 11 0x3ce25067db598cce532be2d27) :=
chk 7 4 3 4 5 15 0x4d51f4f489464449524ac548aa168fa324aa94a6a172b0a34f4958abe47ca5e9ac945e9522f64252a4a2953d4aab440a3e21d4aa10536325694f95a7f151ed7ab9044ade47628ee4789094315598299069f1f27710f6294a9090e66accfe2d4419525e883525f23356695b14509669ac06168cb0c27ab0c545653d8ac7d2f0fd4a96a97c2ccd9a84cacd230993252956c5642cb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c196 : CS (state 11 0x3ce25067db598cce532be2d26) :=
chk 7 4 3 4 5 11 0x66a5e4d5a71f4ad2323eff2165da4a1528588f2dcfd2f32e3e24292a5ebb12615a9191d76ff2469f966979f24d4f913e09f62be56639ced971fb3a1c242bd4bf0e91a5622a978731ed2f5caf45c95a7c97abb26a7c99acb0a94c89f21d76b38f8bb4bd1950c4f67f1f4ee1e97 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c197 : CS (state 11 0x3ce25067db598cce532b9fecb) :=
chk 5 4 3 3 6 9 0x629155c90e5597621d6a66cd45c8d343a6e968ef21 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c198 : CS (state 12 0x79c4a0cfb6b3199ca6573fd94c3) :=
chk 6 4 3 3 6 9 0x6b54b5480b353d14a5d9214f52e8d88f46d9ad125e88893a6e88a9546c511a1468da2e93a3c97a42975eae427c7f5192e588bd9ea4315 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c199 : CS (state 13 0xf389419f6d6633394cae7fb2984bb) :=
chk 7 4 3 3 6 12 0x2424a67e26e5f0f0b926a62cfe2b2347c549162b8456633f232d143d1c254a512a8c9ad8a25b1548d3f4c46ad355a242cd6882d573152f448e6a0a77b9fb14151a7d2d8a98a332d4f82b6966d345194c49699a4fa251f1716d5e9a217a4aa828fb4d234b4cd9081ae3f5b4fc4b59a58a3e2e97 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c200 : CS (state 13 0xf389419f6d6633394cae7fb2984ba) :=
chk 7 4 3 3 6 13 0xd6870a551ab427e90c9d370ad9bc44a6a929ac54528934dd5a6892a8fc5d3e4448f92a107115365b21243174bc254834fa5ed14baf4c9115122975eac44bd2e6284451f4ecad2ca46a7ebd90a5c8ba1d4122ea0ac62ab9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c201 : CS (state 12 0x79c4a0cfb6b3199ca6573fa1e97) :=
chk 7 4 3 3 6 12 0x1215692751cd559b349f2e48b1627ea6a4dd364487eb35216882793559d1d3f4de7a0af278c93f09bb99128cc2e5e1668926c7e90a52b44fec326a2871751e62a89114854930c6a95a8a93652cc48aae67e156a526d16bb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c202 : CS (state 12 0x79c4a0cfb6b3199ca6573fa1e96) :=
chk 6 4 3 3 6 13 0x314b124a26a8d93ae44d62e5894a35662bb079a58455598bcd52126b314947f4382de0c1fa8a9e69690c2c1e69e7f9388926c2cdaa629fc43c2e6e22f314f5254dd272248c9124da965ec3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c203 : CS (state 12 0x79c4a0cfb6b3199ca6573fa1cc3) :=
chk 7 4 3 3 6 12 0x12f08997b14b3485193448aa4a988bb5c8315a70b2f8a6a5ac518a9d2e5124fca12b72f4b856d2f3f46c8dd2d67351425c893a04d126ab90d6c51763fc965e24f191dc89346420fa455123f8eec523c44ae546a50a69582bcd4d12cd7a0da7ca1c529f2a36292b5a8b331462a94b97ed644d5723166e8ca562d64b11 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c204 : CS (state 12 0x79c4a0cfb6b3199ca6573fa1cc2) :=
chk 6 4 3 3 6 9 0x833e4ad4542172d3157a2b4951464a90ec552c9cb12322c3595096352d2f1a33f11f48dfa9f9352c62b4f4c572bb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c205 : CS (state 7 0x3ce25067d465aeb1) :=
chk 6 3 2 2 4 14 0x47b1d1707752a468b91e59c0c95a06929668b8889672b11a499364b93a9dc0c446564949f81a040fb0324e4a41aa44f9fe57a571752c7420ca71524ea3c9f818ff3dc9f13b038ea2eb515a4f96b15 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c206 : CS (state 8 0x79c4a0cfa8cb5d6111) :=
chk 6 5 3 3 5 11 0x103a7ced2347ca7c5c26e0626692a95232ce2e476764ce6b67052d0e0640d392d5378ea5a16b1d5344de9ac59abdc14ec52d525a689ba9e9f9199e4ce6b3d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c207 : CS (state 10 0x1e712833ea32d7584423b3d) :=
chk 4 5 3 3 5 8 0x7f899b0ccf08d67c8c45ade0652c7fda66ab5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c208 : CS (state 11 0x3ce25067d465aeb08847678f7) :=
chk 6 5 3 3 5 11 0x27c2663dd2c8b26e069b9331855cbfe56a514f81a6eb51334dd6b6195e23f03599331536948d6b35 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c209 : CS (state 12 0x79c4a0cfa8cb5d61108ecf1ed2f) :=
chk 6 5 3 3 5 11 0x13b26c3fca6a6ec72be966596b5d05c95292a94529a64bb0dfa5acac5c94e8f96ab794b48e0299cd409fa8c954d151534afa5c054a5aa6317 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c210 : CS (state 12 0x79c4a0cfa8cb5d61108ecf1ed2e) :=
chk 7 5 3 3 5 13 0x4c4b348c535175c9865996e27c2dcca3ebfeba1858ba56b931c8d24cda40a942dd4a95b3caf05289d7ed9d1f689fe33c52d4b3313e5ac8c9cbfc33d3b2747e0616f9ca5216fc2d2e6e26f4b99a3ea510352cc427cafa5ace2e123a7c0c91bfd3747c7f89bbfed28f8af91ad66aa3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c211 : CS (state 10 0x1e712833ea32d7584423935) :=
chk 7 5 3 3 5 16 0x14a2758667a7b0311a4e8136a5b1cbc45d4a22ed328cb529c6196a53bde96294b92d4a78dbfc488a72348b152a352c0c52cee9a534a34bc7fa069d46caf14952ec6a1bdc4fcf64629a536ba9ed2ca58a6a95ee9ec0e62c50c314b4f2d65e2baa1ae45ca9c13e5ec325e5398ec51878dad5ff15 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c212 : CS (state 10 0x1e712833ea32d7584423934) :=
chk 7 5 3 3 5 16 0xfd05b9530331d2b45e6291a5ec5123494cf81ad430d8e59c5452d2b3de9a63a0245c2bea7986f752d5d9ba8624e763dd9e33e53039285998e5d166872a481a2e4183b20d5240966a318e6795e53936076a92ecbcb8aba6790245d0e263034dd2726e93a52a7a8f174ed4614e5e47da5d74ca93927ca962caca5a571797d35fa0ff5b54648eba99b1c29d3b4a52597cac80a4a57a5693c862aa5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c213 : CS (state 7 0x3ce25067d465acb1) :=
chk 7 3 3 3 4 14 0xb948c40d1f2bd2b496462552549d9e2e566fd24e10fa6c852b31d5b1512529d4548d5e4548a91697a46a77fb5448d273fccf3de564cc8b47ca781842ae4a759c74285fac329a3fcf79594d81847943032be3ab5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c214 : CS (state 9 0xf389419f5196b2c19721) :=
chk 5 4 2 3 6 12 0x8f902b5048e4e48d5b7fcf4254ff9e9a7022b68a3fc21e93dad794ea5a46942c34ce62d5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c215 : CS (state 10 0x1e712833ea32d65832e40f7) :=
chk 6 4 2 3 6 12 0xab5c986a6a53035252b4d49e91a5144494f5991ac30a755cc66ac524a88a62ad12e40d6e4996626aa90d24095e49acd6b1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c216 : CS (state 10 0x1e712833ea32d65832e40f6) :=
chk 7 4 2 3 6 15 0x8799e5aa57110a7a57297ea6a4d62a5a8bb10ea72d5aaff13e4e94e5ba2243b0c29cc32d5fe274d518e53a561eaf1fa515aa9689512a6796b11959a3271aa0a7559868d33d2529e7fc4433c9f4dd8627cc3255fed54c6066888795d7fb15152768f9fed514e45a2a6acc66b3d2ae33e069bc7447c30d8a5abfd319a98e4d5aa16b358e93b4c41ab35a5bfd1d34e572f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c217 : CS (state 10 0x1e712833ea32d658329a31d) :=
chk 7 3 2 3 5 12 0x5b9665166e38a9abd24698966ad0ae96a9ad2e1652ca70674b54a5a93ab38b8679fa2767655d9e4e4d4b526ca5274a296a9c867a966a9ddd63ea3095a6b0143d7a13eff29da621e9b17a4694aa74ad8643d6a2aaa6af4b545cad5d89b8f68794e9da56a5021a3c6b28d4aad63cbc40d7a40cff5aa1e92a6b3d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c218 : CS (state 11 0x3ce25067d465acb06534638fd) :=
chk 5 3 2 3 5 9 0x4c453b3c4facc2e4c38b99e4da3ea318a43ccf49ca7b2cbc4ba4695 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c219 : CS (state 11 0x3ce25067d465acb06534638fc) :=
chk 7 3 2 3 5 15 0x9b30d0f14b5469a26ca72749520e46ff2068788d93aff43d1b290ff4ed4a9887fa9c7b87b215fe87b0c3daed1a2624e45d52b0d3a275662ed1b43cb39e8d34ec8f9564f89b2948313752a3da64853d4b833ce31f27a4691698a9d76ff2624c59f0b262a7c3c4f99e538a527c50d2ea72cd86f75ecd497867af52b515860f72f4cf52d366293cb44ed0f528a6a8aa540c59c3d862d57730e4f25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c220 : CS (state 11 0x3ce25067d465acb0653418ab7) :=
chk 6 3 3 3 6 10 0x12514592c0d490c311a51cf5258189ba2d2563ca446aca1e4a33dd16123b293f3d10aa294b4953af47bc447ea5a4dc2054a59d15864b5fe25296d2e4e3de6317 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c221 : CS (state 13 0xf389419f5196b2c194d062ad98eb3) :=
chk 5 3 3 3 6 11 0x9515e5388922d464ed2a968a31b481d7480cb4d23d9314ee16a5053d2e4eab14d36a5a92956f7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c222 : CS (state 13 0xf389419f5196b2c194d062ad98eb2) :=
chk 7 3 3 3 6 13 0x2da95ef4510329f3545d4b314ec8ba669dc9c3fc7fdc5112be7fd36960b9a6d149acc4ff7b8a687ed3573314ecff97cac26a951e48a43dee45535079979eea5235115c80cd355e1294553522a54359762a2a53d91b2f08d22bdca5a8dfe125b1a552f28e4ea714b45d354954a88a1646897a949f21c8da7881a2e53a945e88b29d4b359892f12f52c96764ee4f37 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c223 : CS (state 13 0xf389419f5196b2c194d062ad98cf7) :=
chk 6 3 3 3 6 13 0x1319a93553a949ac448b916bd136040d3a8127d459a97aa7528a73d892a4e3dabc9aa6e5253720e4e9f10f0f59845d4346cd662c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c224 : CS (state 14 0x1e712833ea32d658329a0c55b319ecb3) :=
chk 5 3 3 3 6 11 0xa72d49dc3c27e965ca6317024487a2c2d1110f275793e9e88da9d3721e1ec3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c225 : CS (state 14 0x1e712833ea32d658329a0c55b319ecb2) :=
chk 7 3 3 3 6 14 0x87a6c99c7d371fe49d0f61a6ea70af46d4ea185e93e8f04794a792a487a1b0e1e13e5ea8aa72d63e0a35293e53853d2e1e9eb0e6f350bb2554e11b98a46a74ec0d74b61a773750dfe04553a62bb8fc0c4f842e9a9f61830e9a8fa1a3e0a34be3ebbad84ad6cd349cc317693cbd4e1471f4dc4f89f53aee4653451a5f354b6631715e45d274a885c7e5e0e6ff17aaf22c8da2e69cbd872b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c226 : CS (state 11 0x3ce25067d465acb06534188b3) :=
chk 6 5 3 2 5 16 0x13714a2fb1757b54f747c96cd4057d9cc4d6e2e9199f4b9aa5aa1896a8c26d5d67a46f79b8a8a8e3e9ec7496a2e48ca2c5daa0a54095256d152d50d554f63b271274742957a8ead59e4856f3b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c227 : CS (state 12 0x79c4a0cfa8cb5960ca6831164ad) :=
chk 6 5 3 2 5 10 0x12545c22e2e6993e24a6d639531d11747d035d895bfc8f49c874dc4bcdb1d63b542474f4bc4753d4292aa7b29236a8bb11ec729cb747e2abd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c228 : CS (state 13 0xf389419f5196b2c194d0622c958a7) :=
chk 7 5 3 2 5 14 0x1493f4176a534cc730e2b351176184f91643a95764a8619f44aa6ea563b5446cbb978bb31d1b7f93d25e4e53c8a8ff429a48a90a7d0c71ed0a3eae5467b89a9818abfc93a952abd0694dcab30d4a6791a579764d4cf14b25d8f2b176a693a79978c74dd352dc52a6abd2d5ee3dd2f4de7a0854d69e9baf448d1f38a6eb526ad5275471d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c229 : CS (state 13 0xf389419f5196b2c194d0622c958a6) :=
chk 7 5 3 2 5 14 0x959fa9aa3ea523e1515149752b3cab2bcd39592b50d374be2e5c497a94af9a87b92b47a958f1d14ba68a57e92a9e8a1bfc47b1c63abc25516cf9a826d1690d0eaa554fa12f2566a4dd0c4acae2a1bc7d4563ebd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c230 : CS (state 8 0x79c4a0cfa8c35e6315) :=
chk 7 2 3 3 6 16 0x12d09f4fcc39a99280a352915d3293696869b0a428084d42a4aa54f46393609f1949546a368b28c4fb1c5c946508a352b0e6a07fa1e9f3f16b52b1c529872b9482551aa9a089f59bf463a52aca5e528b5a6697b1c51c5d217fab42e65e51851cbd8e5985c94f63cbc3293644a8c3feea99a57215292f28cff45d212cd5b1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c231 : CS (state 9 0xf389419f5186bcc62917) :=
chk 6 3 2 2 5 12 0x2da8553461ca45cb3449d03b3a5eada3620693be55a4053526481933414bd9b254ac5d5272559a7fab32d14f59d5f47d5b52a6615b22cab9fa86a59091b97975207254d59b1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c232 : CS (state 11 0x3ce25067d461af318a45a3aad) :=
chk 6 3 2 2 5 12 0xa51a2598fe54cfc1d5a2549469083cb44a95b99628d214b4a950d8eff15729454d2c934cd437f89e9eed32a543a780ea52a2d3eb9344992de7e53d6b544a92de3f0323e2a53e4694aa19265ba7ef9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c233 : CS (state 12 0x79c4a0cfa8c35e63148b47558cd) :=
chk 5 3 2 2 5 8 0xb3041a84895284ecfd6e16e4fa2cd1495730308d5c94a55a4a59a8301 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c234 : CS (state 13 0xf389419f5186bcc629168eab198a5) :=
chk 7 3 2 2 5 14 0x14b4ac234b75c9429f0429dc6528c8b225724caa4235355c932449522252b29e422e546c729a9c9322e85f22c834dca7054d3742b907fada56c70d65d4992eade42d10c706750b0ca912b69952b97b96e1525bae49b07fa8b451f51889a193b52d4390c0c575724486394e8d995259786192f1951f1c912b951bf44be7e13645a76f750d1f4fd2f548619669dbdca5aae4e966a39a8c30992dc9bc2cce4301 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c235 : CS (state 13 0xf389419f5186bcc629168eab198a4) :=
chk 5 3 2 2 5 8 0xead1494b92148d11ba79357f9338fa8c5548510aa761822e6a8d24c9f5ca4b2f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c236 : CS (state 10 0x1e712833ea30d798c522d1c) :=
chk 7 3 2 2 5 14 0x2a2f74fd8b352cccd2b29485556e5555a29c9b27d8af99e8a52e48d14ac52666a4d68219735325414a56b92c0c1034fda24a992c52ce521034ad2fa6a941376892b554cd045292a59ca5fa14ab328264ab32b96847d9253d4ba6a53032d2a8ab68092927d9b3f9291f27c92b34b90a76894a92946264a359a821532f61bf46192a62a82ff9ac6ca694d1252e66b03669ff21 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c237 : CS (state 10 0x1e712833ea30d7984062f1d) :=
chk 7 3 2 2 5 13 0x42a2a46bf4a898e9ba9a5c91a57a949294f089296975b2b6b39aa9a2975b9988926a99a36a59ba8c4fcaf9a8a59b85597686ae83f95e51a969b2111b528ada9a53a951561a7e0d645a958e2e55e27cacaa2c33453f5acbc15e8f1428b24d4a448a5a693355a8224a5ad0566cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c238 : CS (state 11 0x3ce25067d461af3080c5e38cd) :=
chk 3 3 2 2 5 6 0xa509127d4f4bd4b25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c239 : CS (state 11 0x3ce25067d461af3080c5e38cc) :=
chk 7 3 2 2 5 16 0x14fa692aa55042e5120ab46a1d59296214a331d5657c8d8a0fe57d2c53539a59164fdfa9f5287e87fada94876194b1516398a57d6ca198b3f9795b30d6648c8b2356b3548427eada7d2f13b239a85aace822c34b27f2f5069b2504be9ac52d69e4492a2d489255921e49528ca7a4a93a6a9f1129aa9e93a4ac30a794caf28c89a6a3f2f52845a8c2468253d432be6a2269b4b28211363a6cbd1b15 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c240 : CS (state 10 0x1e712833ea30d7984062d15) :=
chk 7 3 3 2 5 15 0x141324954bd1d0ba99cd32bd1db3a7e61916116c314b619785394a5794645b145792a51ae451a5e93b0c4f52e4594657ad53f3527e27e3a30c9f25e5ba7e8b26d255292a9ec849e936205fa8e93d1027d1031d26d6a30d214d4204fe5794645a249b4fd2552acc414c9266a549541476464fca34b51d939354fc8b0cf614741a6b2b0d3e5ec7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c241 : CS (state 12 0x79c4a0cfa8c35e61018b45242cd) :=
chk 6 2 2 2 5 10 0x4ec3da675f534b28898289f22c891954ab70f7430b54dcbc2c3253460a9ec9cac84fe679daa9332ae86ae95b1feb72ab43a6842cce7b1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c242 : CS (state 12 0x79c4a0cfa8c35e61018b45242cc) :=
chk 7 2 2 2 5 15 0x4f9869fcd5654bc6498e3e95e5c8b32bcc70b34da9b7727d4a27ebb9ec9f2e53a5b94322d354fc4ea7d6a2469f4fe4e494d12d65e4d49bc6c13b6352e6b2f50d2761c149b96e9da869f93f52c1377fa6933332f21865592f51aa49b146b799d6ca5a6a23699aa8b74dcdc9f8fea5a06554ab93a6657d0d4a26c99cfc4dcdc9fa6f550ba5595e4c937435ac744ccd18e9933d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c243 : CS (state 12 0x79c4a0cfa8c35e61018b452411b) :=
chk 7 3 3 2 5 14 0x5358b2d5b4fd13d5056e53d1f51d5661c14535474be5aa51475051f82a4e30d4d969fab30952945291ac55588b05345a82ab24652a6d6a2834d2ea22d6b1d08945b345a99b3d5b8276a23464e5bc14fd32426d9a4e8fa9392a64d042b7519289b5a95b13ab72ae831d1fa4aa82995992f255533f012acda0a76c914f52d364a13259d067a0b39da832713d67986a6d3ca516a4d9665bcfe3b03 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c244 : CS (state 14 0x1e712833ea30d7984062d149046a3f03) :=
chk 5 3 3 2 5 9 0x52a6d3f62cd413ef79ac95413342d499a085ba6e66a1a7f1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c245 : CS (state 14 0x1e712833ea30d7984062d149046a3f02) :=
chk 7 3 3 2 5 13 0x20b2d3f44752d4f92d5051d9193267d7462a3a5585ca7d1d9d9920c69f6589b1327711d4b49d519322e556d11592958a659335ca7eb615f5723a82c9d9f35055a349b2958a5c847536b520a23ab54baacb7688c5475533f093aa296c167ea4a72ac8d13f42bd27829467ba7e6a25a93c149dc9482cd68219e5b9564c8972ad9b3f4d4334999fbde3ab3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c246 : CS (state 15 0x3ce25067d461af3080c5a29208d47a3b03) :=
chk 6 3 3 2 5 11 0x4d84da96a513723a7ccc65c9ca793e4b8cf3dc9d5a96ea69673b13e5b91a0b3b4a46f72756b3d13e4b94b4953d5989927c975a866a2d6e335373f13fa5899926a514acf26d9b43 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c247 : CS (state 15 0x3ce25067d461af3080c5a29208d47a3b02) :=
chk 7 3 3 2 5 14 0x97956b92dc27f4d2660a5193a11a939464eae59a4dd2f4ec8b08b5bcfd4a4bc4bccc8b06b3885291b2f2ad165b8ff3f27f275ab44173512be5e2ea7b98c8b4fd2f15520a7a4da7c2052f358ab23546d15a88b14bc793a4b66e45a8caf15161bdd4b3512525cd15067e9b84ea7ccf27ab59a2a0cfc7ba7b3593acc2aca7035aa5a32f26a9fc9d331354fe9645cdca5d0d4a0d19fa95332ad9ac7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c248 : CS (state 14 0x1e712833ea30d7984062d149046a3d1c) :=
chk 7 3 3 2 5 15 0x14e5796a4d946c532c3153a4694eb907b4f946135235ee93a7ca5a4ea326d6a5394b27b27558a59692726d3f5bb4427ea5b44af1f499488fe156f728c7f3d89f1ee4e53acc3dc7f53e966589ab452528f4f49d564954ec7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c249 : CS (state 11 0x3ce25067d461af30804962afd) :=
chk 6 3 3 3 5 11 0x57d47a594659d4b9da7af92768dd944f5f2b2cbc5267e53e2e958a92d2a595f5d97ca45853d628915692b41 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c250 : CS (state 11 0x3ce25067d461af30804962afc) :=
chk 7 3 3 3 5 14 0x14f08fd752d2b4b558cfc55ab69fc5c4f98e9382d9b47d2e49b29ab52b44db4d632b12b26e9a2db2b23e9b52855d0d3327d3b5044993e4dcfd5b211365c92a22c955698b3d25e519369e92a146a94f4fa0c722e5e3cb14654840c597a475db092f30d36959f453e932d49d4a0b6b267e8b18a1e56e648ea489265292aaf1214384f9795658b1c4be7651eda8f956a3162499925b94a48c9d5af9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c251 : CS (state 12 0x79c4a0cfa8c35e610092c522f23) :=
chk 4 4 3 4 5 8 0x2b6af34e96f940d1b14f27e96ada3763 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c252 : CS (state 13 0xf389419f5186bcc201258a45e44f9) :=
chk 7 4 3 4 5 13 0x6e9be467e57ace65ccbb2b49a7828c857eacc9b941b3a92ad2db6125a94ad34fb78b398b45a9b6d49e8f4b093a59625195e2ce4b69e579474b486de8faac4bd8e1623c98b634b45b98a3fa8cafa5a42079a59629095ac79fd6c6288ed2d2d69a4f2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c253 : CS (state 13 0xf389419f5186bcc201258a45e44f8) :=
chk 7 4 3 4 5 13 0x14ac50a79de52b08b31fd0e2528f1fd3551b0c28caf4ad669fa7c297699a8cd9c893d2e86307511699b956cd9fc7429607d519aeb74f0c730c9fa5cad4b2f15a4e93e1f4ad5199a4ad0416b6f3fa8626b4b26b511be9e2b53e8f89aa9b5147d2926b3714fa8a3f43528a8a6ab085287f59e0c5994b6fa794d4a6874b056a9e8ba5859a2e36cd9fc0c27ed6a18b329556ad8296a32734e5711 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c254 : CS (state 13 0xf389419f5186bcc201258a45a2327) :=
chk 7 3 3 2 5 16 0xa694729f9b18ecd4b418ea794cdb6b50c959f827ca74d909f20ee7125566266a1c84c718e4894696be55aab28690a6a5a89f4844acd56667b2c27cb51ecf92ce9a51cca9687bcfca6c844c91e49946f956cec698589865ad352d282cd34e8eb3ad22d4a9126599674fb36a32b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c255 : CS (state 14 0x1e712833ea30d7984024b148b4464d1f) :=
chk 6 3 3 2 5 9 0x4f42b56652bdc3de6b335442cc4fb14a92e5ee0a73b26d5e2e4a7b1466a3aaf55cfc9fa424d53ed3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c256 : CS (state 15 0x3ce25067d461af3080496291688c9a3d2b) :=
chk 6 3 3 2 5 12 0x1534709bd3ea29ec0c30acd574ae89f57d9a54c76a25768ead9519ecfcb6a8e2ac3369b3f3e69e2d59f3313b9191d15d9fae54a4158ad3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c257 : CS (state 15 0x3ce25067d461af3080496291688c9a3d2a) :=
chk 7 3 3 2 5 12 0x20d4f13e4d8f915b4d27ccfae9674a67e136834f69f3b2a2b1a76a7a7f370c59a8834de06908549b43693eb506953d3b36b1454ab49d987039f89f9ee5596ead13d2b5ee52b15f227ab526ccd14f4f67665c0d9f3329ea192d7c93726f51504334c52a6a22a279315969dd3e06474af1fca7aba69a525768eafcec59d47c2a5a5684ce163aab50e7f23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c258 : CS (state 14 0x1e712833ea30d7984024b148b44236fd) :=
chk 7 4 3 2 5 14 0x16f3f2943db254705967b4f1515a55ba59573f59a06a3ca45a54956c66ab73f25567410d352c6169655accad3449bb34a99fc74a881935ba7a7eb3a094a2d34f94a8f2b2966785453e8ea82b39b826eb34fe163ea391fad94b2c33b4767f35 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c259 : CS (state 15 0x3ce25067d461af308049629168846df903) :=
chk 7 4 3 2 5 13 0x2feb1c9c59d2d7731e4d95207f5994b5131696295a74f16d2ca2a541a898b4f4d4b7a581ff1ec327cc921cb769cfc4f93fa0a531f054ac452cb1b4acaa7a94c9a68b1ade824fd635a45999252d366b370b2d469f23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c260 : CS (state 15 0x3ce25067d461af308049629168846df902) :=
chk 7 4 3 2 5 13 0x12d505471412c59aa892ab31518ea823d8b52dccf4d8b52acd32dd234f8a5618a52744593e27586b70799b95691a6c950eea8a823da8e5592b2759cfc8fa4e2972747c8fcfc8fadb5b053dbec2b1cdc9b4f86693a4a932b3a09272deaaab6a0963a8cdcb6cfd873519713f4f629a609f9ed3541939379a9412c4d32ae8f2b29a1a3414ed4d5b826d3ea0b354d9a93f51da721 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c261 : CS (state 14 0x1e712833ea30d7984024b148b44234fd) :=
chk 6 3 2 2 4 11 0x2a22ae7eaf2769fc9cd309ab3cb727d964d94394a7f031277c893d3d8e5c814b4b94d7541959a22a2b4a834f2731f0d12b6a2a096e14a679a2b3142b72e60a2cc8366cfe071d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c262 : CS (state 17 0xf389419f5186bcc201258a45a211a7e4760743) :=
chk 5 4 3 3 5 8 0x66c7f0e8357d4b0fe589524c94b165a5d45395b9373f1065a9994ad4a14daed459a29562cf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c263 : CS (state 17 0xf389419f5186bcc201258a45a211a7e4760742) :=
chk 7 4 3 3 5 14 0x15b5f2cf3313da58a9b399f3b2a32b2969ea4652da64cd35a8923536822673b2d6734f0d3294a1a6aaa256b5cf4a54d6a29c85694eb3a0c9c4f9624ec546bf2b9394f9a8b52b4b1549a603facc5723f06b7acf4b4ad865ac24cada5893106cd2b47945d9d6e2dcf915f669872b2d5373f29e2734f16b332dd3629eb3b5a7f1f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c264 : CS (state 16 0x79c4a0cfa8c35e610092c522d108d3f23b02) :=
chk 6 4 3 3 5 13 0xb5294a10d5d2e4e9195647d36f7102af22c30d3af91439f8b9698b35a4a593cac50aa2c716e6985ba6493a5ea191691946a5146b5a8a82d1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c265 : CS (state 16 0x79c4a0cfa8c35e610092c522d108d3f2391f) :=
chk 7 4 3 3 5 13 0x1492869dc85510a5a7855ad523294b1a894190bdc2d4b14d93e3d8c52e5564ed872d6ab48d5f3f2422e5a2d31356784fa8ea0aac66cee7e29f61505f3270ca19ea72ce6a3e6825dcf95683cd3d4191a5226e2c3335469f2350c65ca4919525a96666cd45456691d053f4d893d05294d4a7be494a6a4fb3ed703 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c266 : CS (state 17 0xf389419f5186bcc201258a45a211a7e4723d21) :=
chk 7 4 3 3 5 12 0x335a257cd450dee57a6c5897257b4c13eb12bda6a1cec14b4d7b99550c26d625793ed39dcac2cf65a5a862e55526e9de3465a969dd342cc9f3e94252932cdb086d2842ae7ecd688b3d3433cf9bcd1e572727695a86167355043f93f3b9b92b09f9dacea1a574d3e64e286b527695c9d9f03 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c267 : CS (state 17 0xf389419f5186bcc201258a45a211a7e4723d20) :=
chk 7 4 3 3 5 15 0x4dc9e9a26794b4f2be57e76678cd4ecb70c2da5a657cf535a7961a382798eb2d3e5f4b2764ed4f2e66a26d8a5b8b726da6639475786755cfc33caf2ac9eaf73f1a6c2d1ece9b87d56d479dce42d56797a8e9babe6795e2ba28d9b854f49f9f69f5127e9dd0c7b9497c93f53d779593f146a515651b158e2945118a5bd85a253ea32d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c268 : CS (state 12 0x79c4a0cfa8c35e610092456573d) :=
chk 6 4 3 4 6 11 0x12f0b3b4e4e8d8af46cd322ed6a59592b48daea9c589925988b5753e4fd1b88ad419e4696305508c57c87cab28e91b3f45a5ec3172445356289f3e55a3e5925896a484c92551733 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c269 : CS (state 13 0xf389419f5186bcc201248acae78c5) :=
chk 6 4 3 4 6 12 0x57926f92945787f2e46b4f9361733f172648de55d3d162ac528faf9135a7a4e9f538a114245a7d860e2a6cfd275ac145a936948fa326ba0ab82a53497e90596a541f3694ed59a6a532f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c270 : CS (state 13 0xf389419f5186bcc201248acae78c4) :=
chk 7 4 3 4 6 13 0x14e6198e1f52b053f4b50639873f46c3f69f4b828a5c15629087c93e10aa75885094b6146c14415292358efd4a94b2c44f91a8da556b4913e444f927c3f6968d4a82958eaaa7f119086998e9fd84f958a5e5aab49784592ea524c49d4ab311a5aab29388d9aa7e0a11a5acd6224142669de25fab68b588cd52a49c93ad4950bcad55daa986b6c46422cc9f2544f9664ac4562b9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c271 : CS (state 11 0x3ce25067d461af30804922b2a) :=
chk 7 4 3 4 6 14 0x5652f0a72a4a52bca36290516b629431b5a9729f2be9693e157335184f6f6c92dcc59393d1c53b5055ef909f8282567aa75043eab4a57c8a52d5419a85aa8305283352b636b3054a82c52e4b33e84d53f3d2c44d94126d67055acfc9f85c9f6ba173633fe7a2c4b727c3e4de3e96a9f9d44a9664fa955b210c52e469a869fab55717 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c272 : CS (state 11 0x3ce25067d461af30804922917) :=
chk 7 3 2 3 4 13 0x9a96b332721fb5996a429a8fd12db6a82c52e55e2c52169a3aab18a5c87ca82c523e959c8a5d26524e65e2e456e934b315230fd27e926891291966cd4be6a52459a5449d333fe92cd30c7f93e5791166891a56b2c52c65a3463b2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c273 : CS (state 13 0xf389419f5186bcc201248a45a3b3d) :=
chk 7 4 2 3 5 12 0x1754e6be1b686abb2d6b20a56951aaa6668be440e467c9a3352f6b5a6668a6f3f0f9568b13fcb9132cdaa98613244c448d14ea1a7f032e2b91965ca7f275a94326d5140da216945d053312381a22b53466a30cab0ce3ea86aba7eb52aea5a7ea108da6ae4d323669a7e4cb460b2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c274 : CS (state 14 0x1e712833ea30d79840249148b476792b) :=
chk 7 4 2 3 5 13 0x2427b888d66ba24303446eaa50ab54a4281ad4fd141469fa69917054d463a4e14e49e6e69a949d3c8994dd336696a3fcb53e56240c6598e90bfca53e5110cb889f2b1568a5485053fd352a434bf5112c573550ff2e4932ccf956875669035287ca7e2ac46a96b6c32cca0ab28f916b98292126c52edb05152469370349d515aa6ad1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c275 : CS (state 14 0x1e712833ea30d79840249148b476792a) :=
chk 6 4 2 3 5 10 0x1034d49385cc14cd2d67e99943334ad4ccb55053f81d5416a979993b4fc9b2cc9fae4b582838a6e06d1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c276 : CS (state 15 0x3ce25067d461af308049229168e44656c5) :=
chk 6 4 2 3 5 11 0x2ad412d93efd0b65589ba2cb59ab3559156116a548d4e27cab5aa8305152558a9a08a5336672d035a7c95449332adf29182aeb3339fcf45c94e55952529f2c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c277 : CS (state 15 0x3ce25067d461af308049229168e44656c4) :=
chk 7 4 2 3 5 11 0x29a67a2c27cfa6187d2356a2da7d4a91656d1f69c14829514f95627d4e61bf4116b93253f4a8ab2342553e5b586b97e93f2cc46aad3308d4aa6ab96688d13b4685cc1533a1a6a95276895acf4234994a8ea528136a8a4f2db0a7b856696aad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c278 : CS (state 14 0x1e712833ea30d79840249148b472232a) :=
chk 6 4 2 3 5 10 0x4c96b3d504a917d5a84f9f60b2105d52acd9ebe43345adeeab95629e664ce7f3d7cb144a8996696a03da7e7eb52942353ea76284fd6c46ad57335 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c279 : CS (state 14 0x1e712833ea30d79840249148b47220fd) :=
chk 7 4 3 2 6 17 0x5ad472649f4bcc92b657a8f4127a4a8ff32547a0cb45696da4a7a59ca461a4f3502cd5e51d2499166d109f5985794ecb26cab265f2958991a25c933599fa763e65f3d82897b3450a6749091254994cca17ca7f3d0cd2ae4e27ccd8db445190a538cd237494f51a4bca352ae66a9c867abd1b28c296064f65625566a7266531f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c280 : CS (state 15 0x3ce25067d461af308049229168e441f92d) :=
chk 7 4 3 2 6 17 0x12b08ba7a825898609f67986919a64b98e46a9446d1aab255a208da7a6e7fa8f1b628d131459c6e7a9387c94aa1324b14f4c518b412567ca645587f264a352a4e3891b49d3f2956e4689b2ad8a4ab463f05 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c281 : CS (state 18 0x1e712833ea30d79840249148b47220fc9647e0b3d) :=
chk 6 4 3 2 6 11 0xb5264a3a86a08b32dd3216ef926eae0d499a8c0cc28c9274b116255a14b7544997cc9cbbc6c2c485544b7b58b52e4b30b6b72d65ca15a2a78c9adcc92d5333f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c282 : CS (state 18 0x1e712833ea30d79840249148b47220fc9647e0b3c) :=
chk 7 4 3 2 6 12 0x192710c52cf124ea9c62ad499156599855a93224ecd2351b34d3f5bb44316ba27427d8a8d3890a2357213f53f369f4bd6a4c85aa5c56d3f5a89f59972cd68cd4216aaa4aba10ab14bc9f2dcb95a95d4c9432e67e12fa193e699f4ab264b712b28c9b4f9565b932cd68c845a89a9a73f0c6b32dd721f25d6282ea34ab2dcb31f293a7e28c734f92e46d2755b35a22cd3341 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c283 : CS (state 17 0xf389419f5186bcc201248a45a39107e4b23f04) :=
chk 5 4 3 2 6 11 0x135056ad47cd565262894ad40a57b8f79e946f95396ac52e66b03 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c284 : CS (state 16 0x79c4a0cfa8c35e6100924522d1c883f2591e) :=
chk 7 4 3 2 6 14 0xb52b73553cd115da4ca434d2f50eba6895e5767ea5cf440d8a3fe6a598a6b155b29a30cab44967412b2b5aaeada8f35175186559c4b3b68993153566ca4ab9474be6a27cb1504c39385aa829f30cab29d8a25e4fe4da73d82c6c264b18184edfea0a9a56c9f3dc939fabe578cd67db41fe067ba9697a7e5cd0c57c5ccbc99aea9a4eb4ca3c9e0b21 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c285 : CS (state 10 0x1e712833ea30d668c963acf) :=
chk 6 4 3 3 5 12 0x23d8e9b94e93a1e4d839e644fedb5d1435994e4da3f518293747c9b51a94fd030d32fd2949b51a1e9d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c286 : CS (state 11 0x3ce25067d461acd192c759cc7) :=
chk 7 4 3 3 5 14 0x4ca5e792e4a31299583920a518ca3b91e4fa05225c91256887cc51749d3f48c98a469fcdd2b4cb342575134d1e29d2734d2b35a6e544b749c23c8b27cab40c053743d9a4dd2b34ca712759d460a4dd2734d46a5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c287 : CS (state 11 0x3ce25067d461acd192c759cc6) :=
chk 7 4 3 3 5 15 0xb6274ad9ba4ecb2ec3f66a4052f4ad4a51859b357669c5c5c8793e4a324d5a5aa0a52a9c27a993c8829462ea5d20a6da0a7298a449b1234c5222623ba45412261e938898ba644193148caaad668ea48c8927c9b3e56a47c8326d272364dc3d0128647d27536a30512759a6234e3e4da8d4ab7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c288 : CS (state 10 0x1e712833ea30d668c96390f) :=
chk 7 4 3 3 5 17 0xc52744d58a4ea8eb308ba6e4e98e9f27ec311f5596b639a89b1695987fa796a9f8284faacbb4c8919495069e9f2ac9fa464fd17a7a64409329fca56ecd33c282ad30c6589f5597645d1f4a56ecd4ccc44d9412ccab1234fadcc3a7ae4082c39493a20a9f23c94adc7b2ac558f6c76695aa516765a969a8b4d8ca0aaab4aa305264ad0819aa7566122cb67866cd54b27 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c289 : CS (state 11 0x3ce25067d461acd192c721d17) :=
chk 6 4 3 3 5 12 0xf94bc63828f4b7cab4c55b8ad27497d353552c9c4065e1b4a77b946146a54ea5a2dd4729d3528d2f7eb0cbb2e43f4ad2e8c72dc50eda95c069a31cb730d379489931e6acd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c290 : CS (state 11 0x3ce25067d461acd192c721d16) :=
chk 7 4 3 3 5 14 0x9f294992852f638b37bb3413ecd254a563ceccf15f4bc97b3d4a0f7a6a7e59cec1b54a14b3f2dd9b270f79599653b3e0b212be0b382d353d9f9f229d4d51e9e53c4d89b8a52a5664ed3cfe53893cdd3e98b0dee1725b84fcdac327d2d93a94529f2b5274599724d94f61bf49acc59f1b20a569f225e2b652a093b034d9415c8d3274ab2ccb727d2d2b4f95285d9361464c93f05a0858cd30394add9b1f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c291 : CS (state 10 0x1e712833ea30d668c9256cf) :=
chk 7 4 3 2 6 14 0xb69239ea6aa7847cd28d06946cf5352429aad429d3546d1abd31dfe18e9b94f21137aca9f1b28650a5d86237350a7284c38dcf64f0513e498378a58199c19dfe8b538991176d4d50b9b8ff1367f9ac790a52d69a38c152e4f4accfd512f45ecd49d2649f93aa8a964e0b39f92e5388d458a7a8a953563c7447d1d42d7a18eb32f446d0b5b5359bb0c24c2faf4cb31cc325ec254c9e0b2d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c292 : CS (state 11 0x3ce25067d461acd1924ad9cc7) :=
chk 7 4 3 2 6 13 0x8354bfcb329450a52a72e47f91a66866967357ea5b17082966a52b4b93f4c3478c320a41567279f92997c2c186559428d49ccd294938a69767eb38282a54b0596c849785d1414bde4a148e0a1424caac8f234b96690134d27234b929b031729dc2c42c994067e5464e2a27f42e2eb308b93e6b54527a6932a7529593fd232cc7f973552a21327f80a167fa955b1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c293 : CS (state 11 0x3ce25067d461acd1924ad9cc6) :=
chk 6 4 3 2 6 10 0x5690523c52a3f275ebdc93a9d1d0a553ae42ac9f7f8b37bb2c25ca727f278293f4bc830a58192ea728aa5a6b372a29e93d9fc9e3a135a3a0a8f08d214bd3ca9e363e43f92e25d66cd0fd53cbe2ec3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c294 : CS (state 10 0x1e712833ea30d668c925531) :=
chk 7 3 2 2 7 15 0xcb25429df259b140975d94a5cb361e8b9fe13f0b3fca75ecd419b0394d14919234fa5e26c21ca7234974daecab0adaca4666b2c42912479324693648addf2a2887a364b94ebb14ed30bb87b2c4297a66ace6afd14a0a55bb355916f41859ee42dfb2d1035294e9a86587f224975b9d412f75ada06a504cb2e1f35668a52eccf32d3597a7b1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c295 : CS (state 13 0xf389419f5186b346492a9847e3b3d) :=
chk 5 3 2 3 5 7 0x5396e56c0c7f9375ecd42dca78193f87ad49484d922b717669af53305 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c296 : CS (state 14 0x1e712833ea30d668c9255308fc76792f) :=
chk 5 3 2 3 5 10 0x13340c4051a5a8aaa5dfe2f438aaa9f53853d3f5b8baed3b10553a6ecb15baa90353a2ed3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c297 : CS (state 15 0x3ce25067d461acd1924aa611f8ecf25ccd) :=
chk 7 3 2 3 5 16 0x4d52f0f09aa352e91bfc4f81c51b5b2b51e3b83595b4c9dc3892e1fc977fa5a9ca828f15a0ea45562b7674d896d444a6b691d15414e53b519231274b5295060a912b4a54e56650459af345554a35c828eb69b4ee6eb709ba72f948d2d122b35b89aaec7f21e9d2b53e20a9f14150d564c93e46c3d2e2de4ecb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c298 : CS (state 15 0x3ce25067d461acd1924aa611f8ecf25ccc) :=
chk 7 3 2 3 5 13 0x652e4ad2d49b137859364ba060bb012e50b25b374ed6e69a944ca167f899d65414887fa660226c5b95669a44e25c84dade6e4dd4e12228d36b709980aec28d6ea2cdccb0bd38a6ea7026d6f3f4cd04b94684b936519a6b713f5bc04b94dc5b8f6b329d4a067936973edd56b05 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c299 : CS (state 13 0xf389419f5186b346492a9847e392d) :=
chk 6 4 2 3 5 15 0x5ea8a629375254ab71051a49542d46cf32c8585985292375265377c93f4685d5848d48c9925d3749d3f0512e9ba9f1711b49d3f24a82acc2d6e09f82a1693add96cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c300 : CS (state 14 0x1e712833ea30d668c9255308fc7258fd) :=
chk 7 4 2 3 5 10 0x2ed3f27acf2ac34e6abd1a69e88d27aa7a28979d96f052aaa2a7a0b94f9770f9ab341719aa4566a293d5156e0b96795653cd5972704c90a62d46465e84152f33512bb32c2ae9f5d97a05399d1abba8853aee2f2308d82b3e6aff (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c301 : CS (state 15 0x3ce25067d461acd1924aa611f8e4b1f93d) :=
chk 6 4 2 3 5 14 0x13e13e9b2ad6e659762d56121572172cb2ec9b28c93c6d516784f97a42ae53b598acac242ae67f051669fb144e5032ef3f2ce52cd0c513f5dcd59af9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c302 : CS (state 16 0x79c4a0cfa8c359a324954c23f1c963f27935) :=
chk 6 4 2 3 5 12 0xbb2cc679721765a94b454fec3051ee25e4fa5d3748dfe858a343c7b42d2f6790f5992133d76bd13e4c9fe7b8c289fd652f0f12e91bfd76cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c303 : CS (state 16 0x79c4a0cfa8c359a324954c23f1c963f27934) :=
chk 7 4 2 3 5 13 0x48481ca442c9f5b8b0a34bd27ed32dc9fcec3e8a7a76b75ed0572149556b72f4dcb70b7c4cec48cb5294b733ebb29505fe2dc55d14cf9389911eff2364dd3b25eb62349727e7e27d662a35b136429324b9459bcfc9d85d27ca33defeb3a096f50c8d2b653df25992f5594adc2ddf24b9429196611a994853e93b2d9b05 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c304 : CS (state 12 0x79c4a0cfa8c359a324954c23d17) :=
chk 6 5 3 3 6 9 0xa50c362a8afd27f21123558a7c2e6e12e7bb0e8629d760a5bdc97acb0d2759cd4a68ad6397649d6e4d4b72d5459b94e26e51a4ea50a590947352d5671d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c305 : CS (state 13 0xf389419f5186b346492a9847a2d1b) :=
chk 6 5 3 3 6 11 0x13d474cf1fe96adc2de92f7186698bd4152147426d173f2d59f3720a52a3a90a9c7ba7e0cd5e93252d551d4b449e0a4b51d5296acf0a561bde6eb3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c306 : CS (state 15 0x3ce25067d461acd1924aa611e8b46a3ab3) :=
chk 5 5 3 3 6 9 0x3594a5a8f29dcfc48e6e9ab1ca2a6a3e83791e53a654a28651a955a4e96b27 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c307 : CS (state 15 0x3ce25067d461acd1924aa611e8b46a3ab2) :=
chk 7 5 3 3 6 13 0x4bd2e5bb3c97bfc9f99ea59872714f2a49330d359785b93a16c7123274b523d357f96e938a93f44bad4912659ecb02de87334bd217f9051239f8bba7af44ca94a367a6c2d4d61268d2d65e458a1af4b52b6464e8a9a68a6a465b9ad4aa70ff26d6e518fd12ea52f427e5a45a8cb5679a622c2f30b529fa5492f56a3d8e33d4d2954f37 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c308 : CS (state 14 0x1e712833ea30d668c9255308f45a351c) :=
chk 7 5 3 3 6 15 0x15b4cd2f33d9626c8b4ecb79ba7e28a9d97653cbe869389ba86bd5984fd7227b4327cc55b956699769b0b72429eaedfe6792d9398ecb0a7d9cc54dd437f8ab32e4ea714393a76b391c1467882acca51972d4d45c9375e93796b3e4f0b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c309 : CS (state 10 0x1e712833ea30d66832e3ef9) :=
chk 7 3 2 2 5 17 0x29315919614f68e166994bd8d0f20a26c64922b3cf4c656a56f7133161215394456a9eaac4f66a9c89cd053346a7d8a057cd53e559370f40c7b888abe827d4ccb54a843d57484874aabcb12dd3229258e4288cf55a96b3411aa716e4fa0643cf58a4cca72dd357e8a79364c95a9f0ad4d67a59bdc2826f2667ab76686192a5b3120a2659a16e554b4a72bcf75688aac4ad4456a137633dd3d2be4b1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c310 : CS (state 12 0x79c4a0cfa8c359a0cb8fbe166b9) :=
chk 5 3 4 3 5 11 0x19e4f0525449e0a88a7c88a6a37a1c9713d4baac56d6af711d37adc3dc6521cfab1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c311 : CS (state 13 0xf389419f5186b341971f7c2cd70af) :=
chk 7 3 4 3 5 15 0x9da930f44429d1e508cf4e8d54bc1442d0f1bd256aa22950579392e9f048d3b358292a9920a1950585a4627ad548cc52d66a8725a9e93d9da4e24aa0a7b274ec84a49270a94ca5e424a8a0a5d254f88ac851148d0ead105445254d68af716aa0a9280a4a614954d50e43d0b24f054453ecd15f3364e7b99e3793e3de6b1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c312 : CS (state 13 0xf389419f5186b341971f7c2cd70ae) :=
chk 6 3 4 3 5 11 0x40a553d256b17e8a0a9c9f629ee4455a3de3a911374ed27444ce2d52e20511475250fe8891eb17b84753e1855a88c949d25d6ecd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c313 : CS (state 12 0x79c4a0cfa8c359a0cb8fbe16503) :=
chk 7 3 4 3 5 12 0x4a4fd2b50ea0bfc4f52966972b727a9ca82525379aa9c971052c54eab829ea3334e54558d4155d6f1d24a5b85ed33254f682234999a89e96ead13ecd8e9933102d60a94a3ca72ddfe928a7a4b054d572988b529cb727a9296e53ac63acf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c314 : CS (state 13 0xf389419f5186b341971f7c2ca052b) :=
chk 6 3 4 3 5 13 0x28eac955948c3a9e6a9196b45246cd17256a0266a7b1d0588992c52a2653eaf8a8b529c4ea3a96a5d9f272029e84c9d62a247879d9554f63a93a625cb4c8ea0a6799b330b94ba6225d2af7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c315 : CS (state 14 0x1e712833ea30d66832e3ef85940a5521) :=
chk 7 3 4 3 5 13 0x4959e8a95a2244ea5a9eb3ca0a8e979629ac552a355274f4ada745049dc452f8aab53eaf2d6a092f13f3b15335525411565693f3d8a85799cd54b4bb25aa926d9eff2669284f5596e5888aab49d4fae424ab74f85051256a229aa7d2ecd15a4ed3d6a915ac85db566a27d9b31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c316 : CS (state 14 0x1e712833ea30d66832e3ef85940a5520) :=
chk 7 3 4 3 5 11 0xa72bc7f936448bb6792529c9957d9c9399e2bc63468559bd730515e989722357699cbc9897297262f712e99891abc19a8957a5d3292a6e115494cd29abe4e2c6ff4748706d489368290ec553825512974dd729f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c317 : CS (state 11 0x3ce25067d461acd065c7a4b15) :=
chk 5 3 3 3 5 8 0xb9147a19facf2dca489b98c3c324b159856ac34d05bd8e1f3d9082d69a4aa5b113565727 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c318 : CS (state 13 0xf389419f5186b341971e92c521f21) :=
chk 5 3 3 3 5 10 0x5349b56cb71865c89f5795a2de9e967635ac53d9e9a4f59f2709f30dab31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c319 : CS (state 14 0x1e712833ea30d66832e3d258a43e40c7) :=
chk 6 3 3 3 5 13 0x4aa7cb10afa68912dec64a85b8fab1355663d9124c8ab1fb4f2666acd26656e863de6e4ce0644a6a97c74a3a8253aa25793552444d9cad5449aabe9b2709396e996697331 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c320 : CS (state 14 0x1e712833ea30d66832e3d258a43e40c6) :=
chk 7 3 3 3 5 13 0x204b1296414b1668a09749f2c5734f0cd58c9d31059ca5492e4d5a6a463547b0b3abf0248972b312213e9792b055cb3e4e0d5449fac31fa9b2e6623dcb94f4b38e927354950eef724c99931938a0acd319ba7d9b350b326cb9a7a624dd312ce4e91882a243c9624aacc275372312a61cc54e50d3724e66972b319a4dcc5235b8a74f5434d4b72aa276a2a4a9a244b54d4b92de7b274c59f03 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c321 : CS (state 13 0xf389419f5186b341971e92c521d27) :=
chk 7 3 3 3 5 12 0x1122be571115e6696a27cc729e0b21089558ab539625688929d8e27d6f031657babe29b4f31e6a958c39093512b4d6d74f2a2a7b1cb78e9035253e27450d349519a95a43112229ac74fd27d5eb32569a9352d53a4aa5a11144df4a196795a074d5153d9093d1272b2bc2ccb92bd6b358e9357eb3d31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c322 : CS (state 13 0xf389419f5186b341971e92c521d26) :=
chk 7 3 3 3 5 13 0x26c75031f29a89b1b1a69f28f88d3c59d4f81b3e66414a8ad6699039ad3ccf48656f7257230ad2549988a6a1234fc45055c9118e81328fa7abf030ff214c51d7b895a43334d4fd67cdc334a763863d34cf3e5319089aa9cf94dc10354e3e9a67a627c9039abdc81923a89033550554905699269ab1e3b2f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c323 : CS (state 11 0x3ce25067d461acd065c7a4915) :=
chk 7 4 2 3 7 15 0x95a6a54abc12ed53251d3f4c557a5a2bd5a15ea12e44d50e5bb1457ab53e33c8f2bd532724e21d4b29d274f93d2629e854a3451da657d75325aceca715a30ca74faaa5ac9e42ff26aa19054b64ec715e3155b4cd3e19e99a2c9f2b642958af4b58f2f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c324 : CS (state 12 0x79c4a0cfa8c359a0cb8f492290b) :=
chk 5 4 2 3 7 9 0x578c32d54159a62a791d3f52d67c9c354b54b98e2bccf4b64f2f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c325 : CS (state 13 0xf389419f5186b341971e924521521) :=
chk 6 4 2 3 7 14 0xff1ef2b50d474cc61a672f49c22ca751d557fa5e9392759a741233ea84992751d5797655861c9d66d504dbdca2a5eff49caf8eab495a4611b0506395aaa9ec759e578f759ad448d31938b749dfecd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c326 : CS (state 13 0xf389419f5186b341971e924521520) :=
chk 7 4 2 3 7 14 0x14f2d5ff352cca794e4cb1d3329f2714d81a6a98847d3cb92d4972bcb315e4db3e569d82cdee5393f3d50d4f33caf95e4f857efe8f102af27d6667cac7bcd64e12d545ee2a58e93cac93a47357f8c72d427d525a93b03176579595acd65f1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c327 : CS (state 11 0x3ce25067d461acd065405669b) :=
chk 6 3 2 2 4 12 0x6f26490a92495412f6068e9414151d5192eb72d4ab8c3354bd24a8d8d52b90a4a90e8b28e6e11d9ba2d6ecf04963acf2d541918a4c8d378d852a8b2522e5619a90c963ef7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c328 : CS (state 12 0x79c4a0cfa8c359a0ca80acd34c3) :=
chk 7 3 3 3 6 13 0x14b8ecad0b63cdc0893fb3ca4aceafa59564d4bd2744fd9caf8591d4b496b3c9d19a484f651e16af95c9c0f679336960acd2e4f2b1491e4fe90cdc876796f1b14b29d1b2dd124b85fe6e8949ede21c46d9a891dd1e52c4766e98c6c9749d3e08749e874b56d1b578af27c18f4b3f95e4b9168db36571724e49462cd4bd24f1d8b89ca5a98a7b4b11751cfeab20a62a0652a428ecde36f7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c329 : CS (state 13 0xf389419f5186b341950159a6984b7) :=
chk 7 3 3 3 6 14 0x22abd4149d31414d21929164752727e2e4148b245121fc9747c8f56b3466811341379173f4860a2823ba2e852457ab911e7b946474a88be449ee81a05212b64a49c46cf728ec693c750b8b850e7e9ba771d3dd0b459213dc8b53a9419a4490b418293245d054b54a87 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c330 : CS (state 14 0x1e712833ea30d66832a02b34d3096cc7) :=
chk 7 3 3 3 6 13 0x48531257151aa0873fb548f224afcad9a5c9413544e65644b355f1727e27f312bd2b8bc2c266d68ba4aa089594b17669414965a4548356c9c3dc89242a1ad6a7246938f749d0595c944491e51c5d4a4848928daa50414a559fcbe93a2e45cac5064e896684ad172247b3c946a512352b355e0feab4dc18cfe5791e93a4aa508b8df3f2be427ba655b1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c331 : CS (state 15 0x3ce25067d461acd065405669a612d98ccf) :=
chk 7 3 3 3 6 13 0x4542bd1b439235168e9b9352d499938bd4d4997b9274767a5309ca7acdab8f69a83d94ac924f0517252a63353564a1faa51f5324de3a8911b2468dd5cce46e6e0f7432a417aaf2963b357b8a2a871d20a4793e85a6a455354cdac5a60a57d518ea6b2593cac35542548d54c93f51d1f4dc9ba8f1b1358ecae4a772560bd93cad1b48d1d578fd2f6065191d9b916a7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c332 : CS (state 15 0x3ce25067d461acd065405669a612d98cce) :=
chk 6 3 3 3 6 10 0x4fd5726495246872829a92a972625ea3aa723a2f4b92846a946a521c988d52663a89c29393f4b9266c248d5b17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c333 : CS (state 12 0x79c4a0cfa8c359a0ca80ac94f1f) :=
chk 7 3 2 2 5 16 0x11b8aaf490c141315194a9b81c7499a5e48e72988d55064a4c6062625cbf47fa6258e5ea8a343151a791fa5ca8e6a07d25c8d4d94aa0cc57a22a38cd5171e42a2bd38a8e3a28b35829314e53525e81d14ad15f4390aec26a9b98a461568d5c8b72ee3ad324682895649728ecac18d8f27d3620a97a42bd8da068e83c92aaf40c57aa327172d347656cf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c334 : CS (state 14 0x1e712833ea30d66832a02b253c7a56cf) :=
chk 6 4 2 3 6 10 0xa98d99c5e952af25cd303dabe968d9a68b18e25cb5486069388b8d9a66b05e98d5e488bd4d88b52a542151529a619325798f1d5292a79 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c335 : CS (state 14 0x1e712833ea30d66832a02b253c7a56ce) :=
chk 7 4 2 3 6 16 0x12aaf26cb947418b174842acd6a18f20f32f7ea6e9aa431d5281e5faa50359ce5e475eebd153215c82968b17022a94f31d4851524269a555e2b48eabd51938d513991a4f0514d4854a5696b5492193c75fec7097a6ec749e3a8b8c78a8908f74d49c98bf452c5481b14f229b2146d1549c3ca8463c960ac3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c336 : CS (state 14 0x1e712833ea30d66832a02b253c7a5537) :=
chk 6 4 2 3 6 11 0x1aa8ea9f173fccf045b3e0a28c7f3dc7bb1c639fe8b34e3a04ada54d63a962f4b2d6117212de3a81a6c61833e3a92d7cd3909252de061a65ac762f1b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c337 : CS (state 15 0x3ce25067d461acd06540564a78f4aa6d21) :=
chk 5 4 2 3 6 8 0x1ef175bca2a3a939ee4dabc919235d9372f09ea3b27a5936cf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c338 : CS (state 16 0x79c4a0cfa8c359a0ca80ac94f1e954da411b) :=
chk 6 4 2 3 6 10 0xc349c7fb144596f313dc16f278a8c3979415f54d1a71d98869d267292c5c52e3a17a85262a5254b54e525679ef03 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c339 : CS (state 17 0xf389419f5186b34195015929e3d2a9b4823517) :=
chk 7 4 2 3 6 14 0x454156459734b2ce6297aa314a958acd42966b391560f2d32be2b27296086bb37cbcb1a06206f72551d2f55658d0334d773129a7e8b931caf0d6bb9aa4a49d9b98c8c5a4b949e9652d562ad6e0813c85f35d2d8631c9d2b63a30c8b97856a2a8ed2d5e26a5292e91abd1d4bd7743 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c340 : CS (state 17 0xf389419f5186b34195015929e3d2a9b4823516) :=
chk 7 4 2 3 6 13 0x16e8b31d430a599f3531d0518f437fa6323286287232766a7bc7452cbb176678af5358f4f8aa4a31ccf18e7919e713dc5498e3cd0c9d8ea932f15611d6397a4e8b1b1c8e8eeaf294f7274f74b2ae6a31e872703da95862c72f63891d2d9e4d97609763cbe8703 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c341 : CS (state 12 0x79c4a0cfa8c359a0ca80ac94c9b) :=
chk 7 3 3 2 5 12 0x25c9f31427e9721e66b922c53d3f47e3a13598a4b1f6288d1054baf572f705cc152125ca38fabc1df3e9092e13f570bd4b90e173574fc7c8b7faec4de428a98a8d869c854f206c550deec308b264d63363e5192323a8fcfdee4dc9f47d250bd8fab6421fa92a825e856bde3b1f81adc479ee4ad1d4543b9ee4690e8548450d31a7a4690add1608554a42a5334954d64acf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c342 : CS (state 13 0xf389419f5186b341950159299351f) :=
chk 7 4 2 2 5 15 0x475fe122954755ebd4942673545dfe1413ea4b1545d2357b1446851a2e90abc283054bbdd7ab90ff2be2e33424aa5a2abcee112ff09aa3a579dd154851a2be0a9f0873b91d7fa95721aa47a54bd22e4391eff56aec8ea2a82a425284fe9f1d48437c15155e9212429f2828eaa490a2abd5688314a8108b9dd467baf498a4b0362adc5a89ac152f5491d4d4b525e06908af09740d06b59591523d7acf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c343 : CS (state 15 0x3ce25067d461acd06540564a64d47a56cf) :=
chk 6 4 3 2 6 12 0x20c8f4dc14a93a7cacabe3a4768a23c958a94b4de6b4f21613e8d8284bc753520d2746d4a20d278ab0c8291a9aa164b94a2a53523b3742d1eb5034c754a1a51e0a95e55147c764e69a6b25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c344 : CS (state 16 0x79c4a0cfa8c359a0ca80ac94c9a8f4ad9cc3) :=
chk 6 4 3 2 6 9 0x52c20aa534d1e41b1c4f52149d2e6388f8dbfc66823906a54d5150cd20d4aaf8b85365a98c6dfec5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c345 : CS (state 16 0x79c4a0cfa8c359a0ca80ac94c9a8f4ad9cc2) :=
chk 7 4 3 2 6 13 0x5c93ef715a5098a204958babc85a62454fd4b64e66893c5dfe2a50b2ac8e906478d54fb341fc6f8ea1647515254979ed0b47a941e4d31ee3a14b1d4550b4787ba7cc92f506af25a8ea2a9089f4749941c9c1dd27484a2aa63aff56847c14fd1358e842c75358292f859339093f53c22cb68f8aaf44592e8586f25d1542d1d47a9572c7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c346 : CS (state 16 0x79c4a0cfa8c359a0ca80ac94c9a8f4aa6ecf) :=
chk 5 4 3 2 6 9 0x13e61c849fa76459ee69c750b13d14b4c69e92cfd5d8ea368f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c347 : CS (state 16 0x79c4a0cfa8c359a0ca80ac94c9a8f4aa6ece) :=
chk 7 4 3 2 6 13 0x475febd1fec512eb9054c767e06f6295abd40e4e1264bb343fd46838b89f08b4ee3a96a4aad28642b712141572918509534f27c9316e4cab63a4764e0a356b345eae42f573350a5af49f2dd65a79123f49f34d272a4b756c747ea2e968a54163a45c2d1ec72b631e3a22e2e45e1645cc740c8ba3a9ea36bd47843c5c3fcda19a92c5d1b52a3d8ac3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c348 : CS (state 15 0x3ce25067d461acd06540564a64d47a5536) :=
chk 6 4 3 2 6 14 0x2a427e57ae4ad5ebfc9fc9c629339fa3a1255ae3aa4d2e4ec718e2959f033dc289129c92e0a52f5163190e8ea4ead08b5290eb96391d4556e2f449e9ec525d871720a14a98b14ad4762f0b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c349 : CS (state 10 0x1e712833ea30d66832a00b7) :=
chk 7 5 3 3 5 11 0x1154c4a526cf742c156b94c48399cfc5190f136f71931b28e4a53a16b324a49533528b0c15332c294ad59a09b9ec3d0b49662f926248e6e5da8ea1905b5855e473124f05999055156a28b234a64b031414c5254b59a1dd4619a92a5a7729d7619a12672fd505310932d859254b5ef17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c350 : CS (state 11 0x3ce25067d461acd0654016cd3) :=
chk 6 5 3 3 5 10 0x4bd3f3309f99cd5031272e4a58289acce22f713b82a1612b3f48d15a0abc9a94982a8288882cd55f250697f97242cf741c5c4fa6241511958b94c62e08f98a4e56a948d41606a7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c351 : CS (state 11 0x3ce25067d461acd0654016cd2) :=
chk 7 5 3 3 5 14 0x1412a36719a2e9aa988e2874ec3390e5c8cd5248597a27c6f42e7f4f3e887a0a88acc9d99b3527af992abc4d93143bfc9789aa464454192a5acd2e52fa783b2cd0e33485a6a88a4aa548c5b672f91254459a5c9224aacc4548955a3d2f5791540d337fc5c48d0f1e46490e56a9662235055c93113e5ea633525282c0c51c5dfea7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c352 : CS (state 7 0x3c9aeb77cc0e4aa5) :=
chk 5 4 3 3 6 8 0x3f450e0a22e3ad141c9d2669fa46a1913484794dd1622d1359ab4a191e8f93e9b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c353 : CS (state 7 0x3c9aeb77cc0e4aa4) :=
chk 7 4 3 3 6 16 0x8e902475328ba843d9360de61d2c9b48ca6a4e7182a7403fac5764dd7c458b64d9934b27e7e1321233db1b2c26563afaec4893a4fa6e3e93847d975f9b8489174b06f23cdabb8b848c7d3f27d31476460fe2273f4dd17a5a2d1f5fab483a428f93f3f9465f8819e9364284f8de8b26c8f11e289e48ba155a1ec44e5282a2d232428fa0a91a6d3ac5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c354 : CS (state 6 0x1e4d75bbe60724) :=
chk 7 4 3 3 6 14 0x29c8b1134c54349eca89344fd08533421c994299aa0c7e622664294d5424245cf4c611a5093b3d94850a3efd1c6622672144527a6889aee2ec511f4a527a488fe0caea65274a662a50fd4495a19a852668fa6250e5242ab6aa2b51f2528bcc452c9b28e86d152c74284d12fe529fa4e14e7b0a7a1aec90a649b04cd45a341132a0b2e3f05 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c355 : CS (state 7 0x3c9aeb77cc0a269d) :=
chk 7 4 3 2 5 13 0xee8f8690544b4c0858b9dd054498aa324c3baae8facc071c2c95a65188141c65224414feb36194e7b14b5788920a429dd46494ff69aac4fd9a7ea1a089558e28bcc5214a52f628c5528ad4bc2a5a623ebea3a9655cce4a5860a8b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c356 : CS (state 8 0x7935d6ef98144d38c5) :=
chk 7 4 3 2 5 13 0x1970f4cc368f224c8f3455a23c6119c7927288a9cad469294147ec5c8d5088720c46a254abb055a95124788ba252646abc2e84f22e5d18d12528a14291aa30ab43d265945d3c90a37828caf86c5c90a668890d8baad0544899a7e43a0efd4552114399c954a22f2f4444395688cf5054551a8b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c357 : CS (state 9 0xf26baddf30289a7188a5) :=
chk 6 4 3 2 5 10 0x2651722ebb2ac43952fd0fd45d1d6991d234fd5da8494a5e9b86b2ac9ba5eaf1668b8e90a4762a1171d2be4ad119a90844a1c45e431d45422d0f255d90f22d66ad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c358 : CS (state 10 0x1e4d75bbe605134e31148cd) :=
chk 5 4 3 2 5 11 0x48ab489166519160fead28c8b319322668b28d564362e8508b244a39ca4e505292529968c14af (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c359 : CS (state 10 0x1e4d75bbe605134e31148cc) :=
chk 7 4 3 2 5 14 0x449933d4c525264c092298b44559528ba84284b3941157671fd32d122e0a27f3350450c148b8aa34344cb2ae1e928ab4bc1c5964bd0a90a524cd214a52f8ac3c21c714e64a4490b3f458435331d4c49111e3b92733504244fe558f64991609123c6649994339bcab4393190c940a28b94956468d12a48d051328d68b43a43155d8d11225d91f2524d5ead (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c360 : CS (state 7 0x3c9aeb77cc0a24ff) :=
chk 6 5 3 2 5 11 0x13147d5a61cccd3196669467e9a6850d328d1750d2f47e3a28453ab5faa513119d761870743e7ac51335d99715 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c361 : CS (state 8 0x7935d6ef981449fd0f) :=
chk 7 5 3 2 5 11 0x23b31454555154294b6294a23a97a52ad22e97b151510ea55d8aaa2aad314cd65ccc68850d571f4c4cb628acd0c9ec1d2f4e60a214d12944bd4b318e84fd4ead294c53462a53d5b5253355d2f4fe1b23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c362 : CS (state 8 0x7935d6ef981449fd0e) :=
chk 7 5 3 2 5 14 0xa697f0d2ce4a9082c916a8c362e50a7482a3492a944f5214590647d170fd52a1a92a0d761214a55a6698a8b65845d0a4694a50bf4cb69ccca889ea4aaf5d868a824b4a99292d4950d8baec4b54a4eace9624b4b14b05698a7aecd3998112d32b4d75b3164f230c549e4743 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c363 : CS (state 7 0x3c9aeb77c3fe071f) :=
chk 5 3 2 3 7 10 0x137434e5374cc4a4d12651d9e9294767299b3c52c9b2d73932e3a94a83310c2c767323 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c364 : CS (state 8 0x7935d6ef87fc0e3d33) :=
chk 5 3 2 3 7 8 0x8b23a9b27b514dd4327e4385acfd8ecc447662a49a2aaa951713 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c365 : CS (state 9 0xf26baddf0ff81c7a6537) :=
chk 5 3 2 3 7 10 0x4fcb107ed354ea52321ea7ed2d3b52997294848ba827ea433107f539053190620aa74da7723 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c366 : CS (state 10 0x1e4d75bbe1ff038f4ca6d23) :=
chk 6 3 2 3 7 10 0x13b499ca7ea08a6a83494ed3994bd51d18a2a4b1152cb20ca77aa833d04ea52a34f54b7a9574f55152e3b31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c367 : CS (state 10 0x1e4d75bbe1ff038f4ca6d22) :=
chk 7 3 2 3 7 14 0xf5143a597614f3f525438d8cf13d5acfd434ee332913f09322eda65a96f55568627ef59e8a30cf58c66731d1eb21286949293f6d202760a5acf63b399fc4c948a32fd438da1ea08b397f4d8ba422e4b6ad49929cabc4ca894d87a2649acf4b1464d94e659575455da596fb5d0c8d977172273f8e8c928d214f58a2374d44ca88998da7e276271d27e9dca5fb31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c368 : CS (state 8 0x7935d6ef87fc09a2d3) :=
chk 6 4 2 2 5 13 0x2368fbd41ae36a0a3e46dfa8ba268d11aad45447d373a91b1d25e9085cd3490ab62a2a422f393fc4d2f31e8b8ea944489185d1d47c8fa15214c92341d1f44d4b05 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c369 : CS (state 9 0xf26baddf0ff81345a513) :=
chk 6 4 2 2 5 9 0x22cfd09c9c52145aac22d3d949fa22e45ce52f8e9325053f282874a53d22e0abb13f5d98f5591d4a4e2476431b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c370 : CS (state 9 0xf26baddf0ff81345a512) :=
chk 7 4 2 2 5 13 0xc6914853f3d88fc14ad2873d3f68220a9e9cd1a11a39c053d8e8a19cc5a9fa66ccc8d45c6c4c5ea4849e94256a2b234bd3394854ce69488d91bd5324045696a8099a8fccc6695a4cc8e3a25e419364c91a4bd1b9e93f8ec8e0abb11b7a9fa8a929215210859fa87234de0a2ec45e0b1b4ce3a4744590b210a722e37052426b1fd4ac3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c371 : CS (state 9 0xf26baddf0ff813422f13) :=
chk 5 3 3 2 5 9 0x54d417ea522868b297758ea949cad4c523a45a5b05 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c372 : CS (state 9 0xf26baddf0ff813422f12) :=
chk 7 3 3 2 5 15 0x2848ac051d0449ae5a53bd47aa47431438e98a8acc4a585fa3a969fa8b52e664151d058d25515367ef52470715b8ea2b314b636c322a7a87a98b41465022671d3d4baa43318daac1ad8a930ada498a4a496a8d212c48b505ea8c9215053980a3e4fd018e88ad24c522a96c7d0147666106a398aec2049f4dd1f528ad13f1f405318a90114b198e85051d47d3b012960ad3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c373 : CS (state 10 0x1e4d75bbe1ff026845a428b) :=
chk 7 3 3 2 5 13 0x1969b972808ad2245aa667a8cb345c95a9c85fd6e366982b55f9e9733f1329ccc45c95aa58985594b1b44d374be031d13199a262025d8cb3334d1352894a3ad32accb20f134455b151294eda60bf4c9574f2b7298dbd47a8a3294a712fa7a7f0129e83adab98d8f5274b99da6f05 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c374 : CS (state 10 0x1e4d75bbe1ff026845a428a) :=
chk 6 3 3 2 5 11 0x1767eb52b4d31322244c63697c056a4e91b2ecd356c752d09fc6d372952f8e84e9c4ad26652f5099294d64cc3fc6d863d9064993616cf5658ad4c4c34cd15295a69f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c375 : CS (state 9 0xf26baddf0ff813422d20) :=
chk 6 3 3 2 5 11 0x80a2e5e899290c64c957138ea9444d72508a155912fd08eb4c8745932ad17661a26157138ead434d1b9e9294bd0ef514e24deab1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c376 : CS (state 8 0x7935d6ef87f44606a5) :=
chk 6 4 3 4 6 9 0x4ee3b5510a4da76a689b29e3b191398993651a0a90b144cd5d9d845ab4835d8c54dc2059a82c3c5aa3d2127d3725 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c377 : CS (state 9 0xf26baddf0fe88c0d48c5) :=
chk 6 4 3 4 6 11 0x236459764dc3493abe7b45c8b95a464ad225764f9139d821a6d48c943db34892fd373f11a4ed3e17e90c953651c1c2a333668892460a8b9179294723 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c378 : CS (state 10 0x1e4d75bbe1fd1181a9188b5) :=
chk 6 4 3 4 6 12 0x12527f1d08f8d84541d164fd370d0864d85d9173f4e5332473726e1a4349db3426e7f1d1ee4a7108bc093644c9b8ea0a8924a469254f59a2329eb35132fe3aad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c379 : CS (state 10 0x1e4d75bbe1fd1181a9188b4) :=
chk 7 4 3 4 6 11 0x86912a92e44ee4a21492a448b869253888b10aa75c836c95054cb344ed728ca465d50586a0e8d11653889a7e4dccd413a8bb4ec9f27a4da669dc1c9389f9d9ec49a7e4d93eb31323d87b4d93f2392850ebf254746991e9bc4d3d11d27e768dafeaaad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c380 : CS (state 8 0x7935d6ef87f446050f) :=
chk 5 4 3 4 6 7 0x11549461afcb123691a4ab30a98f916628c53349992c8517 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c381 : CS (state 9 0xf26baddf0fe88c0a1d13) :=
chk 7 4 3 4 6 14 0x5948941c92866cfd3345c84ae9869d88b99849a665391a8b26692b4c34c7b8d916c304991a752655a22c9929d9a112832ad6a1128162aee7e156575251dd7661cfc2ae7f2d49e470d04688a9ba94c57e8b949e0a25a6695a55cfd279282b4ab34cdb3f13fadcb5334e61b1710d225525c851a832722ca0c6d9a1a72545c21b259f8fe42a2d1b56830dfa8eae483a4aad20ea3c654ab3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c382 : CS (state 9 0xf26baddf0fe88c0a1d12) :=
chk 6 4 3 4 6 11 0x1ec22d229191a24f815a94b33086b34a59990d4856391aec24b3b2473386b2cb320a9280b32145a2ead43666d3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c383 : CS (state 8 0x7935d6ef87f4422f13) :=
chk 7 3 2 3 5 14 0x2745da0297c752d05cb4c772848f20d4a22d66fd0bb24a9d8ec3422c28e72b58690121a56a06b58e8899685797e8ea8c56b4d2740c8b92b245064a17f252b6b94063a6051a56e5e14a91d2d5e20eaf0b3c09631f518545479fa772548c23e6ba59169dcb44748d274b19fce52f69897cfd0724644de496a3e4fe5e4bd4a58a1d764951f818a5c952f4e5412ae4f05 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c384 : CS (state 10 0x1e4d75bbe1fd108bc4a0705) :=
chk 6 5 3 2 5 14 0x484b6c7427d66142529024caec8b27e7e59cb3a08a52ce6e4dd41166b594b4323645b3ca1aeea291c944fd669193f505771f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c385 : CS (state 11 0x3c9aeb77c3fa21178940e091d) :=
chk 7 5 3 2 5 15 0x28d4a5a9633bb694eb9d3458ce49c97699b0c5a8897a94e2322daf546676539728b46cbb67d0c3d4b68b6a2e869cb3e7615367dce365dcc49d851bd4cd126548f24cab566139b3d2d5361859d53a8adf4b15dc888bb7a733b67856ac4cd5dc9433c9f599771f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c386 : CS (state 11 0x3c9aeb77c3fa21178940e091c) :=
chk 7 5 3 2 5 13 0xb130d3722c51d3b2ee9b3114d50d515d852cdd4150e9729094db687210c39fa8619b6f2fe6290c6c13ead5999e618b1334506db4b58c4c56da6cdd5350e3646c59b0c334a52d69a52e52cf458a12d4b119a4e84facccfb7b26762434d2b4cd5dc94282a5a7ef511a61c66528fa6e2729ba93290cd2ea7e46cc38394a5dd064afd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c387 : CS (state 10 0x1e4d75bbe1fd108bc4a050f) :=
chk 7 5 3 2 5 14 0x19e53d0c33ca7a1931a09cd3310e548ee4352567a0b2324266a5e58892d6ca1ab692c8d2f82aec9da7256a825055624a86d3456b2529105296da4c5722966e41465928989e4cd3d54f1d13919a4ec960a52a6256d0414f057a9722461a56ac636b324c92a9a869313d50d5d84391e458ec82aa28ed0c988a74e8496967f52ace3649841c35194c666c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c388 : CS (state 10 0x1e4d75bbe1fd108bc4a050e) :=
chk 7 5 3 2 5 14 0xc929529102549428d01991a35d2e0b412c41d4c9a7a7c1a54767a8228e4f4fafc2d4a5a6a52284f5588a4a348f0d146a76a1a732382a5ea0aec325290a5284ad3f87f51a2ab109d2960a56d043fa7e36b324c2fd165d821487474ccc7cfc878da46c304ea6697b25fa16261a749ca342c53a1732d468b997d2c96c8e0a3443fae48b116c3529254c55ad3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c389 : CS (state 10 0x1e4d75bbe1fd108b4160723) :=
chk 7 3 2 2 5 14 0xc2ce529159237499fc34a3a96167a8a9e7e4fe364fcb5b095f5750f14b2ec9b53906aecfc26e7e9f7a9733d2beabac646c7b20c9b0ce9eaed519fc946587f4eebe53a7e4fd373715111dc4aa33f1364fcde4b1f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c390 : CS (state 11 0x3c9aeb77c3fa211682c0e44cf) :=
chk 6 3 2 2 5 11 0x28f1d48414e9d65c9c46e7232d3f1ee4f0d05396a7b2c65216aae93ab19e88d49d3d8ec7ca19298fa4e16387aa3434e53f46c9fa87275889fa7343272a1d7e3b25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c391 : CS (state 12 0x7935d6ef87f4422d0581c899d1f) :=
chk 6 3 2 2 5 11 0xb5107254dc9b125504994e8a1344992254a50d37112cb26eeeb307b4349d224995045290f4ca8244aeed64f9373f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c392 : CS (state 13 0xf26baddf0fe8845a0b039133a3ca5) :=
chk 6 3 2 2 5 14 0x1494dd0f09bc6d434ec8417d071d29226f39629495c93f46da31307f29d3920d4da588ebd4d154453dbe7e46e4e57e6e1627f9d8f54ed764d93f25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c393 : CS (state 14 0x1e4d75bbe1fd108b41607226747948b3) :=
chk 7 3 2 2 5 19 0x2275f0d126e4a90d0d3b1ea869139d8f52740b645994f54e9424c93f5f09ea74a7284998edac276ca3d9625093f3b26e4a11392d2cb98ff6b4ed3d8d82be8b30e4a53a76533f0fe0869129d619a2379fc93b594d5049934677271720a0a4b833fb2c86a6ebe9dcdc9394d46d3750c689175f3f92723b394a4bbc6e7e46d3f47 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c394 : CS (state 15 0x3c9aeb77c3fa211682c0e44ce8f291653f) :=
chk 7 3 2 2 5 15 0x44ca3a7ab5ae6a18a8c3450ed6afcf63b390c3284b1162bb26c9faf8a709dd190653c75430b59e97eb1b58b11076f9d8a72445a9eaa10da3894e5c9023ba7441ade50cec9b27cf72528292abf37023d06b99ed43b59391551ed27259dc9c29e36a1a922be9b14250d3a4d97653c745aac4a1a767b92a6f29 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c395 : CS (state 15 0x3c9aeb77c3fa211682c0e44ce8f291653e) :=
chk 5 3 2 2 5 9 0x43e7a3d53d21b0f9dc74519268693d4ecf6a1c9c9dc844f49ba193b50d5f93c94658c38da8337 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c396 : CS (state 11 0x3c9aeb77c3fa211682c0a26b3) :=
chk 7 4 4 4 6 12 0xa705d9fa72c35051d0853f525a09626183c9fca71bc7722e1e2c24cd041eca12e703252c45388b1eebe91b0e7e4e4995844c9dc46c8b32afc8986a7429c9387a360ee83ac213b1d13ecf3f4594b49d4658b348f9862247722e1e505252648db0c525728b4067e22443c7f6693f969ec8db0c224fe45c75a2a5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c397 : CS (state 11 0x3c9aeb77c3fa211682c0a26b2) :=
chk 7 4 4 4 6 14 0x28c9d0cd4c9a64e9dc49a5a4ea2c5d869cbeba34c932ee4a0894ea2d873f24a2acd330ca32ecef2306d2253220cc35098b53897aed264b4cd2350d5194149d254b55612650a5a4491b4923a97d9ef222481102b52149923ab392651a34e209122d1a992d4a1176459a6ab16a46a8d0e23f2d1a68d5287f24c8da2aa348e6ed1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c398 : CS (state 11 0x3c9aeb77c3fa211682c0a250f) :=
chk 7 4 4 4 6 14 0x4bd1d2e461a3aa1c6d3b2868e91a9788da4b1d23446a5ebb9188d50d3d042977259fc8c7f61b4429aa5a764f54929d7692a5f7b0a7265255dcfe464587f29c9fc8d8649c3411721476be58cd109e8cf4f294fec38d89913f4850d3fa3e475a24cc6e7611f3da1a6f1274753a5c922245624954aa710a52922d10f54292216d4aa181461a38912809ea9d294fe4db0c8fa6646b3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c399 : CS (state 12 0x7935d6ef87f4422d058144a1d23) :=
chk 6 4 4 4 6 12 0x13265c34d313b079294a3a5a374992a4eb310dadb0cbb1462769f33e3657843cb48d215a647caf4bd76d1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c400 : CS (state 12 0x7935d6ef87f4422d058144a1d22) :=
chk 7 4 4 4 6 15 0x12727e9391ad115f92c344586f22c1ed6640d1d3b2108b868a524e432f10d519a6a092d0a596ad741235a21218f97ea34f94d0fe5297e8b25ad102646d4368f7992ac49f28e90d05662350d08b284b127c82b326e7e61c6c2c64222e8e61a7f430af22e1a14f22e1aa31324597e17f471a31fa4acc20cfe373b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c401 : CS (state 11 0x3c9aeb77c3fa21168233e0723) :=
chk 6 4 3 2 5 11 0x24a4e4d10517a94666acf25a5acc3452555d671b1295a8b17a94a4063a1428328e4abb059a761a58c9d4a5ea13a692c48fc764acb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c402 : CS (state 11 0x3c9aeb77c3fa21168233e0722) :=
chk 7 4 3 2 5 15 0x2c4a3262bf0d1154a1b6a773d045a7eb5496321ecbb8f8d190bd423f2529c997ab345288fc95eafd14649925344b53d85b13268a4c549a2a316a7b9d96d4053d1468310ab3abe5fd0cfd4e45fc944fe9a9da66988a79ea863d4a39c9652d49e8a9b6afd0f92d2d1620c99d1d3f0831ecb5a1a731f2c42c67e8fa77255d85a93a5d1eab16597350c4959a588a1a768b5f94b2ee7b3f51e371d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c403 : CS (state 10 0x1e4d75bbe1fd108b4119f02) :=
chk 7 4 3 2 5 12 0x2431b4cc8db4432cbb8688dc956615ef5435a3231a23ca1a1a35b2cc98ccd3750c869a3258d899ac4116f5a1c8596475150a72648d558995d93192c3422b5d5384db3499274a527f1d92acc2b69ec84798ea2a92b46460a15299ab34842ad4a46b46530f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c404 : CS (state 11 0x3c9aeb77c3fa21168233a3ac3) :=
chk 7 4 3 4 6 14 0x1214bc3467efd24a1c4892fd320da44a46991ecb34ec347a9722d49d22ca50638d94a2ed133f5488b09993e9aafcfc4c4ca53a247b1064d8f644c8e1a3d48992990936a568853d43226a511352ca637530fe4dc8d670f29a9894d999194f42ce964d9128dafc24ca72367f23c7b92972b10afc9539a597699c4e7e3f53946ca6ccc988d357e273fa389fdcd2559e4e21f310cb26d333d59c3cc9458cfe4703 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c405 : CS (state 11 0x3c9aeb77c3fa21168233a3ac2) :=
chk 7 4 3 4 6 13 0xfe4994eb303daae469991249892ab5670d23691a1b2124a53856accab5496a57c44cccaf022d13419ec3e422653b14644a72b5045ab4b598849ab6732586c4c4367e98899c0499933314288927f3121eafc4c4ca764dc056a11671214b128dea4c5392d63e1273f10a4a55a26c2b4cd9fa2ebe0bf569528996266cfe76b309f3193a7b9293127f2547e4703 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c406 : CS (state 10 0x1e4d75bbe1fd108b4119d1c) :=
chk 7 4 3 4 6 10 0xa91274cd96619a70d19ab3136494995599624aab3b853b0cab5484cc7c48a9d670f056a1f25869671326294aba8f89dd7d0f4cc99cfd1f8688fcc4f50a73d8f24f962ad2668f89b536be94932cd15a4189f99cee4b03 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c407 : CS (state 6 0x1e4d75b33dfafb) :=
chk 7 5 2 1 4 15 0x2e54d96a328aa4aa51ea2c69b9eb892aca74a8f553d519793e4046b61cd422cbb1fe6abf21a8a89924ca19269ccbd5e4d55641b249e8ab2a5724e42ad0ab92453d668429363dddc436aa9acbc9f4aa3225f194d49552c444e843a9e060fa9d4d552177314446f0594d5768d2752a21ca594e4dcbc97a554b29 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c408 : CS (state 8 0x7935d6ccf7ebea06bf) :=
chk 7 5 3 4 7 15 0x1434d62e7cc950d4f5114653111751a7e548994aca40b6a4a8b99a8d5750e3a495f226725404b99a84e946b32a65221f294ad2c2ab314963a2864fc960a889172648fa87259a843a742764a999488b27d2b1b04cc7d1b51a664a4f944552bb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c409 : CS (state 9 0xf26bad99efd7d40d7cbb) :=
chk 5 5 3 4 7 11 0xb92651d1534a844a6acd1064692e88a54ce82a944a8956885d52a8c99832a54438df3345aa51b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c410 : CS (state 10 0x1e4d75b33dfafa81af974b9) :=
chk 5 5 3 4 7 11 0x22e9ecd4276aa46a6a9294b1d11d59830cba459269d29c9f29ea592c148694b11 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c411 : CS (state 10 0x1e4d75b33dfafa81af974b8) :=
chk 7 5 3 4 7 12 0x11b2328e90e51a74215464450ea94141949ca527d51a0aa512547d170a951c7511428994f4f91251f4f60e47d1c5322527c8e47f40a8d3a0329c48192a760a3e4a74151124c8122e928fa9f668a310e23a3951a0a7d2322bb3b4164a8fa6a26a54c7662651018ea2282a254a4a48fa9e41ca992a2ef913f05444992952ab3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c412 : CS (state 8 0x7935d6ccf7ebea04cb) :=
chk 5 5 3 4 7 8 0x13b094c953354be50509d8292a869f24452554c3c28d0f46d52ff (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c413 : CS (state 9 0xf26bad99efd7d40994c3) :=
chk 6 5 3 4 7 10 0x4745fa7a51bd51109d559165d94329c9b549115c854cbd4b0f0949f2a9459765194b0709fcc5258ea528881664fd253b07828b94c50d3fe6a414a34d52f27d4b1b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c414 : CS (state 9 0xf26bad99efd7d40994c2) :=
chk 7 5 3 4 7 17 0x54c7420e3e5cc5c2b294a22953d5170f09519ca943df294c1c1357a8ee9525eb94662ea521e1329568a1a2229521eaf8b94a1114294c953fc26a9e9cea646a3a99a761319aa551d275fed113592c5d0d558bf4ed293fd0d5193e02454f92d4e7a96d244a94a5fca499253171a22a7253da6e4fc1eec7532965288a768b84c93a54c94d18ec3d671b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c415 : CS (state 7 0x3c9aeb667bf222a5) :=
chk 6 5 2 3 5 10 0x43cf71ee4caccfb2eca30bcd74fe54c0c40d465d91555a54455f661905818549169aa367dd3495c750ab923a4d99a45c7d24a41c0c97a6d4719 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c416 : CS (state 8 0x7935d6ccf7e4454919) :=
chk 6 5 2 3 5 11 0x22cfb2ec9326c518a38193e9103a9c5233507b9797e7b87ba5e754783ed851f4d5461069b9f56249d3b4f64a0da9ea1a7d6683aa247b1fe81a8c3aa3c47ac41f47181a7e3ab5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c417 : CS (state 10 0x1e4d75b33df911524619a9b) :=
chk 6 5 2 3 5 10 0x3ec7d22c5d8da9928c408ea8d8f6539462bcbb4c8fb1f49929d630d17657933879ee1ed2f2c5f725 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c418 : CS (state 10 0x1e4d75b33df911524619a9a) :=
chk 7 5 2 3 5 14 0x2cd0347414f819ef4dbb88bd765e14703b29034aa3b251768792927f2512b4a8b128e4b43818a317743918b92bc93255f67f1f629e062fd461470359864903030ab5fbec87cad2a071559265788f5894efb1665196253c0e1a0399048b2447f28d921f241409034ca567a10d2bcea8b40c42acc9f255733526a49a5a22e49acc544caa72ae1a10f95acca32ae4b27 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c419 : CS (state 11 0x3c9aeb667bf222a48c3316b1d) :=
chk 6 5 2 3 5 10 0xff0a99e93d81cac4cc9eae6638d9664ed3f4cd3d22458ab3272aa9ecd6070d0cb2ae6691a1e5a5430aea865d9dafd3d81a5725 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c420 : CS (state 11 0x3c9aeb667bf222a48c3316b1c) :=
chk 7 5 2 3 5 14 0xaad350507baa53b40cfa2a57224e5d2869d90c8516249d022fc45bdca345d527d027d1e5d48552b9a6c94102b12652a5c92ba889590ab907d13bc0ae686b08b9a8c955244cf48da4a9583de7e9d93b4febf595742accb28ceb2513347ec7514f43a87528ca7b09074ed374ace21ee695c9134d5488da7f032bc99a36f793c344acba9eaaa44897bed030dac38693d1749f2557335 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c421 : CS (state 10 0x1e4d75b33df9115246198b4) :=
chk 7 5 2 3 5 16 0x12d2569195d81ac44ad1b5994e9a8429f5633d0f69aa4eb90959667d0997b9f63da6d62103a7a7f611c51710a389211c48723d3221cab25d03459a45f9965da46819543292ea713721d7e4b9f55241c4ca4b0348d3345ca7938549566a23c851ecb307f7dcd43ec9c3490e498eaa95cc3441e568da4715 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c422 : CS (state 9 0xf26bad99efc8832e0b03) :=
chk 7 3 3 2 6 14 0x143485350a32549f9ea6a53c8d2914e08f3dd0cb0cf56b2715d9ea468e93e2729ea3ab527b5d1213dd3d6ba19295756b53e6a26ac351d6b93cac918b5cd6561479587b2067ab527a95b0e4f0d129475272c54e2cc4a4e29d46c8dc9d6b1f050db4aa7a9464f97253c29f8595cd4a9ad6bba3a51d0cfe2575f23c7aa8ca727e4f25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c423 : CS (state 10 0x1e4d75b33df91065c160527) :=
chk 5 3 3 2 6 11 0xca83a4653c3424a9d536872112a2a67b598f75591e4b8b32ad265390f61cac929869f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c424 : CS (state 10 0x1e4d75b33df91065c160526) :=
chk 7 3 3 2 6 15 0xf726a7f9ee2acb99294e9321ec315d1724ec961e96a3eb31421599ba5a92c354fa895307143e1ac30aa5cc949f9ac6c1769b25d3595aa225b510c329ebe2d4c32566b0f8684492b355993f231255985ccbd2b9084ec844daca6192197ad763095acaaf9ec18c792eb0d664ad647a92b6d2351d3e61e43c9348dff43 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c425 : CS (state 10 0x1e4d75b33df91065c123aff) :=
chk 5 4 3 4 5 10 0x47d37465467ba56094aa6368cbde0614244aa642b50b529ca32c606f5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c426 : CS (state 10 0x1e4d75b33df91065c123afe) :=
chk 7 4 3 4 5 14 0x9b4948f08d31ad6362d5354965618658a74b50933b9168f99c349985f478a3aaa4a252aaaa5432874f49c51a74a3a869a94f99a568b13547a669489795a4e2a63292bdd6a28e49d2525deeb50b550e662d64e928b391a74274855993eb17ac0c464892cd6a09d58c8c59cec93176aacce1a7c89d818aae1cb92842a56a49c345a845a74bb2cd322cc5958926f590c3c22d6b15 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c427 : CS (state 10 0x1e4d75b33df91065c1238f9) :=
chk 4 4 3 4 5 7 0x2a64b0743c29ed63dcbb92cac58a6b3321efb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c428 : CS (state 11 0x3c9aeb667bf220cb82471f10d) :=
chk 6 4 3 4 5 15 0x2ec9b3d44f5494ed258794681a669694d2cab3c96a22d4a74ce4e2e632b109d25497879468187999a5a29a9ead441cce4ec918692a664e8aca549d8788dcdcbb4cdf735 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c429 : CS (state 11 0x3c9aeb667bf220cb82471f10c) :=
chk 7 4 3 4 5 14 0x4c61f354ac2766b03464285494ec3e9436d4c552285319a81433d40db63329027ab32c607274b52b26e460b34d5924e89a98c9b275632387828e93ca606879fe9d4bc16d4e91a58ca606b58c8993fc1e49526d3a969feb12869389d26e0e96ca642f521e41e56908752c52f12a45a5321057a56472b2cd6b15 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c430 : CS (state 9 0xf26bad99efc8832a0f05) :=
chk 7 3 3 3 6 13 0x14317e4696a45c349697ea1c5ca1a5ad107d1bd3693a864b5394f5231292956a68a2f4329e91a869b1394961b278d85a9ecb59a27127aafa4652a6c4f64b2795acc235464d9664e53d2429b24268a2f4349e3624c234b52961e8b95b0ca19174693615e8d494a59ea8f9591743443b4646bb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c431 : CS (state 10 0x1e4d75b33df9106541e08f9) :=
chk 5 3 3 3 6 8 0x1312cc28d2a429673d12543d662576312b0f7d94661861d452728e670d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c432 : CS (state 11 0x3c9aeb667bf220ca83c11f0ff) :=
chk 5 3 3 3 6 8 0x48d175d94690bd49092a54cb428ca6ad533297438b89ecce4315 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c433 : CS (state 13 0xf26bad99efc8832a0f047c3fa5315) :=
chk 5 3 3 3 6 9 0x2d69a52a5ed11626185a94a58d368717484152b52969a4dcac46e861894adb6568d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c434 : CS (state 13 0xf26bad99efc8832a0f047c3fa5314) :=
chk 7 3 3 3 6 20 0x2cd2b12ba6a765aca6d4c51ac4c3b695f9894aa927aa688bdb56252c644994604ac7d495451aa1c0d335d95e4585794abb24c8b4ce5628ca1cce2e30cb6cf6425989ca672b485364ed5b5364ef51252d6362365994645ad5334960616681a47254ce5653c4dbd6424662ecd2424662e48c1329b7d98699c84b34ed2745deb2d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c435 : CS (state 13 0xf26bad99efc8832a0f047c3fa5123) :=
chk 7 3 3 3 6 15 0x93c8480936599314f521a1898a76b393bd5191665d9524d856557a4a8c9924e8ca0c42acc7aa6cb915149eb29558887d7caf4cc2d6372764c348b986689522ca2cd930d45ca90b15d98659cad332d07bad69a434bb4ad3629eb121ab38294d65d932b521a9bb1d36a20a1a6ac63325 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c436 : CS (state 13 0xf26bad99efc8832a0f047c3fa5122) :=
chk 6 3 3 3 6 13 0x2c4c31fd464ccb44e52d58a670d2072516699976618519f49523c7f2eef609ddb64a98d356a4e8b32bc932ec8b0c925636a34ce1aa908d24297d348092ac91492e69ab18aa734320719 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c437 : CS (state 10 0x1e4d75b33df91065419472f) :=
chk 4 4 3 3 5 5 0x9f26d3322c4151d8089ac761b1b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c438 : CS (state 11 0x3c9aeb667bf220ca8328e5cff) :=
chk 6 4 3 3 5 12 0x23e47e96a1a251991a668ec5cf91162ed1d7aa0b0313581a5a4d9528a85494b1d4566213d8eaa49894f50e3b178084856acd456331b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c439 : CS (state 13 0xf26bad99efc8832a0ca3973fa071b) :=
chk 7 4 3 3 5 15 0x27a05b5499a52a6b7352e631d1a29ec140829fea29dd3d1f14fbbd0d35a5c9454d3555ee70d1318e92a8289ea9258a772751e1a49d174f66a53e4b2319a19a48ac4a54d647190cd9499227d1f82a1a14349eb29297466cd63abf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c440 : CS (state 13 0xf26bad99efc8832a0ca3973fa071a) :=
chk 7 4 3 3 5 19 0x52d3b1772322c34498a329ea6a8b5a868a3e3edb54a295771d1770d1eb051431515fa73532729f2a5358babe7c8f60b1295076f0b5654992ce6a6489f589524d4a9529a31d3e5299da3e0a92754a68975051398caa24647d544a1135b7a769e474913e6871747e961528b9ef3b91840932cd26a7ca0a952a42ea957725 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c441 : CS (state 12 0x7935d6ccf7e441950651cb9fd02) :=
chk 6 4 3 3 5 14 0x2d539013eb11d4712351e59ad49b8685a986459370d21a52b449bc854312aa4a869093652c945296286cd60a4d54394c6c8e9212cd39136b19568ec960b23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c442 : CS (state 10 0x1e4d75b33df91065419452f) :=
chk 6 2 3 2 5 12 0xf64397e4dcd61a8ec3c8689b3d52b2463da570d8788b8ba648f1ee2670d485290e62bca9499871748d320c386c8d29058a661b2d8dbec1339ac3486c949a90d4c52566a3a21d6a1f49b52c3d32bb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c443 : CS (state 12 0x7935d6ccf7e4419506514ba3699) :=
chk 7 4 2 2 5 12 0x59cc50314e479564593701101458fed10b381a572501ee6271a6a7a15238a430109a9c58622d76a10ff1c51689206b38ead49526a4696212b59534bf7d8c930c548febf4d4bcac45fa42389ee58ad63a152b316ac312a3eaee464dd3f1630f4dc349287fa2e3a29e1a40cbb1f4891133146a4e48c99a4658c3536cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c444 : CS (state 14 0x1e4d75b33df91065419452e8da610a9b) :=
chk 6 4 2 2 5 11 0xb34550d0692949f9286968916294d14ad0d6194f0507722d3a469524854a53846a84a9295ef1d20a0e253b0e3aff (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c445 : CS (state 15 0x3c9aeb667bf220ca8328a5d1b4c215351d) :=
chk 7 4 2 2 5 14 0x12b4f96c6f1529aafc3a91a479625390d40d3e05caa49f29e427bcc4a7a572552b0c7fa029088f4ac891723fe029291ea5455522748d23c4689d4494e5fc3e1a494894053eab093a2f0d4c449e1b254e88692581a03274f942548909529d58a6a20244ad5920a12e60629e1f3122f0110f3ba5680c954ab3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c446 : CS (state 16 0x7935d6ccf7e4419506514ba369842a6a388d) :=
chk 5 4 2 2 5 8 0x12b5593e6893d2ac9f61c141354a82c549185c9163bb0c47aae0a2e5630d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c447 : CS (state 16 0x7935d6ccf7e4419506514ba369842a6a388c) :=
chk 7 4 2 2 5 15 0x13d0a529cbf2c69b171172cc9f123a99c66a13f1793b3427ce224a4e89d13a7ba19fc344a7274f65293e18d633527a80935594d12964a13d30f2558acb6b48e07275981ef255092a5c8e335257275589f26a93a74a534440cd127c8b9ecad870529a294ab918c37f9671516661a2e1160fe7b22d3a26ef74facc127a8a6ab322d3ac30f7aca2e494b523e4eab8295240d3509548c9f45d667f0ab91aa5630d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c448 : CS (state 13 0xf26bad99efc8832a0ca29746d3084) :=
chk 7 4 2 2 5 11 0x1292951727c9b0cd7f8ff8ea1a8b8469631723a549620b2690ef1d45bfe86ab0cd399fe8ea1a82aec16cf616b1d0b538c14a54f882a7d291bc815f866a2f2517f1d435055dc0c1168ca4f032ad0d27d6a1f6733449f26a8c9057fa2d3a40d054dd4ac3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c449 : CS (state 12 0x7935d6ccf7e4419506514ba348f) :=
chk 7 5 2 2 5 16 0x54c544a415686b130d77173e42956a0999aa563d526bf27ecd26a54ac4a58e85ae6a1fe3b3f829f22ed053e49ad8c62d398c9494766a54d2c23a8cd2ccd9a9f258a9a2fd774f11d5a92a6695d27c93b7ceca89627cd0e2e23a828f6b93e4c393c0c2560a15fcd4a99dc74f92c606f7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c450 : CS (state 12 0x7935d6ccf7e4419506514ba348e) :=
chk 7 5 2 2 5 15 0x2cc436d2a8d8cbb4c4cd152a8a5633c0c4d95268a56f73ec2fc4ecc4cd26cd187ca426ccd919a227e80c8d0d7ba561673b0afa4e9ad5d435992361cac256b37b9626899a7b25612654a6abfa18f68b2464599a498fa52aee071d2567d9768fa4ef91a250d3530e562d4a8a6a950f54d4a13fac445976bf1169ab35f61eb6b4748fa424a96253d0d5105fd46f2cd819033364f17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c451 : CS (state 8 0x7935d6cce61c454b19) :=
chk 6 3 3 2 6 12 0x13e4d5532d2042ab4d08658a04fab525699a864f94647a1e0899fc0d2b50d0fa690f55a5f1d095a2f7723e269f95197897d3e52a6966fd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c452 : CS (state 9 0xf26bad99cc388a963125) :=
chk 6 3 3 2 6 14 0x1dcba8aa4c8b0f66d27c36a3c82a56a19034848f4bc9f4d92b27d15699f2408909ef4d28d292655210f958b53dd364e7d13e1b6427ca6a26c7f5486d48902c52565e4819037b9024f9474d2a4fb1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c453 : CS (state 9 0xf26bad99cc388a963124) :=
chk 7 3 3 2 6 11 0xa331c9fc9a1f153f48e90f0f71d4b642829fa45e5f2b055c76aa82c4c29a96db62a82c1c959024cd293e9030da83a3c8aa6aa3a683dc8517122449351dd3e3dbed2b9692b2052f7e83f8f69fa572d2f2fd2041ec8f96895a5f797e90e26c5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c454 : CS (state 9 0xf26bad99cc388a916b1d) :=
chk 6 3 3 2 5 11 0x4d606aba5e9ba273d2b6a7a9a4fd2f27d5b9993f22c9f23cbf26e0689c3448dee89a5648e072527e59a864ac8526cb1a689f44cff43d5719 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c455 : CS (state 10 0x1e4d75b3398711522d6390d) :=
chk 7 3 3 2 5 15 0xb5594f54d2240fe855c9128d04291b595867e5c5619992b4de9a204859083b25697d65179c94d92b149ba4a9194f48e6658d4f95d444ce7e9793e046a15729ba1cab45e9f191039fa6e2e54f92899bde5e40e568da2f3512e28c973f91b265335fa5e28c974793f27 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c456 : CS (state 10 0x1e4d75b3398711522d6390c) :=
chk 7 3 3 2 5 16 0x2c241d134ad0f22e7e44aa4a6c0d29054974813e9724dc8489a5620f4d6290350d519ec14234fa48445cac22e9b1762822d2e22e7d22d464f9a45493e8d5cc54214da5c8f68a84fb14550ab82a2a5993eb995cd429a94c0d359ec648aa0e17e3fa2aa922a83a2c13c7fc0a0546369034780fe1e47e05362670328c7f0e2f749d3e2c636d353325 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c457 : CS (state 10 0x1e4d75b3398711522d18a8d) :=
chk 5 3 4 3 6 10 0x11e3d93610b3d4351740a2aa709142881a56cb3dd7247a7c869ee89a1e45aaca3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c458 : CS (state 11 0x3c9aeb66730e22a45a31518ab) :=
chk 6 3 4 3 6 11 0x7ea5a9aa5613e7fbe50f429023dcda46c1a50af71ee91c3c814d92ea90ba969214148b2fe568ca1a4e447a573d4b62689 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c459 : CS (state 12 0x7935d6cce61c4548b462a3154b9) :=
chk 6 3 4 3 6 11 0x246979fe770e6878fe4287ea6afb46d0e21c8aa4c6d20cd2a908917e6e43a1e2d8da41a2c28dee3fd0799a4e81a468da562365d9aa2e9f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c460 : CS (state 13 0xf26bad99cc388a9168c5462a970a7) :=
chk 6 3 4 3 6 10 0x9f2047124c46444d0f3496d0a870fd454d21368c9a4faa325c89a4a21e1e7b8e224b3f4bc58e4b0f27d0591895aa49f8a90f4152e91 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c461 : CS (state 14 0x1e4d75b3398711522d18a8c552e14ca3) :=
chk 7 3 4 3 6 15 0xf97ea1a21c8b214fd389a41171783841d3750d1b3493e91c5d212f87dc54fd7c85d4b9f42ecd22a4f94147dc54fa9682668d97eda899a61a8908c9365a7e8a92fd1346e1a478f724e063d83f4d2bf4593e40cfa91 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c462 : CS (state 14 0x1e4d75b3398711522d18a8c552e14ca2) :=
chk 7 3 4 3 6 15 0x9f48e9a499212b32f8689327cc925e5a25622e273d0d246c5f1c47d4f85b4586b49919434ff41d342247f5fa5e89c5c3ea6e7b8f74ddf6436364591b89a1d0a2573d4b43fd1b43d2390844a0c977bd352944d2f6592b2fc7125c8bcbc4bd2d7da1d19097cf52d43a2ea0c4dfaa9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c463 : CS (state 9 0xf26bad99cc388a9168c4) :=
chk 6 3 4 3 6 13 0x489f44ad8e8787745893b2c8f46c8b4fae44bcab958da89a7a548a909ac3e7a89accba44c4f956b188b89a2b3d4692f22699a5e22f3f534b35ca161a2ca59952858cbf525 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c464 : CS (state 8 0x7935d6cce61c41f2a5) :=
chk 7 5 3 3 6 14 0x11d41417d426893606b26cfa7f82844cf749d23b09f4d126e9b0fa68a7d4606d899624da75370fafb47c944e86d1611e58a44a74a8a9e9fa872d82c1c8ba560f65191f614ae2683883907174550f2622666f838a4af65d4e65713629250b395c1445898a4f612dc4d42fd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c465 : CS (state 10 0x1e4d75b33987107ca918b07) :=
chk 6 5 3 3 6 12 0x98a428b21a89113989314f64a94a8410f13989130636598389c852748d299e95722cf732245a533f53c27e567dc9c51da73348e4a4ad3d12ba6c9d2386aa4194e23f50550946bb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c466 : CS (state 10 0x1e4d75b33987107ca918b06) :=
chk 7 5 3 3 6 13 0x9d50c4c7d0ba3e903435134f4a10f22fcd24da742fd524d9f64a7fa8c22c3d90ea71025f8deab1274e4aa2a65d98a2ea11164c5419fa2e45cab4fe4e998bf4fe56a9898274bb5f2ad17455fe14e22a9c9554254cac86a729ec9cb6a7b2908521d523c92ba694f21e533187bf44f54d54a0a8a9033fe4699903152a34cc8b8988524c892a48b8792104957131aa4ab9ec4dee44cfb48d0f4ae1acb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c467 : CS (state 10 0x1e4d75b33987107ca91889d) :=
chk 7 5 3 3 6 19 0x13549c3da469991e34429afc9b51c9496a4e51a8e2c53d95896c966653c9f43ca391c1c4b529476ca4e43e9665390e5191e51c7d5f9571309fafe06a39a61bc8f27e4e51a6707143a587fada5655c5e4a2630f435259abf424c757e92305393f57959163d9fa509365191f0345c9fa864e53d5064e51c4e4a227258691208b4e64b130de5892959caca7a1f2327e0f05 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c468 : CS (state 10 0x1e4d75b33987107ca91889c) :=
chk 6 5 3 3 6 10 0x898989ff132571753946992ac92a0e4749921d47898a7829054762ea113123b354ad421659fc4c43c1d1728e4a21e9fa2e1aa9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c469 : CS (state 9 0xf26bad99cc3883e22f07) :=
chk 7 4 3 2 5 15 0x46c1420cf552ccc25a90a4b3f4a5165188b09345afd0d99d6d2340c252c50c554c942349362c545490241a95a64c44f94647c960627c09b491c5466b63bec3f505b182f97e9351da62fe672b0817f869cfd0e14a4f4fd3e598468b2a32c51e4a4b52c4c3a3d3f21d7e1254b50d21a65164fd2382c6c21d3221c7713e5e0a996a9a45bd4afc54fd13f33c15fe07758bd492a2ab5107053151ebb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c470 : CS (state 11 0x3c9aeb66730e20f88bc19fab3) :=
chk 5 3 2 2 5 9 0xb1a1551042b264a94a6a22d4b1b029e8294a6b4b2fe3703139a1a5713 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c471 : CS (state 12 0x7935d6cce61c41f117833f564a5) :=
chk 7 3 2 2 5 14 0x2931b20453e369912b2e94e174a723df64fcbc1f699a2a94a6af5a48a7d2c9abee022829c90294a6a97bee4a25a93d352f4a5338c84fbed72a3045d3c8f8191b4549f95c1428254d864a2c325938c52e4a1968c29de661dd3f97a5613b3f23e3313 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c472 : CS (state 12 0x7935d6cce61c41f117833f564a4) :=
chk 7 3 2 2 5 13 0x297294bd594b53526a96929a4a86f512f7da66adc342df4b9aab6a38bf94a5f2544c96a7292c142049f28d0522d8a3ec7da6645a8c8311d428fabf4ad2f5488f28c3ea029790695aa51a43c5fca45197f354bd0550843a3a8d4157315 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c473 : CS (state 11 0x3c9aeb66730e20f88bc19f92f) :=
chk 7 4 3 3 5 13 0x13586a64899a7253d443ca32161a4c899828a32665a44d2b8e93f1330f7aa247da1e4d6369589a93f1b0a78d91695c3dea2ec9f5a92b62cc4264d34acbb8283d65a8d87d1dcf568902a37d8998794e2564b22d133ed1e1eaa34fa9515 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c474 : CS (state 13 0xf26bad99cc3883e22f067e4ba368f) :=
chk 7 4 3 3 5 12 0x894545086d45439d2d6a4e98a8711d448c52362a454f54950226ab52761aa306d3891556d8a16b7116a6d454febf24a869434050d4ad124aeb68ac14b107aa4a63235f61170f1168191a51cdd2b56e0a1f68143d62a5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c475 : CS (state 14 0x1e4d75b33987107c45e0cfc9746d1ca3) :=
chk 7 4 3 3 5 13 0x15b0506fa89ad94b4f3f9152d52526e54aa2f54fa6afb0f52994d7d862d24b91fd01474f5a78398fe45c54f54147ac768608eaa6869aa9ab7dd662ff1f61fe2a98a669b89a9feb6bf13e939625bd4f64a6a1fd7f0d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c476 : CS (state 15 0x3c9aeb66730e20f88bc19f92e8da394485) :=
chk 7 4 3 3 5 13 0x14d5f83ee6a9d90bd49fa067d8f25293753d4756cc99085994253bd5621fd5b51d7f2503faa4a691a9f294ab16240a9df715029d1b3750e6a1a24fa9c15187accff6f92a2a9587f54543adc149b94f5bca593e5fc0d5b928ab2fe5656c698febf98c744fe6a5f9152aca75894f11705266bf2a29aac61f0d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c477 : CS (state 15 0x3c9aeb66730e20f88bc19f92e8da394484) :=
chk 6 4 3 3 5 12 0x22c5588754846a1e6a598651f4b35f8a913ab358bd41a3232254e12cb13f9165988d5d85fa2523adc142ee0a2250e3d531474fe58898a0244a0a9aa1a8b5fad4458fa3f94ea5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c478 : CS (state 12 0x7935d6cce61c41f117833f25d1a) :=
chk 7 4 3 3 5 13 0x294bf354dd237da2698b149889ba271917681cc4d152c7448e26a7a87050c598a670d17640d0f3ed2b338c70a71f54abb27ead97f27a187da260b935d2c4d529a5bed139f9b4155f68ea1e9693a0d7038289d89a9449df715479430ab4787aa7c810fe8f7d81fd13546d34b3ee065da944fa9f231a696c554725 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c479 : CS (state 11 0x3c9aeb66730e20f88b475fb13) :=
chk 6 3 3 3 6 12 0x496ca9ccfc2153331262133315554195a5a9783ba2c972b3654667ea90b97fa8e55a56142ab8cb1c829254e89954e624ba2ad105f9a28c92f5f9fa56b3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c480 : CS (state 11 0x3c9aeb66730e20f88b475fb12) :=
chk 7 3 3 3 6 14 0x54e37319aa7c237319aa7ea90a2b923622d1ba1897a668d98b44ad94e3d54a5c8a512e9fa9cb997a0a2e57f2b0c7274469732f2fe57190f649499c054a4fd1b5997228f3157c53e971b49d46284b913a808be9588546d2b4ccc495936970499176b4cacd7e15d5290b3f5052b82c0c68a3622cb32849323cb946d434cd2f3c94146d433460a1ec8b24cab2cc4d53f429064b91654cfea92e57f0f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c481 : CS (state 12 0x7935d6cce61c41f1168ebf19715) :=
chk 2 3 2 3 5 2 0x44d2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c482 : CS (state 13 0xf26bad99cc3883e22d1d7e32e28b3) :=
chk 6 3 2 3 5 11 0x94d1d274e9294bc0c819bc2c4971bc9981d3c27489aa49346535a5a86938afa742053a4b9627f91c3c9f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c483 : CS (state 13 0xf26bad99cc3883e22d1d7e32e28b2) :=
chk 7 3 2 3 5 14 0x2863d636ff2470f236a684c5ea4c5171b7f82d49d4ccc61e1533189c842a5ff2b09ea5658bd51940525a68a792ea3a1ea910f5492b51e6a94a32b59885392e5193647031362574d02c49a6d9ec8e070504ad27afd353181935979314be2626689a5d4b045ccebe97cc61e26b2f8d92504d9569db3951c0c3ca5c4e470d0a9416363d52712f0548e069f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c484 : CS (state 13 0xf26bad99cc3883e22d1d7e32a4aa3) :=
chk 5 3 2 2 5 8 0x10d21a68a4697c4c13689a4ea5af97e077a79527f27e4703 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c485 : CS (state 14 0x1e4d75b33987107c45a3afc65495448f) :=
chk 5 3 2 2 5 9 0x1a26d2946894b1b14b4f97216a5cd2ebe2573d4fcf62575f2bea693ab152a630309d8698f13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c486 : CS (state 15 0x3c9aeb66730e20f88b475f8ca92a891c99) :=
chk 7 3 2 2 5 15 0x91a67350c791c151b059dae36979370d135919a6458ee3d4bca0268a953109b5293a3886d53953232d4fe1529acfcbe3d4b528493acd3e26c9324e8daccb59365acc57f0301b44b311c5ea3e94a1372322c9359850a6d8e22cb30f21e54a5aa6cbf8183d8fabf26e1a4c52329c7b1fca568c3c3892f869031fcd3103959f4a152840d694cd7e712856b13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c487 : CS (state 15 0x3c9aeb66730e20f88b475f8ca92a891c98) :=
chk 5 3 2 2 5 8 0x2ac58cfca72cc294f72c69b0309db597e58c342fd571309d26e1b05 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c488 : CS (state 14 0x1e4d75b33987107c45a3afc654923735) :=
chk 6 3 2 3 5 12 0x2cd4eada644feaaadc3454d7e978c197f57565514bdee05ae553226682ffadcc43fdea59a8f4305a72b2f7f9668acac2e29fc3ed691ab6a3a2b37 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c489 : CS (state 15 0x3c9aeb66730e20f88b475f8ca9246e690d) :=
chk 7 3 2 3 5 15 0xf72fd2f43c4e537b6aa297a4e9599213d9ba725594ea8bdc9f23eb689082a3d725d9525393e5587b265624bd3740d373f10f27d56978a313fb5a9f513a9534dd2f1753234d933124e13a4f90463409624d8a8c9c9b4fd3722d0f4cacc5d8de4f84faa3059f858d461e9bab723 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c490 : CS (state 16 0x7935d6cce61c41f1168ebf195248dcd2192b) :=
chk 6 3 2 3 5 9 0xbf458b12fea22db4b2c4bf226979625fa155228f8354e86ff0a8bfcb3a383361c51d3ed32d67e2a2a72e505a78a79397f03 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c491 : CS (state 16 0x7935d6cce61c41f1168ebf195248dcd2192a) :=
chk 7 3 2 3 5 12 0x7aa6d4b2951343c265431330f7a89b29cff549669b816b3d225fe4caa4d123e273f13207ea53d5fe4de1e43d4f29456dff011ff314deda0faf52747aa62a3699374c6862657b50c34499549a6a589c845467229e7a4d899535412960255d3f1a6a8d3e623fd57167470d39c96b3f89a4f03 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c492 : CS (state 13 0xf26bad99cc3883e22d1d7e32a491a) :=
chk 7 3 2 3 5 17 0x14f90a6aa1a464c66eff4343d69a4ea622964693c0c8191952a0a869a3130f5ae869a677b90a6a29d4326a26638b4d3f52eb653bd49a9574cd4b91c0469cdd3213ad11a33f89850e7e14ea563bfe56152994e61a12f0d40463a329e93e9ac8c9a854c8e624d67a8293531c9b8088925e1a997b8a74cd434dc639a252c4e1f2f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c493 : CS (state 11 0x3c9aeb66730e20f88b471fefd) :=
chk 7 4 3 3 6 15 0x40c5d868c154e1e662415721e505529522629a9733324d7f2b12995a6a20ad13d84fa5b4920a94cad43528539e4a925ea528c51cd43c98a54947412b638afc28d5252ca6631b1a254a5251c1c2a67e6388db1e5b9ac54a093a528d19c8c9504ab26450e82a9968c78aa63130a9524a79794627a4ba8e51d4652c0d3f22a52b1e5319 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c494 : CS (state 12 0x7935d6cce61c41f1168e3fdf915) :=
chk 7 4 3 3 6 11 0x1138ca62a53d422ec214b69d363298cd4698ba98a6f2118e4d93e9e9520f647cfe2623cbb28c4858e4fa6c2969a8b4a6661eaa6b1ca6a7a82cfe8707282a694d4f5a251d4352d3f096a96925c91a53c64c7cc66b1b11a8296222e42cb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c495 : CS (state 13 0xf26bad99cc3883e22d1c7fbf2292d) :=
chk 6 4 3 3 6 13 0x46d2b23251aa44d63615250ca55f2c60e65c8483b1c1474953ccb918296da9b4d6369ea6ea1a2695c144141d5124666a98c6d469591b48d96485054fe0e07d1fd4a648e22531b9aa8c64b2d52c5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c496 : CS (state 14 0x1e4d75b33987107c45a38ff7e4525905) :=
chk 7 4 3 3 6 13 0x2ecc780c8c9ec4d2b13931d3791a26a3272948479333d68a4248c8914f8714a4e91258d266a11b3d48539808d18985aa2ca1282c50d13397f3595c6c4d4ab8d91b2364fab649cad37a68a71dc3ca7e46cb14e11ea5284ab26aa748e3743236535394a64618a4ec851b4e656a1a7b07 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c497 : CS (state 15 0x3c9aeb66730e20f88b471fefc8a4b20935) :=
chk 7 4 3 3 6 14 0x12b04e98b2f8ca8c2366245a1e3d64240d291034eb1646cb18a1a29d5342148f29e9a489294eb15022acbf0ba5fcc45594e5191e5fa75323d4265526294ef713354d4b50deaa34696213aa314951ab617dee5396256ca790bd54b1b232908a348652b5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c498 : CS (state 15 0x3c9aeb66730e20f88b471fefc8a4b20934) :=
chk 6 4 3 3 6 12 0x5182fc1d3ec91036594683ca463865c3c40d2ba6903b293b1b98868848f173d4c6062c6571b31e520d33160e65a5f410cb116a34e8d3314a99eca6425248f28cb132c8198e9fca632f5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c499 : CS (state 13 0xf26bad99cc3883e22d1c7f4160723) :=
chk 6 3 3 3 6 12 0x55d0f26a7f27d0d4d89b51c949ba4e4f54962d379f8851eca327a52a6e599fe9f1b16392946bb2af2b159538cbaa33d4ae9e1e66e13f8193893ace52cb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c500 : CS (state 14 0x1e4d75b33987107c45a38fe82c0e44fd) :=
chk 5 3 3 3 6 9 0x12746c29d0a4ea1e49cfc50636a516b9ea9e52cac4fca59293f9396b5065713 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c501 : CS (state 14 0x1e4d75b33987107c45a38fe82c0e44fc) :=
chk 7 3 3 3 6 16 0x27e49d664f9169d050cd702b506d4d9a69aa9a4ea9426b4baf93f3d92b49d1352a6e8f27e0da68cfc8927da62257e59854eb33f899254ad13528a896fa0a7a95d3c2eeb334c52aca9ea6cfe5454e62e6b3f49ca9936bf4286f1fcbb47846d449b2a2999bc6c53c8f2fc9f8da2693a8c4fa9e53d0f485252d72ba68274ce38cd41fc9fafc9d66cb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c502 : CS (state 13 0xf26bad99cc3883e22d1c7f4160513) :=
chk 7 4 3 3 7 13 0x2667e1be36b50de4bd255a926558d351a6e8b08d7e93242818bf4994954e1fa8d5589307722d272f1fd375181772d46cbd254fe4611b51cbd274fc8dcdd4ad124e49c2867f8789ea567f93a75960a194a9d21c91429fc37c9e3627f27838a5cac9fc9d1b1fc3e8932726f5c82867a96ae4a4c94ba4ca742be8b9fa1e93a95fab312f93886a9252cbd0746854e4a50cfd274ac5251a52cbdfac7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c503 : CS (state 14 0x1e4d75b33987107c45a38fe82c0a2507) :=
chk 7 4 3 3 7 16 0x8b0bf459a25986f4fa4ef72ec5a98e1729fb14d326eb22c63b3f44fa2c59a1a4d91b0f1635293e50915434a11c4fd468b34db1c345211b54a58a1a9eb4c4fd4d456be27cb35ae7aa9a8327498bf2d411ed152b4c26cfd2354a5893ec705ad7eb6598e3273581d9ea8f2645f11a8aa7a5d2d443d2f4858ea55dcac345592ce2a93a7a2fe374313e12154527526b6a5688f7598f76386b95a865652f4f57723 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c504 : CS (state 15 0x3c9aeb66730e20f88b471fd058144a0d0f) :=
chk 7 4 3 3 7 16 0x9926ea65cc6ccb27e5d9564ca5649c3405a69a92a727f18d2995d7c38807d3b4b3f9332365821d36f714f4ea6ea192b52996489fc43a9e36b32465d8a72cc9a8fa95a52bea944350b238d842cf50d92b444d63629c54d2949a745ca965621442cac8d68bf49291a294a12345b56392a5e46ca656c7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c505 : CS (state 15 0x3c9aeb66730e20f88b471fd058144a0d0e) :=
chk 6 4 3 3 7 12 0x14f4594e4d9a2978a692f86a2c5f8ded127d1249c9f4dd662434f13768cbc9f52c6d3f25e26d4a17d462a701525378d88da4a68a647a9a64893592a8d3e27c9bc6d662358f23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c506 : CS (state 11 0x3c9aeb66730e20f88b471fd04) :=
chk 6 3 3 3 5 16 0x40d0f4f41526d2cd5d4f4a7879034d52f80a529fbd45360613aa931cb31673d878b331e0f2520f2d24a96a7f1313f31df687c548da4a83893a974d1de5e41eb243c26c1f028983fc6e7f0d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c507 : CS (state 8 0x7935d6cce613e556fb) :=
chk 7 2 2 2 6 14 0x11e42c35173fc485273159a89a5a0bbb69549148c4b5fe4491ea58a844e677f30a969ec8f28e1aad09528d1a2772128d3348d5a0af4da5446c548904fd9b0f4293f3d946c59e8668f651b166a334892965a11f2b27f2d4d53328e1b110ad28d8a47a862153d2649d0a562936ad14a56a3e7e31439a26a194649ab496a964f2512962890b15239a90f1e489286ad8aa5a92a1acb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c508 : CS (state 9 0xf26bad99cc27caadf525) :=
chk 7 3 2 2 4 16 0x4f6764ec6f29666c514657e66cb4ad2315f2756fa58909fb5718b3921a3baae5f850b14a56390d5d9e53316299a763e3f4a9274afa2e9eaa649b14bf1524449323d8a2a54abb0fd48d5a5498a5fb1e7e3f44adfa9e91ec54744e5faa51fa9f9329d57868854c36be9ea468bcfda643423d119da8295a465194a4eb145b4a537a2291ab5ee15a629a25fd7d434e457a829ca7f534f64f13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c509 : CS (state 11 0x3c9aeb667309f2ab7d49196ff) :=
chk 5 4 2 3 6 10 0x1fb2b44d153351f15a9924631439926fd23458cd6562565b899136388ecadeea7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c510 : CS (state 11 0x3c9aeb667309f2ab7d49196fe) :=
chk 7 4 2 3 6 14 0x1331f47411d4ee666f8f95e47c344ce3f110668677e98a46a9c99b187e86299b759aa9d1da189511195cf4314cd95cd51d11da69530d99854acc59a865091256a6408697378c52b51563cce76286cd23a8aaa2ad0a19e54ec54cd0d91c3c51a660a1aa35f2da9d4b24c9927733879a6256c51338fa570d475ee2548914244a655f13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c511 : CS (state 11 0x3c9aeb667309f2ab7d4919511) :=
chk 6 4 2 3 6 11 0x13d43d1d053f167ba9c999ea3b2317648523628cd19b414cc8d9e8952b499926c57fcac11b2b49d12257559c8fd12b539169fb167a27aad8ec4c47d3f49cafccca8aa69fc5e270d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c512 : CS (state 13 0xf26bad99cc27caadf52465441fb13) :=
chk 7 4 2 3 6 15 0x1fe8ea1a9c8993453922c4598e315a30f2ce764ec19e76c7504bf9faa7310545134129e1e475154f67f2b21a9fa722ecc72bd3f28c225159ec35396894f1f2823453d9d8ee9584753d56b24c57f8ff8f90d0895955930b15614f67f3317e988a3a9a732704ea7e5796c9fa875d4ac8f18b339ca4e24ec513f23d8b3986a3b17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c513 : CS (state 13 0xf26bad99cc27caadf52465441fb12) :=
chk 5 4 2 3 6 9 0x26ad110aa7287172949699a9ea6250d3d47e1e4753d16da991e54686256670f95aecd3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c514 : CS (state 12 0x7935d6cce613e556fa9232a20fc) :=
chk 7 4 2 3 6 13 0x10d08f9ea3e47c57c5d2754e1a2963b1319aff23a4363ed124e50ca1c8d8a14a1fe51cc53da1c8d2b8ea2e48c5291b2b3fe2a24644a72c52ca9190a539a22947146c744a4a3224e24688d28e4693c56260c55dc3c4fc8f4cd1f45d8a93c4e1aad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c515 : CS (state 10 0x1e4d75b33984f95527df715) :=
chk 6 4 2 4 6 9 0x1172a546c51234cc57a8d8a2433729d5563ab44ad8abf0c75289ea8d8a24d3349c52a4ea348d5a2b44aa4ea35fc9496851ab66e0ad256ab4723c7999a46cb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c516 : CS (state 10 0x1e4d75b33984f95527df714) :=
chk 7 4 2 4 6 15 0x1d4cb48c930eaa313348d2f64a6c13abf2bd2727093ab4a39284964e4dab4d34a869ac4a5ab59648d2549ca763869c94a32549924aad5fc3425f5909d93a4699a8c91b2e1a48c91c3463916498fe51a4e4e88b40c7f9f93f48d5f258393913b90a7291a5e29e665792329d2f9fcf4ada7e99a5f2509528caf2fcd3358885195a53ce54920e24d5a18d392b547258bb14508f2223252b58aa5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c517 : CS (state 10 0x1e4d75b33984f95527df4cb) :=
chk 6 4 2 4 6 11 0x2c71f0a36496654c952b0c592941494f3230adb58f2276ad7eccc3f5352a4c58fa420b158e7a9aa831f828ad1632b47e3a334b14942c67d92a3aad2a4c591c0c23b03116a348d5a1f4a762a2aff (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c518 : CS (state 10 0x1e4d75b33984f95527df4ca) :=
chk 7 4 2 4 6 11 0x3444f62292c8c2bc439da2e45c8b93693b3435b452591c1c2cc95afe4a0bf9da8e1a24a91b16227fa2ed30f7929fa2764b49891cad661669ebf49196b7fc44a5a569e93a29f6f4f677253d84a916c52fc2cabb2517e388bf2764b1d24b174782b539316971f17e56c9417e72314bf45d3392a2d4618a4c9165fcf456a7a2a4c524c8b0a322d5a59966768bc960f03 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c519 : CS (state 10 0x1e4d75b33984f95527962ff) :=
chk 5 4 3 3 5 8 0xa1b2d134ceaaad063a7e8bd0c8fa6d5b15146cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c520 : CS (state 11 0x3c9aeb667309f2aa4f2c5fd17) :=
chk 6 4 3 3 5 11 0x10763a942fcd34e90a66851a4ecd599770d24aa10bb40d1e4ca548794b1773f9299a4e63a2554d476a24750d45440e4a8ea2a934b44b4c6a3939154751aad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c521 : CS (state 12 0x7935d6cce613e5549e58bfa2cad) :=
chk 7 4 3 3 5 14 0xa332cbb253510991f61a8e8a7264bb3ee87232069f93f545f610392d0d329304395491246529f46f83a2a0df3321a9909591a9e1e25f2543491c5497c3df60fe519772508f9766f4fe4a8ec8e0627e7f23d0f3ed2f49a6c21ecb2ec9193b49bee2a8d11d434951471cd2f5fc9459c55262cc991be4727 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c522 : CS (state 12 0x7935d6cce613e5549e58bfa2cac) :=
chk 7 4 3 3 5 13 0x4391ebf48c08ad862681a8d073ed8ea5065a64fa4984cc8d2b24c44527274bc49a463ee5e889329b0b09d5f653cd59a3347da3c8526424cee3ea8cb34ec34061319027d475965d9265293aa112f24d23444bb29c3fa3e4bdee8785d57b2c5f89321d965da3c31891a0ed343a161a2cc87b2d0323c4e90a2467f44caf65a065d90347c94206879ee579f596a78296d0aaa8a5a5f9f442c353295 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c523 : CS (state 10 0x1e4d75b33984f9552796099) :=
chk 7 4 2 2 5 13 0x1a64d9f64a68acc96aec1668b2244951f50c93599ec9b6384c64292a85771d1762ccf740d369383caec9310e9787924c6f5d86f59a6d2792ab41433b8188b34e260a4bca26950b38ba5ea15d892a27034bcd328c061449071312e41c1d0f43aee62fd09b1849511287989234cd1145c3cc75273f55acd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c524 : CS (state 12 0x7935d6cce613e5549e582614ab3) :=
chk 7 4 3 3 5 13 0x1110fd3fc4c88c3c94a4b074b42b64aa89a31f1a21f4874b64a20689c952d569051a654c960e2c32588c8c1f5032455a838a3c4ca5a4f07578656623ea2a82d061e93146147390aecee72fdb7a9688a86147259381de4a67123154dea1926ad4443fa8e0608751c15252529686f95bf60e50cd14c61f17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c525 : CS (state 14 0x1e4d75b33984f955279609852ac976a3) :=
chk 6 4 3 3 5 11 0x1e52d4751312a7e95a8aa3a98827295919134996843bfd07172c68e95a3ca5b25096d2d26afa2a919157f92d4965efb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c526 : CS (state 14 0x1e4d75b33984f955279609852ac976a2) :=
chk 7 4 3 3 5 14 0x9cc1c4a8ea4d98a26c8331a6245bfc979fe20c778ba4c7fa266f0de891063fd1341d2a34c5f1066f44a1c21f2b14e2290f1347dfa254894b54f8384990ea1a06fd4752d929ec8b888bfc4a926fb2469da5f138a844d659c95489cc42d85322caa89285fa22490cc63a18a4dc852307f49c4c899137ea5e9111f4398a4d9e64aad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c527 : CS (state 14 0x1e4d75b33984f955279609852ac974af) :=
chk 6 4 3 3 5 11 0x1270fd455076289156a4a68a4c919a2419ec52cc93da561ecde0f70545d2b3f60ed322e07d3da2e56b164a9a83252691c962afb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c528 : CS (state 14 0x1e4d75b33984f955279609852ac974ae) :=
chk 7 4 3 3 5 13 0x7f8ff4d87fc0cf6fd23c43bec1032da1c6f92888b4d0345c26e06fd11340e4a12f45a4b137ea8c1fe4afb62aa43ecf24998a485110a1c5cff250ff3fcb58e47d314743f923250c73e9163f8ff1fe7d1fe8b1fc7b3c9a248c4c3f9224791297a5afb518246c792a3b030871be4a8a92524b2323aff819e536ad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c529 : CS (state 12 0x7935d6cce613e5549e5826148b3) :=
chk 6 4 3 3 6 12 0x7f5be4b034550d47c28cd392c4d0f17e89895a6341879252160e20b1341d032168e93069a2681a1e7ba1c82a1a43a9d2a56c8c4e55a11340c85498f251ab64a82a2a49d0543ccd4550d28d2b17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c530 : CS (state 13 0xf26bad99cc27caa93cb04c29164af) :=
chk 6 4 3 3 6 9 0x32c9b34c668eafb0a74144ec9626314cd4544ae1a2b64a8a9d5f6930c53e935455f62464b2311a938314a9929128aa4df6152c5275a717 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c531 : CS (state 14 0x1e4d75b33984f9552796098522c95cbf) :=
chk 6 4 3 3 6 9 0x40cfb08bd0cfe89a5e1fc714948ac9d2624a7ea4e06ad1164c62e8f9fe4c52f1264ec944ee06a5a4293c5e26434498f72549d354bc3152f49a75f6a3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c532 : CS (state 15 0x3c9aeb667309f2aa4f2c130a4592b97cad) :=
chk 7 4 3 3 6 14 0x12a8aa5ea711d455fe12f99a2a81a1d2ecb14387a6622a9ca62ff4bdf60fe37c94ff81a6c99a4a26607c637f8f68b10f258991d21d258182aaa5a4a8993e5e8749cff7da8c4554611398b148d27f0d4554e96a3a3e83fa3a9b25a97a3aa392c8c4787bcbc37a5f0f658cd1463fa4f0d27e3fc942ac55f61f64da7e7f43e069309325e22d26fb53886d6531214955344850324d2798c9492c752d4554717 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c533 : CS (state 15 0x3c9aeb667309f2aa4f2c130a4592b97cac) :=
chk 7 4 3 3 6 13 0x37cf5157f89b438877d91621e939bc8b0d690936fb40c45c4d2622683a467da1d1f3fd460ff0d454fd23e2e10565832d0e82cf52b89843c4d277dcbc89a7e7ba1e2347d274f72310f6591343d2b4ce229fa2a7ebfc4584693a6551a5647c5d4ec5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c534 : CS (state 9 0xf26bad99cc27c3fd62a9) :=
chk 6 3 3 3 4 10 0x7d8c91952c54889971d13546854453d251b2914b1d13532e5b61248cb41d0a23acb25d074a532f5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c535 : CS (state 10 0x1e4d75b33984f87fac55103) :=
chk 6 3 3 3 4 11 0x19651c14272a525d2382ae44ae7e9199b3d0f68da4652c6432cb99e9114fe331d13d8e92aad0a726ca54fcbb8d8794f5296592ef5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c536 : CS (state 11 0x3c9aeb667309f0ff58aa20517) :=
chk 6 3 3 3 4 14 0x11b28cb911b0955da3651c1e5290bd4146bb63847c14f5a8cb4252ae95afb2ac93a1c549cc745191ba49eb3504a69f1b15b078aa3ad30a334d4a91a0f19 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c537 : CS (state 11 0x3c9aeb667309f0ff58aa20516) :=
chk 7 3 3 3 4 14 0x11b2225691524d969b06f3ed5a82a5a9e932d30a1a3448d964ca6ca1a4e0a32cab24c48ebe49aa2bb14b1b7a843d97232951b9acac246738d89b25c7f7d99651855ab53547490c15a69f2aa3e93243ca19a82e60e5188d4ae9e7d19651a9c99828a741d13111214a31f57250a962a0ff552663a191525a65590e3ed331f643150d3aac755a4d41437da1ca756c5453c763232d334bca1c1c8392d8aa8deac7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c538 : CS (state 10 0x1e4d75b33984f87fac19303) :=
chk 7 3 4 2 5 13 0x11f15a286a32fc9b8d99619b2b2fd1f7eca43d56a5f93f050cba6e5656c4462c8490996486268f8cb46c5752322d46ad29aa8aa4bf7ac748d9a6a8917a182828b56d0c9b5f84848b69845a15528b8a352ca7a1ab428c9b5b552a1ad48dafe3a11b5469aa745d8b31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c539 : CS (state 11 0x3c9aeb667309f0ff583260517) :=
chk 7 3 4 2 5 16 0x4e462cb5054c498c7462961359491532248ba492aa8cb529475ea45521476025d52d50d1d456631b272314a914a7a95b1522a62cb427e56fd8d89ca874189931152a1c6e3aab0a5d365228291d0d494c494a631b8abec8da0e3149f1524a93ead22cab8a855ab49f7e814b3956cc63a13ec5255394760ad3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c540 : CS (state 12 0x7935d6cce613e1feb064c0a2cc7) :=
chk 6 3 4 2 5 10 0x286ad0ad2ae9e48d494563e05f56c76620faad28c8accd2383a02d311a08952cc456d563a25ea1ab4ab8aa0a504a721ca0aadfb13098cfd4115b074462afb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c541 : CS (state 13 0xf26bad99cc27c3fd60c9814598d2b) :=
chk 6 3 4 2 5 12 0x29a222a0cf52d47666a18888f6c53f62691aac27b3141d2d4a84686d47a5a4d91731548a9475560c67f2a4ab9193ecb10f2ad8a4a5eafb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c542 : CS (state 13 0xf26bad99cc27c3fd60c9814598d2a) :=
chk 7 3 4 2 5 14 0x2228984d9f48b56b4c7a843a7c9b13ea0ab62afb23a45a224ca5a7eaac43d962b5f68d898ad4ad1132759655a371d4b5520a598a7aad06f4453d4c51d5352f2a55b15415a64452f09f4dd9651c145348da769f3ecf4a09562ae6651cb48d91b53a669693da6cc58b21 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c543 : CS (state 12 0x7935d6cce613e1feb0642ae2319) :=
chk 5 4 2 3 4 9 0x15d18a45cb44fd8b354748da569f0bb529f6a9152b51139f9464fa9b17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c544 : CS (state 12 0x7935d6cce613e1feb0642ae2318) :=
chk 7 4 2 3 4 14 0x5ec5062e506431522a52820d4ac5b0cd499cfc2c6c59aa364d62e9fd0c4b58e90d542a48b215263d94d4fd214b58a5693e5049f2fd2199846d16b94fcb58ecac4ad556295a4ae3a8b94313f1b5562b1f04095b412a5fa13254d865a90a3b1311b4f82ab14cd9096527e7e21c69c86264ccd38f9634cc5493e99d348e93e5dcfe573d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c545 : CS (state 12 0x7935d6cce613e1feb0642ae20cb) :=
chk 7 4 3 4 5 14 0x23633a323b92a7bad4fb26494a628ea465691d1028e95a468f32320a8ec4d4e4ed1348df644d314cb1c91866a7b235366a254a94ca2a2560a16a4eaa4ad4f63b2111a2a51282a5a31c53cc68617c8e91a82a252647529898a731d1d4b6472b0a34667620296a6256a32c791a3a2b49969a361e6569f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c546 : CS (state 13 0xf26bad99cc27c3fd60c855c4194fd) :=
chk 7 4 3 4 5 14 0x1314651f4745a54a9d93b8fa7f1709f235419a82e66aa0a0a8eb45a651a2f1b14b4694a4d63e4d51f9e91d5354998a7f331724c9774754168a2f4310f19d05bba824ce3a3d8bf0a0a65359ea8e5299b3328e9994e51ca7a088946a3b432673f8dcac4ae7a9ca5a344152c7314bf44cc42ed0531d132b13195a7f2d25b39a0899a72d10a55498f2b4fc9d8e846a7f2d14a9f93b1d12d475129fa7268d062f13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c547 : CS (state 14 0x1e4d75b33984f87fac190ab88329f8ad) :=
chk 7 4 3 4 5 12 0x34d1912b639a29fa2f432560fba1a42c7a69a212d34686c518e9ba0a949f1292958a14ec746e2a1471728349286957aa3434cf64f91a990854fda64b4d34653f91a2627c9b8da56295153d55d22a44c8f2356ad114d91b1e871d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c548 : CS (state 16 0x7935d6cce613e1feb0642ae20ca7e2b2371d) :=
chk 6 4 3 4 5 12 0x85b6973210a0aa6b7174d45cc8c4790ad315253e2e4585dcc66aa32624c4a99f8a72635b8bd0c1a6a990c4c429725f847932a9898d12a6872b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c549 : CS (state 16 0x7935d6cce613e1feb0642ae20ca7e2b2371c) :=
chk 7 4 3 4 5 13 0x29ca394e632a433a34948b52ed1a4ad4a4f52d66ccc4152d95c4c31f3d415a24fb4c8a96a4f59a45421e2a66cd4f5468bf48cb944cd38288aae54a8525282a9a4593e05398a32b522ca3bec96a7a46d0e6a505153ec82a5252bd445602415ea94d3d432528aa829aa87318ba8c4a90528246a7a254e69194698cd47ab4c255eaa95d94d4c57e99 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c550 : CS (state 15 0x3c9aeb667309f0ff583215710653f1591a) :=
chk 5 4 3 4 5 8 0x8ec5c469ea232a53d63a3d60ac711d5293e1a7054aae44151d9a91d4c62eb5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c551 : CS (state 11 0x3c9aeb667309f0ff5832154b5) :=
chk 6 3 2 2 4 11 0x2da9c5cc44991164553efb26c117509ea8b40d132a5014caec236b99a936898808bb9aa331d3d55226b014c5193d51d1727ac6e2e23b194c49b3d6061528fa323fc6cfb3353ea3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c552 : CS (state 13 0xf26bad99cc27c3fd60c8552d176a3) :=
chk 7 4 3 2 5 14 0x2464da3a0751a252878c9fa11a87899f45dd331e69691c5c4da644490e3c8fa8c93644d1afb25a9a9fa0f2633e87f18d322726331d1b7d8234f25718c4d4fda0891862614688ad0505444f27f0fe46a0e2e9510689a3a8d87a96c5d2347ea3688a3a8c8be633e87d26691a0d32504a7a331146d2f7daa48291b7e859e5f1d23539335158087b45d353ee3281 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c553 : CS (state 14 0x1e4d75b33984f87fac190aa5a2ed44ad) :=
chk 7 4 3 2 5 13 0x631113ee2a8ea26d34642226312d4bcc69b23666456467e888a332d474fd89b1c44d213f90e52d2111d90b4c8ec4d171723a4d84dc7636a6a22282fd6691d116874851b89c0c1a6469270745d1b7a91126e2a20e89a2e8ad0446c45fa95 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c554 : CS (state 14 0x1e4d75b33984f87fac190aa5a2ed44ac) :=
chk 7 4 3 2 5 12 0x46c81a731f3d5194c45454146e0649cac9594f2f4cc8ea82a48b65051741d0f132064551f4a92b4a5394c51f53906283038984694e3e98b2b1fa62c4c22d8f198892b3f491b1c4862669a9e8b839ec6993644e5e8382066520d2a8711b2a6431d9882829596c8517135458a98f72d4ac6c194834abf446e6a94a3aa97a890a6ca912fa9c748ecd60299 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c555 : CS (state 14 0x1e4d75b33984f87fac190aa5a2e972fb) :=
chk 6 4 3 2 5 9 0x13e63c451b282a69236394127e2e27c4acb49d9aa8c51a36428d15691b292a3a6a429a88ba6aa32824f8da56c862315 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c556 : CS (state 14 0x1e4d75b33984f87fac190aa5a2e972fa) :=
chk 7 4 3 2 5 14 0x12b22e3dbf4ad26a45c8752d357e9113f5214d60a0f647c75054fa2c9090a29b1d4865e40c89a068b117174cdfa0818f690a2ca94bc4d1f8889305744d3363a2e0e18d3b4650544d0347a36d3286629fa14b8aaa51d22683a9e99b1c9f11bbba468cc0cfa4dd334ec2d90e90c4c50e971b26a4c63a82c0d164454d087a5a629d9052727ea0b1d898466971d4450581a2d2311648e028ea629ac6e2ea3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c557 : CS (state 14 0x1e4d75b33984f87fac190aa5a2e970cd) :=
chk 3 4 3 2 5 4 0x3ec8d91631df6ad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c558 : CS (state 14 0x1e4d75b33984f87fac190aa5a2e970cc) :=
chk 7 4 3 2 5 13 0x4bcf746d1312981bf48f2261415362aa3839328884b626a326dfa26c89a3c8d84d8b6632369f3ea8c7a8b0a871196bed8aa907b8d9fa88a423dc69a5c262a6a3f492fa6e7da8d3e245a211d484f27ba469b13b4591f3d91947d1514b4edea8ac86922623f4bf1d07ba5a4707ad91f3f43da4222e531545d2ad30a74b6421bd3948d2a438f551bec11721698a5c848725d2322afb51c4d8ead (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c559 : CS (state 10 0x1e4d75b33984f87f2c60b17) :=
chk 7 4 2 3 4 16 0x2e49543410ebf2e4fe21a3793a8e8c67f8795646c6c55a3cbb10d5d956508bb50e4649d669901fcfa41c943bae54a21d6611a651dd27292932ae268aa8c48d395d85fc6c8da26a309d9fd2f5191ebb27293a8848e969faed1ba1c1c41d2a4e887236955f94e257074993e558ab41d46055368fa9547532d3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c560 : CS (state 11 0x3c9aeb667309f0fe58c162c9f) :=
chk 7 4 3 4 5 12 0x1332306497e858d932b323ca313d8882547f8da15664c83fc6cf55187713549e466323c7a9234f64e790fe9d65c0c53d4165a7e24aa0ace364987f2769fa5691acca7a824093b49a46cb93c1c81a568f85f9f4954c852c0d1e97899838af07991c0d969b0fa4a88513acb031a7e7d4aa6606d3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c561 : CS (state 12 0x7935d6cce613e1fcb182c593cab) :=
chk 6 4 3 4 5 11 0x52d2b21acb46c8d9a6938bfa3acc4b64a7aa5723246a192b2667611e6f265ea4452593891a1a49b2cb321a9923d362e50d24d1b0f04ba472734cbf8689534c8d638994344eb4d6713 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c562 : CS (state 13 0xf26bad99cc27c3f963058b2795493) :=
chk 7 4 3 4 5 12 0x1cd394952a86c1c4360ea3accf70ee4ed8e07fa0c3d668a8928de7f4bd0f234236be93cae0ecb12f92a56063a564aa4a1a4353d95cbe0ed324e32c8d49d8e1f5272656627f2525e9fc9c8d86c4c2951e4f6761ec9f9669913a4da3e4a23d4703 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c563 : CS (state 14 0x1e4d75b33984f87f2c60b164f2a9252f) :=
chk 6 4 3 4 5 15 0x63a6481274a15791ea190d899ec46a1c31d0d46aec7b92341cf786886a1d769b0f62ed0e4b81ee0e954d8cb21d4e0fa96a7a954cb4c3e90e3dd133b8699ee7b3d58ea3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c564 : CS (state 16 0x7935d6cce613e1fcb182c593caa494ba46a3) :=
chk 5 4 3 4 5 8 0x439f4a7a4e7718d1310e44cf74d63e07d439fd27a7acc44d0ec70811dcff03 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c565 : CS (state 17 0xf26bad99cc27c3f963058b27954929748d4499) :=
chk 6 4 3 4 5 9 0x197032229ca868da0e95136328ee639664f44f4c7d49f52d4ac942ec7f1f4a72bd2a0fabb59bd49395e5d9669a832cfa83d85370d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c566 : CS (state 17 0xf26bad99cc27c3f963058b27954929748d4498) :=
chk 7 4 3 4 5 12 0x9b27a950fa3f8d389c3453ae45a9362a2234de79a782554fb0c963e20637a6c4e4de86a549d2361e25a7f2bc1ed4e8d18e8710e9d49e26cb0f6439a61ec3dc299fcf695acc69aa30d1a6c79287b484a8a4f0d5ac1c3d51a939072361ad4a89828a9c9d44cf61968da4e7d379fc9a98d664b88e92252c943e90ea725da685 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c567 : CS (state 15 0x3c9aeb667309f0fe58c162c9e5524a5d22) :=
chk 6 4 3 4 5 11 0x8897e3d492d3cbfa684ca9f1b4467f0312d14b2523e7f1314159a230f2371f45450566898a7a5ab343cbf32d3646a8707 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c568 : CS (state 10 0x1e4d75b33984f87f2c60917) :=
chk 7 6 2 2 5 18 0x16a4a83fa4e4aacca7059c0cfb3f8e64e8a769a4cab568ab4782f9fd272cd47250a549c599a6879574956c55354741e54624e49a3d350f2a32b5f619afb29d1d4b4ad8d87d505354551d10a4a8f293ab481a8d662b447c3d56f511a48d4e5984ea4c8aa4e7aa54870be8d56828e36fb2370744d1f0d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c569 : CS (state 11 0x3c9aeb667309f0fe58c122d1d) :=
chk 6 6 2 2 5 9 0x1032949312531e1e1660690ab432c938784ed3e506472532d4381bd42f2a77aa7244c3dc8cab5aa4b0d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c570 : CS (state 12 0x7935d6cce613e1fcb18245a3911) :=
chk 7 6 2 2 5 16 0x7d1d55d1032cec32121452a549382470f4ed2792acd1b44cfb0794fc0d5acd0548f64a95e939f64ab50fb09552967254f5215696b154d41d4fe13655c95356691a2ad2327e91bec5986a3691e3d9f52a23c4a8fa469ec23cfa9f2ad6b0d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c571 : CS (state 12 0x7935d6cce613e1fcb18245a3910) :=
chk 7 6 2 2 5 14 0x93c0d357aca49598e6993f53c4e6bea88a8a6ca94fc1cb1c7e0619c1ecfeb34d49a93acb2a44d952ab87c943d4fa4ae4a4acb492c4c659662b5f6898598fb5293ead92c542560e8da5e9f84aab54e4f47aab666968acbd4fa14e36ab49d27a7da6857a4e3f90ecb15289a8d6a4cd030af7d96199b2e6a2c2cd534ad1f64b0d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c572 : CS (state 12 0x7935d6cce613e1fcb064c5d569f) :=
chk 5 3 2 2 5 9 0x15e3c93aa314d2b62a9aa4b1b12b4ee2afd4fc8f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c573 : CS (state 13 0xf26bad99cc27c3f960c98baad3d1d) :=
chk 4 3 2 2 5 6 0x50ca924a9ca6256a1b13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c574 : CS (state 13 0xf26bad99cc27c3f960c98baad3d1c) :=
chk 7 3 2 2 5 16 0x101166712869504ab35f689d04d314a8a96617e44bed3f44d1f29d33a18629dcf533bf44a94a3f49562a1b1106fad889998fd5994e1126b1c4a921a9522ca77dc6c13ac53d4cd1025fbf6822fc890d32d3f50d89a8c87849e1ea548cb344cd3929392934129239c95fa96844bee2a8f91b24ea728cd386ab43f52b495f626692a8e260f52b4c63f6ea54bed331fa93a6296c4e828f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c575 : CS (state 13 0xf26bad99cc27c3f960c98baa9669f) :=
chk 5 4 2 2 5 7 0x5b1eb3b4c4a3202929ea4a94756c6c52d3f35a368289dc952b46dfb07 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c576 : CS (state 14 0x1e4d75b33984f87f2c19317552cd3d1d) :=
chk 5 4 2 2 5 10 0x3fced1f339394c49cab527031a6224ce1fa56a4e871324a988992b48522e1f1b28d2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c577 : CS (state 14 0x1e4d75b33984f87f2c19317552cd3d1c) :=
chk 7 4 2 2 5 15 0xbf4c52d08fc1d0f92aba96a942548b9594e699bc958244fe37c6d2b8395c5681bd2a19d165190ead28693b364a9a88da2695a76ad96899132529129ac04525154490a4cab5fa28c6b1bc98cec31c8c2560f2b7ad044ed1b1fc86a1d463785192a8710e8d8fe6f429a43ba2a0deaf1fe0e1255be7242bf47ea4f05436260fd44d060693 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c578 : CS (state 13 0xf26bad99cc27c3f960c98baa964d3) :=
chk 7 3 2 3 5 15 0xb0a2d4a6727ca34ac146854b58a8ea1aa90c551a429fa5e52a2a20d3f1dc8989abc5850344d4a0de2ba5e49890bed3e4aa952392a5a44e1a263034363a5b50d14b2524b318aab4274992351318d2f2029295a93578b8a66935190f07 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c579 : CS (state 14 0x1e4d75b33984f87f2c19317552c9a503) :=
chk 7 3 2 3 5 14 0x1261260be9323513474cead45a9c4581b5274356afc4c4bf49a7c8084755a4a9067f077569124aa7d1f5288f93b50ca75051f2fc948ece6624e49d94f2547e46a315a1254c6a2ad4f8235779b90ea7a467f0b79ac7f5694d475129f519832a4a35fc6c266a8d349cbf4a589f8da77255193127cfd18e518a327df69dc952707 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c580 : CS (state 15 0x3c9aeb667309f0fe583262eaa5934a0513) :=
chk 6 3 2 3 5 14 0x22cc752a47250c74595f0d08f031bf55ac71dd1d25496a3aa952a1a4ccc524b274b6622fc6b8394b2be46a3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c581 : CS (state 17 0xf26bad99cc27c3f960c98baa964d281449f693) :=
chk 6 3 2 3 5 16 0x15245ab43c91e9f12a92afc4595209f2369a4c90233bf4ad23d11485122b48f8aabc2a6970712a908ad1e4958a814516ad23c77254a9529122245492aa54564ea3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c582 : CS (state 17 0xf26bad99cc27c3f960c98baa964d281449f692) :=
chk 7 3 2 3 5 15 0x8d3684b8a9127315a4787f23d8e4f8a19fd7e63056d0429a36de3071b3f97e1315698a2fc852fc549d15a6ae36578a5cec954ec1c7f1ea568569c45f404a698a2422c8d629154495d485155692aa514a3148d4492a1e55b234f84f31c26ead4f8be57123a7889a59fc8dcbc3fa9d0ea3049d6a9f518f50cefd6385296a4e9273d4fea31bd5e83 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c583 : CS (state 16 0x7935d6cce613e1fcb064c5d54b26940a24fa) :=
chk 4 3 2 3 5 6 0x47ad49518a7e91e9f14f4faa4bf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c584 : CS (state 12 0x7935d6cce613e1fcb064c5a46ab) :=
chk 7 3 2 2 4 15 0x88a731f49d3f5046391f4fc9986c94ad18e24b5fd185aa54c72b90111d43536ad21a8eb2c3351d4dc463e2244da54cb24e4dab4a593a7b21d4e214ad62846f0a4cc366623e99b2d1b27b1121d530f2268791f8895b2b4af8dbdc8da229595a9f11b53c15d4656c9cc7222f74f91b435439f91146d27222f74fd5efb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c585 : CS (state 14 0x1e4d75b33984f87f2c1931691aa93efb) :=
chk 6 3 2 3 5 11 0x95a771111b5a95e6289b9fc349f91b9ea629cbd4a511b86cd42a53551a7a9fa5f252229f93f8d93d4fe4b15 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c586 : CS (state 14 0x1e4d75b33984f87f2c1931691aa93efa) :=
chk 7 3 2 3 5 13 0x13329c9980a6b1b2b51123a1360f27da592aad2a64a105a6c34a8a672588859a6a98ad48ed04a3aa34f04cad414f85a8ab4a94d967258d84ead4a92b51f15a54c9546121c9ab5514d4c5414296ad3c9532565c0c6292a4c87d2a4c740c9565e4a99951206a89f54107fa8c9451cccf214f599f45492b255283d9f56b07 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c587 : CS (state 15 0x3c9aeb667309f0fe583262d2355278f6b3) :=
chk 7 3 2 3 5 15 0x24a95cfc658a5abe9928e4a56c7c13695cf495cb50d8fa4f071469f84a9332569a4f1311d2bea266a7e264954fd5af70ad4f4af4750d4da6a4d5ef0f0f719c634051242883a729a8e2cd4550d4452a0e307445154051d4353f40d1b4d8894454a1291e536ad08a9aa02a520438a4418d052c8e295929fc44d0f4447d335123dd0f46c92a1b114a94a224a50a39abd532a7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c588 : CS (state 15 0x3c9aeb667309f0fe583262d2355278f6b2) :=
chk 7 3 2 3 5 15 0x4a606b511d81a1ad315a13cad8192130b0343443c87a4b1f1119f9fe068dad52a0ff031ddf640a6c20697a55f644c7da270d47c80a4aa7a37035aa8c4fd2b43ccb4a8ad1b5354fc5f15a8ea7292c7d0f81a9c87a6a9d946839f64ca4a43ca3265133eceeaf11a0fb253dc8e853a6ca392c0d1509fc95154dbed5ac7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c589 : CS (state 14 0x1e4d75b33984f87f2c1931691aa93c7a) :=
chk 7 3 2 3 5 11 0x533fa5e13242a36b52b6069b1ea92a263ed1347e1a46cad818ad63a8c1f49929d52d301fe0f4b3588692f1f0a32b95b034fd0f4d90d21a56a4b3f43cf78d94eb30a325d3534e1a1254ed7cad818a896a7f0fe8f95b0344d66cb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c590 : CS (state 12 0x7935d6cce613e1fcb064c5a452f) :=
chk 7 3 3 2 4 16 0x9988b498f6ad13b86c4505057c34952d4f64983dc363a56e2298952cb21a95a0a12b63abca921da70708b1219ba7c7b51a5699c6c20a56cace647479415270f093a9cb54e4a334d3307b4953351d6d154c61a9f8a48a92361a9290e56a8d8f1309353e564fe4241c496773f4e61a56e6afb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c591 : CS (state 14 0x1e4d75b33984f87f2c19316914ba3a9f) :=
chk 7 3 3 3 5 13 0x1354151114690899c366b1b20aa8cac51a728d94e2aa51ad4a3a771b4e61a4ec5f936a7c6e02444829eaa7959398f8ad0a74c94f9dc6e62296ad295052fc938fa599271f55a54a562cd7f3b92851ab59703 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c592 : CS (state 14 0x1e4d75b33984f87f2c19316914ba3a9e) :=
chk 7 3 3 3 5 13 0x12b25690892aa61a9fc4c0cd44ebf3f599123dd5a518b31b489275435f859ab456a9ca3a3c0c7aa7a8690d4d5970f08fc34b3225961530d22d35132b38d91b23d5a0a986ad4852962228624ab343486a4aa950ea71b8785acfc56a0292b1d2116a9e93a52a56a902cad5529cc3626ab (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c593 : CS (state 15 0x3c9aeb667309f0fe583262d22974720a9f) :=
chk 6 4 3 2 5 11 0x2956b1b16b2b07b86852ad4bf0893da76b38d9fa2d4b79273b2fe4a14f8dc351f495462cd97030b58691f2d43faef2551d66494fd9592109d57c959707 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c594 : CS (state 15 0x3c9aeb667309f0fe583262d22974720a9e) :=
chk 7 4 3 2 5 12 0x21acb44d03113a98a343cc734c1c56a7f22cf6b322681afc58e4a54e1e9fa8e6983f8de956583160e28cc74fe8f2589843d3f3dacd478193f40d4e930d322cc74fe76254932ce5618c1ee1b4d12aa503da64bf22ea6b38d8b324ca18a791f929fab34344ea1a9529e37538793d4b52734c2d69293a7e2d49592acc808d2c727e4489fd4e4e69c3626ab (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c595 : CS (state 15 0x3c9aeb667309f0fe583262d229747208ab) :=
chk 7 4 3 2 5 12 0x31d3f24c53d3d8a88b50e7e52ccc4f92ba7a7f1b04da76953f515314a99e890d0d2b4cc295634fc937da675392c3c23ec59ea5a1d45492e53b148fa7e9511e54a7eb586bdc2b5417e85a98b3f4ae7a9282ce4acd254a9314a9ad61b13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c596 : CS (state 16 0x7935d6cce613e1fcb064c5a452e8e411549f) :=
chk 7 4 3 2 5 13 0x29aa3a769aa7e13f4acd59b0d27e2b4951f52b5297e59c945f92a9985468f4d4fe3627e9bb153529a9fcee42929334949086058a4ae6e6a5567f3b8a8ad13522677212554afb24e24d3328c95a67217d83cc85255460649d034cd970712165c7c4fd4726f3b6292a52a6a2770d93a5a15393a770d8d8d32ce3ef7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c597 : CS (state 16 0x7935d6cce613e1fcb064c5a452e8e411549e) :=
chk 7 4 3 2 5 15 0x32c22d3386a7a9fc4c86bdc7ba269fbec839f6314fb3fc0c4798e8691a12181a0e7f23cf7569073dd5e1168abecc7141afc0d7e282fd40c86a7b075994157e1e08b46cfe87a7eb52fc87acc44cfb9fa2a87a0e8f90334e4a196699f6639667f0b39fc7cbf43ea67b10796a2aaaa3e47e4a3ed159ed0456a2a62a350f3b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c598 : CS (state 11 0x3c9aeb667309f0fe583222717) :=
chk 5 6 3 2 5 8 0xc72fcbb5ac59a7e69a4e6715b29cbb9fa4f4324629489445438f97ea325a9f94a958a54fe4e8f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c599 : CS (state 11 0x3c9aeb667309f0fe583222716) :=
chk 7 6 3 2 5 14 0x1471725d99692a470f46d2d28e92a363daee91cfc26512bf10fad843c455d9f92734e4a49d2d496470d12e918bb4a94a469474548d2952521d4647d2d49c2d895234e254d4747d0f3f13d3da828ec544ca5dfad11114951d12d444e2979f8d33152791865a54852362a28cd121d4ac7236a591229499275a613ad349ca990ebbbf67e344688d14aea6fd49e1e49d113f57eb3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c600 : CS (state 11 0x3c9aeb667309f0fe583222517) :=
chk 5 6 3 2 5 10 0x53ab7431cc4d54eb302cf1f41316368a91ea1cac53a2229c8d11abb4ad3323 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c601 : CS (state 12 0x7935d6cce613e1fcb06444a2d0f) :=
chk 7 6 3 2 5 14 0x24dfa5cd0449cfdc993da1d4ca18971bca72867ba9aec4f52b26a628bf86d342b70d31cfc68a94bb8de254b526417e9b9e9fa672763e7b94eb3a9c6c8a92e8698e25cf50fda0cac8fd3c8959b2c4a8b3434a894fa1a3b254c9254f5434ac63a56abc7c474dea7659434f48d3162323 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c602 : CS (state 12 0x7935d6cce613e1fcb06444a2d0e) :=
chk 6 6 3 2 5 11 0x21a65a3f3b16612d4aa5c89112b323c9365cac314bfa9946435211332b2fd124854a27c4c96b471412d49f51d9a1c57f3526d671b1114fa7e8f863aa29ec052d23ea3a7eb327f1d92a5723 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c603 : CS (state 7 0x3c9acfb7fb2d8eb1) :=
chk 5 3 3 3 6 10 0x83d54d50d54b52791cd42bb1915550e5b0b48d272772156c541172928f2d25b278aa6af5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c604 : CS (state 8 0x79359f6ff65b1d60ab) :=
chk 6 3 3 3 6 9 0xa2a8d214b51317548499b1941119b1cd64623ed12b52d7cb3457a5a21c734b55b152528c88ca361e8a93990a26f5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c605 : CS (state 8 0x79359f6ff65b1d60aa) :=
chk 7 3 3 3 6 16 0x44cec91cd4ad4e5314b489a329393e4588aa3e994652727d46091b0a867ca9a83cb411fbfd762a878871fe273113f1922a96c8d27568456a72d4c49f28c1f2a31fc95a3c2d0f11651c4c4a93e8c89f466c7235d9434d4cd28d232a327255130c666a654e44d2343d194d42ecad5198c7b27d52d5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c606 : CS (state 7 0x3c9acfb7fb2d8cd1) :=
chk 6 3 3 3 6 9 0x12726e43a0e93c845792746d5667977290f9579271fd0f55b34ad1565348749cad4c94346cd37ca6b15 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c607 : CS (state 8 0x79359f6ff65b19a0f9) :=
chk 7 3 3 3 6 15 0xd32eca71a6619773d98a6a26abb8fa2a91841cbf98d342d51aaacd63610e83aec46e9298a8483a6e3baa65ad5156878256a29aaed0f2bcab2c67acd021d2345cc54d6a8874dc7f27aa1a9d1b8a8b111ba1a1cab9690b21d3e57ab45ec7707d56b55464a94246d3524297c3d29538484a92067ac92555e46d560a0dc66ea6852d614d623379da5f2105b66e83a8d5e5dc7d2326a90c6d3ec5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c608 : CS (state 9 0xf26b3edfecb63341f121) :=
chk 7 3 3 3 6 13 0x18c9920c23481628997aa7d291393349d4a54113b4d9392753a36ab1ea96976152f53360e2c2f52769ba4ead8aac434ca34de0e9189f93a1e8d87d43e9a29c2548d6295337282a4c1c5151224f3b43cd356d348b4c62ac921e9b93b4dd5e7aa5acf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c609 : CS (state 9 0xf26b3edfecb63341f120) :=
chk 7 3 3 3 6 13 0x2c6af34cbb0d531522176d5314f5a393b1b02d33d5768ea5c66864c63697c3c4890151cb1b0a5f2703d94293afcbba6a629186197257cbd2359cb12373d7a8888a3c6417e8f1ba6a4e87a252310e91aed8a30c9928451846ccea321cc624576c52c4958aa7ccd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c610 : CS (state 7 0x3c9acfb7fb299f11) :=
chk 7 3 3 4 5 15 0x4b9074ae66275269517a3548f8b91b2ec9795c64439152f4d50912ae6a909cc2f4af33a4d2a05f99a4a94bb693ad59ac3c9ace46694a4ab1c225399acac918ca9c0972458e7b23c9524e6a2949522e49a868d8d346c7522d1e33cd57a5a87d242a512123eaa9aaf62ab9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c611 : CS (state 8 0x79359f6ff6533e20d5) :=
chk 7 3 3 4 5 12 0x22e4d87cb354e54b0c1a445a6a4ec659a1067322d0e26c9722d2abd020cd31945cf91068753ad420d0f10e3aa5d3d26d421071953ac441d234aaec25e024888dcd61e99a5a236914c51f2ed0f7c8974ccb3a630f9584b89ad0d170f07345c6cbb20e4bb4e2ebf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c612 : CS (state 9 0xf26b3edfeca67c41a907) :=
chk 7 3 3 4 5 12 0x31c2ed1a5fa7a4f67269a67290afa349d2bc4f5424eb4e5321171a9883a3846ca4bd5d929488a58bb9098f334ed37a68c72559214ea6af67b1505dc84c722e5fd35ea19c992ec835ecb453972858bf96a32cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c613 : CS (state 9 0xf26b3edfeca67c41a906) :=
chk 7 3 3 4 5 13 0x3448cd1c872e49b12a8ca9ca485ed24a4d54d194a2e45d539882562e43936bd29e6a16abfa6853a8ebd9ec54246a75ea42116a714ef99a829cb19aaf6328bb342569add539534f9a388aa8427526b94c62e335332d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c614 : CS (state 9 0xf26b3edfeca6731e22b9) :=
chk 6 4 3 2 5 11 0x6921c7b96a8c8d2aa14479528b6a954625483838a5c649514a41a8e6abd27643a4250c6991ab12ab2125496a8d4a266a194caaa55355e8bd61c549a83dcd562cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c615 : CS (state 10 0x1e4d67dbfd94ce63c457119) :=
chk 6 4 3 2 5 14 0x272cd05d93e9520daa51956297132249f18c7b26c4a6873f41d5a5fcb40b1b4a9d4a9fcd4418c59a8bd29cc52b4a530d9b4d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c616 : CS (state 10 0x1e4d67dbfd94ce63c457118) :=
chk 7 4 3 2 5 15 0xa520c4fe5ad529ea1c54489629f89b1c52a4fe2614d48a7e1470b52cb52147e2a0917ca7e52a272d6ad549fa9a29a52cb686cd16d2265a20c715e8ab27c26caa136554b6428356818643454684b55a184694690b6d518974fd9a488a32354a354bd2341cdaabb14a214915e99a46a8c832f2aaaac41cfd2a15656afc95156cd28d4e0892ba7e55cb626c5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c617 : CS (state 10 0x1e4d67dbfd94ce63c420ecd) :=
chk 5 4 2 3 6 9 0xada697b450b120c99508955697262cb44e4d1a28bb6a8bb5e96319 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c618 : CS (state 11 0x3c9acfb7fb299cc78841d98d5) :=
chk 6 4 2 3 6 9 0x93afc509361171748d2a1ec8b26d7f2d145569422768bcb52a131a9a7cbb5fc643989b4f99248977151192b5492865a2b62ab1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c619 : CS (state 12 0x79359f6ff653398f1083b31a8c5) :=
chk 5 4 2 3 6 8 0x968ad90890ae5293e5461752d4aa944d9465d8b69c49726cb912938a565abd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c620 : CS (state 13 0xf26b3edfeca6731e21076635188bd) :=
chk 6 4 2 3 6 10 0x9f07128e324aa9c9f91948529aa92154e62ad2e44c8954cd3e9588b5b43e49faa879245438c962832428ca4698a555a45456936a5255732d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c621 : CS (state 13 0xf26b3edfeca6731e21076635188bc) :=
chk 7 4 2 3 6 12 0x2853928d4102b49ba0cb539a59461768d2b52d0adb68d396d0642a5051d9cbf94a9ac92822b48d2865249d4353d5115a50ca65ab114b568f629a6352aad5549faee4209b4aab5464b48d264506162825d90ab5620bba6c84b12648d618f553450652a6aaa9097b98ab59315 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c622 : CS (state 10 0x1e4d67dbfd94ce63c420d39) :=
chk 7 4 3 3 6 13 0x119232a1404b912790a325054d26495969f2ad252a6885ca54d5299229b1947d292531351bd447ca12554a12ab2a9b0109945d2b2d052a245128c8726ee31910146523a289b2547a9d65b1356901246a18ad3dc649a93295232a3a6645a4ea32ea7ac4d4e11944d5a91cb562d5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c623 : CS (state 12 0x79359f6ff653398f10834e1ab2d) :=
chk 7 4 3 3 6 14 0x14d10e3ddac8ca2b431171774d09b48c54a4c8c89628b5d1d23508f950d1948d5aa33348aa465292356ac42934d24f318ba862b5318c8914c5438aafc4c62e0ad5be7f19a1a469515a2a6a0ab62a141a9a869dab555989539fa4713 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c624 : CS (state 13 0xf26b3edfeca6731e21069c3565915) :=
chk 6 4 3 3 6 12 0x14754d4169ccd3117a5194258cd456c9c539428b8c3d254b99a4693d349893169dac2b4bfba96299d0c2b5438994e2b5633f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c625 : CS (state 13 0xf26b3edfeca6731e21069c3565914) :=
chk 7 4 3 3 6 13 0x14514595a4743027f713dab4a1668bb5f852cfca12b646518a32b64f4d23e9191747d2b50d0f4cc525a7275f90b43d2b22d19a58879f8bd464a3dad534fd4389cc45e88d405335196227f196688ba324494ebf28427e671ee32cd48c42e3293a6691a02a3a68405071922e85d2c41a027ca630f4fd3348e8735 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c626 : CS (state 11 0x3c9acfb7fb299cc78841a70d4) :=
chk 7 4 3 3 6 14 0x2c4a592752e2e2c67e89ca445eeaa9a7f3133445e524a66210f44ecb5d1172920323ba9014a5275794d4a67f1508aa26a5a085291a4192f1912b150a2a628b21d4b4cecb1348d7a106a9c54a9cfd2358a52555f32d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c627 : CS (state 9 0xf26b3edfeca67319a6f5) :=
chk 6 2 2 2 6 10 0x4fa8cad2429a95aa6ae441d2e439524faec2532183a268d85fd1d520e31b4fb0c43a269792f25a9ca7e4a9764f6369f9ab544d95a8994727e5ec9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c628 : CS (state 11 0x3c9acfb7fb299cc669bd1aaad) :=
chk 6 5 2 4 6 12 0x11f4ed334dcce25e5e3b89126e0e8d89b0da97a7c979364a922979faf429477519624aa622629c963754b9762264acb48aa373149d7f17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c629 : CS (state 12 0x79359f6ff653398cd37a35558a1) :=
chk 5 5 2 4 6 14 0x4bc4f92261aa42e88dcb53d4c5137c8119a39d68a48cb5274d5318bafd014e44553eb1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c630 : CS (state 12 0x79359f6ff653398cd37a35558a0) :=
chk 7 5 2 4 6 13 0x11727e2f835cb53d83906a9013ccebb548bb5ea023ba6c549f23d94a44a8c97836aa52229f478ba025da5c3da6651c7f2ed339ea6e0c27d3e51520c41aa4892954646d2a1f29f9369ac444ac665e9f12e8aa6213a718c8718f8a39c63646e2e4c4978093324d1f4a92d455310994f92b351478da7a88a2a89be4349223e9471f6624aa3f1751848cd51712d36a647d5d89ac6562bf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c631 : CS (state 11 0x3c9acfb7fb299cc669bd1a8ad) :=
chk 7 5 2 4 6 16 0x45a232144d2e4793f1511352a7e13790890cdd469f0ea9fa76972fc8f8a947116974fc8f9e86b59d3f22c8f19c45a629b91e572344fe164a91aa7cb4b2915a9cf60e14da9c552d25b2125b178d93729a5caa65553d585139fcb65ebd04dc453e2a4892429f91f8ba364aa7c52a3e2ac9048a5e0e116970a63da7c5c92e8b8ff0746e2ab1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c632 : CS (state 12 0x79359f6ff653398cd37a35158c5) :=
chk 7 5 2 4 6 14 0x233353e5213249a897a7c8724d525c86489ad1d3d2e922bd19241aa4649227712d4cd359ea3e4f47ca9a969de6e1a53d1f51947d3341847e6e894654a9f51947324a3be45de4296a5e99a3e9f3dc4427c2f57f3509aa7c871dd472d4f68e26a9f3e42953d5353ea39384b62a9aa8e2f1b27e4a8a32fd3f5549514f5ecf5222bc43af576254a91761227157cf59307 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c633 : CS (state 12 0x79359f6ff653398cd37a35158c4) :=
chk 7 5 2 4 6 12 0x142505111d5734727cc92ec5c9354c84f53f151dc4fa2ea392d7cafc9b1534fd51a39358bae636176af266bf26c99a62b908b4884569ab2d1d724d9772d4f60e14714a4bdee6a2aa838aae53d27e22bd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c634 : CS (state 11 0x3c9acfb7fb299cc6692fdab17) :=
chk 6 4 3 2 5 10 0x31c54f914d31513968a3534979aa62bb09727e6a989165dc3c4c66a5d8a32ed8b1b1194c4e629d2e96949254a725a634c54727 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c635 : CS (state 12 0x79359f6ff653398cd25fb562d2b) :=
chk 6 4 3 2 5 10 0x2327325ec6bb13d5a6229aa16a6ccc2f4e64592626aa1be68e136a6cb60f1b05466af953a62266631cc934bc3c554631ed4e35a16053d469a4bc644bc2d0746d2727 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c636 : CS (state 13 0xf26b3edfeca67319a4bf6ac5a54f9) :=
chk 6 4 3 2 5 10 0x1de229544d3108797a3e2971f8aa6289aec98c3c96a8e9798a18b479ac6cb1a36a1830291b1d25619a81e6c7499688f18c51a7e6327 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c637 : CS (state 13 0xf26b3edfeca67319a4bf6ac5a54f8) :=
chk 7 4 3 2 5 12 0x99a4e18a6da6a7a98c552f2971909d47853d3499978f64ac3c4ac441469a4c94b49e631b08b28c9b99a3e1268b2669aa9e3696851a374950e4e4cc45c6c9ac9c8c92b0f9889ec551f09f245312566b0f20253a624a87718c4aa7d43a4c9c9b4b8619271b2229704ba7e3298d260ebd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c638 : CS (state 11 0x3c9acfb7fb299cc6692fda911) :=
chk 7 3 3 3 5 14 0x1191195ea568da669085e976578c32ee574b25ca1a5f0f1573329b1b62cf42ac4ba8c959224f9ed8a5c853b14b956c955ecd45c97a4ccbb1772b45e0e13d4aa36bd7ccb42869a93e8daf52a0f6af4cc7c9534d49153a2f1b2aa5dcb58a45c96b15211265d95e51c2c9e97627d46a9568b126a8daf57315 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c639 : CS (state 12 0x79359f6ff653398cd25fb522107) :=
chk 7 3 3 3 5 16 0x90a6296a8245c912d52b94893cf52d7cb0c15a959373358d2e048a3cd6c324d5e09b50eaaa6a7b2d51459e8e31d24b2c845d52d3393a42893cb5f229777909478d831c9d0b3ca7c4895a4fc5d4606f2a463a39d442e5aad0872e9269125a85a7d16bd094a5abd3d52248427c6c9749d3e958f55d91949c8c9cd5ab10959089eb14ad8a99a46d4b2bdeac9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c640 : CS (state 13 0xf26b3edfeca67319a4bf6a4420d1b) :=
chk 7 3 3 3 5 12 0x115485291773526af926a2f69a2929aaf62a7c94787156a991509fa6a2ac32c66a27d2d95854d4e8b24d7a0c5a699b351532d7cd1c13f155e8d127c1cca34faf5319a84fa87154c4334c5a4a63357c8f90a76196a2bd274d95c9c0f952e9aa0d0c2c692a098729282a9cc62a4553154cc3161a4a63273165a08b5ea865dc54adcc66b17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c641 : CS (state 13 0xf26b3edfeca67319a4bf6a4420d1a) :=
chk 6 3 3 3 5 10 0x94cad17096c564e4b91687a62f926613a7393ac4568cd28d339e9322428caf4f947c43c87c8442e029747d7a999a8992b4c97a84c95a8caf4aabe65b2f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c642 : CS (state 10 0x1e4d67dbfd94ce633497cd5) :=
chk 7 4 3 3 5 13 0x1532f091a4a029ba8d171274dcd68b880d2d232024ea6f270ef1b519069f2561fe4e24f194465e02fc8c41a5e3288a6abd6688dbe45da46bd45e2622b2717a3e6f63d62f1b044a062e7ca7546a706b4ad4e47a363e51548c8f5192e9b1464b8d653a262629aa9c9710f31cf52d7c86b28c51a5d521e53ea1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c643 : CS (state 11 0x3c9acfb7fb299cc6692f9a911) :=
chk 7 4 3 3 5 10 0x5290a7327d7b1912b4a4bd9e96196890a7c5593e1f53a97428a712b9fa968dbe4f614e3baf4f92969aa7a0bf4b9ba5e9f51b144f8f6468970854bded1b27ca35e85192ebd9681218b9f5469f1468daf62ab9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c644 : CS (state 12 0x79359f6ff653398cd25f3522107) :=
chk 7 4 3 3 5 12 0x9113e7307cca4bd38abc51642bb242a31465ec6c46d3e54858946a934652099579464baa49b18a9f90bd44f96254851a957a09f5e92e7128c28c5b1762cb42862e2836313f3f27ebb14d50abe4229cb9285624fca697ca154e7b1524e858f92ed8a8ca5acd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c645 : CS (state 12 0x79359f6ff653398cd25f3522106) :=
chk 7 4 3 3 5 14 0x4bb4444e5290bd485b352d05ea3c7f27e6a4a5477a9138a8429a27ca3c4bd177a93d8aa7d4262897a2658a3d724d88f3e44553e7c98a9e88aa14995e9e48a922b13354f1b0af2e489a9d7a284478ee53936bd17aa926296be63614ecd3d67223693af48dbd51525a49e32454f9246a7c5d3d49e369bb153ea3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c646 : CS (state 7 0x3c9acfb7f33d96b9) :=
chk 6 4 3 2 5 12 0x13343d3704f8e65dd8e0e99a6e879eeb109797a6e3f44869f1b0957aaec90a1aaf10daca6b0358c8c26b2540d6a4cc55563357e841e667bcec4ad161b11 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c647 : CS (state 8 0x79359f6fe67b2d70f5) :=
chk 6 4 3 2 5 15 0x1032869bc85354644f9565395e27ac92529d2bc86cdc22b4728f2d86a9e9bac5fa8ca869ac8c8c8af86a432f09f9ac3c9c9921eeaf4cda2163335da1e43cbb4f9670b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c648 : CS (state 8 0x79359f6fe67b2d70f4) :=
chk 7 4 3 2 5 16 0x54cc50f26a979522031b26b114a519496069b92f4b90109f5f967318792d495037bb541d5318d9ee4b9234ea1f0d10f4dc975095246d6b15043c8d0b4453a58bf43de7687891cf47d42d194947ba3697a1f0d0f948e1a8d5a82cd353dd0f86ced3a27ca9094a23639da7441d0f9d91a9510d9da9e8cac5faaf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c649 : CS (state 9 0xf26b3edfccf654457325) :=
chk 6 5 4 3 8 9 0x2573526c668a926ca54f88b3dc52b1cd3a3869d1e5634ca3c3452b1d03aacec0953ed756a2149b8699b45 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c650 : CS (state 10 0x1e4d67dbf99eca88ae64915) :=
chk 6 5 4 3 8 11 0x16d053ec33f4aca6bd5744fa6e28f3f5b66691d14ae92a5552b2557a9dc843f9562fe8a5aadb3526a58842e7e4ad557b2d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c651 : CS (state 11 0x3c9acfb7f33d95115cc92290d) :=
chk 7 5 4 3 8 11 0x9b24c8f137455e8458873d8e3554e9d411e9d3a89d5face0f69d66a5f350ea1d5954ce6a1d4636857aa290e10f3346c598839d536792ac97a8e4fa5c639194ac9b4852e833da540f657cd4eab51265589326cd39c8a7aab2141d3348d061573f236819594ee7f511519ad1c5356a9acce5685 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c652 : CS (state 12 0x79359f6fe67b2a22b99245218b5) :=
chk 2 5 4 3 8 2 0x21495 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c653 : CS (state 13 0xf26b3edfccf6544573248a43168cd) :=
chk 6 5 4 3 8 11 0x14d0b69ed2b2d1223a9364292d48d1f4bd3742d2a90d1418e9118f2b18ebb14e5fc0ec259947137a7cad19c289d22e49a16da1ec43d0b4acf76d1152b35 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c654 : CS (state 13 0xf26b3edfccf6544573248a43168cc) :=
chk 7 5 4 3 8 12 0x34c3a906a522e4dd142ab3f8592631a5453e7e4fe8e839474cd07959ec215629ba162991947ca5a668f4f93f554852fd672ea5550a3d95f4b1559f90b21a783da7c29d7e27d2b47a2899d3e5f3523e2728527632a1ea528a47d3746d2f24eaa959f8a5d151b48d5509dca97b2f8184fa5452ac4bf4be2e1774f13e5dafc969634fd4b25eb1a7d566afd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c655 : CS (state 9 0xf26b3edfccf6544570a7) :=
chk 7 3 3 3 6 14 0x419a6850bd86a4a5284196b0d494a52555f4527295a429195e0f6c935493264af2453640dfa3e4d526490d94b59a8b52bcc305a9dce295cd49b0c745d0338a4345929254e52b26cfd4d4929fa1de6a0e3434d895a2b244e8fa2f50a4a9661acd19a2bccd295062953e13f4e59ac327d2319 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c656 : CS (state 10 0x1e4d67dbf99eca88ae14cbf) :=
chk 6 3 3 3 6 12 0x8192e95922a2c644fc352509da197143d2f4ae6a10f59c1c973dd367e89d03dd1d0f5990f81a56952d6322149a8c91d4973d9765e53242a561a2ccab1769b19295cee4acd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c657 : CS (state 11 0x3c9acfb7f33d95115c2997d0d) :=
chk 6 3 3 3 6 11 0x41c7b20f3b1023f48f1ed2a3e8954d9621f53a1dd071fc933dd0acd13a4c98e3f91e21485a329aad4892753ec3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c658 : CS (state 11 0x3c9acfb7f33d95115c2997d0c) :=
chk 7 3 3 3 6 13 0x2d5327e85d95e35636878f67ba6c18cce6a5aa38927351aafd66a549a94a7e9aa5a88dce52b13641cb415c8756d2b356694b063cb5aa4e50f535faa513f968ada566a41e1ecd26b3d9d87ea7ea514a4aaf4b53dc0716a8f695a387d9cb368b192324d952488b55784f854936d54a8834550358a42a59d89504ab54911ed3b38cd46395e5d9ee87a6c27f45274bba3a1e95c659b25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c659 : CS (state 10 0x1e4d67dbf99eca88355eb17) :=
chk 7 3 2 3 5 16 0x3fb352d20d290b23e87d25c9d4185f55ac45293a4092ec311e2444f8c69f9354be1eb1459431fc4d6da48c3d5616339ac425a6576bf01952d47a0f6da5b0608c4b53f495314d52a44a948f25292a62995d83f9776d4f8334cf254c61e43d454b49d58cbb95acc9fa96335355452f87906a7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c660 : CS (state 10 0x1e4d67dbf99eca88355eb16) :=
chk 7 3 2 3 5 14 0x12b167472ed3d1762c44a9fab31565daaabf81c7c24aa6d1e9629c22d66539364bac6562549b25c4da957719087a3eab638b1047d3f29a54875d922c74d97e18e2567ebb27e5dce412b3f63a0f2b1397e9938ca570f59c2c9590f53a062a28ca07355f9192872b12587c0d632f09fac4bb29e568190729d6723 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c661 : CS (state 10 0x1e4d67dbf99eca88355e8a7) :=
chk 7 4 2 3 5 13 0x25c8b048ce29f20d164baf4c70735990e97a951710f34d0e9597e4542fd2b98c3c2fd3598c6df25162e24a9d3f4852a449a6abd2365e9535922f4517a9797a46c320e9993f2ce3601c4ce28cc48b80a32bd9788d022e7f6343e6b250899cbf44fe8b198b88d1bc9b24c2cc8d4acd5f2cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c662 : CS (state 11 0x3c9acfb7f33d95106abd14c9b) :=
chk 7 4 2 3 5 13 0x97a67314ec2ed6699c8c176b33dd239884e65a750949c586912cd4241c2c07f2ee9b3112b98ca52383c6ca2a7a236b391a5e7cc9425cc748d25618bf17f0b4de631504fa73674392e83841a858f190738f846d673725e46979ef01 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c663 : CS (state 12 0x79359f6fe67b2a20d57a29934bf) :=
chk 7 4 2 3 5 14 0x2368ca849d24a2ec914ec81aceab2652d9a8aba19fa2744a91eab116a1116978cc5c9aa2e9690f8f9358dbe45d8bb59a670b1294be3613e47cb52926b318b9311668b93e1f33550d436d87834d1b24692a18a92f12f4fb4d0309fcbd3e81a5c38c3e323e4f727d0f29640a8647c5c98cbc43e63359291b4c49aa323fcbc9aa6295c2e02c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c664 : CS (state 14 0x1e4d67dbf99eca88355e8a64d2f966c3) :=
chk 6 4 2 3 5 9 0x1194050b4dc7f43c4ea1e3fcf426aa511e3fa74a18b87f9189d85b344966a548a12a47f9493f52e1687 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c665 : CS (state 14 0x1e4d67dbf99eca88355e8a64d2f966c2) :=
chk 7 4 2 3 5 14 0x2524a52b4910f2540c23d621068fa598f1941d0f10f0129680a1e5565223d0746c48e164a5237e94f9ad652b3110f9a9254c49592a44a5b3540447907508fa23c8b4a9124ea5687c649ca6afd8b89ac5c53176b1a5696c1c14a957ea32a79571b919931ec48d378093f4ec7b95b1c98a6a21c814aaec989424e94d8cc3e16cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c666 : CS (state 13 0xf26b3edfccf65441aaf4532697cb2) :=
chk 7 4 2 3 5 14 0x3dc204fab50a3aae7a8b98e4b93543c2ac53bfa36a1c5d0b7b83ea7c92c0c495194f91e27d034ba965e40cf942d0e12f49cac9292d7b90e388d69f13e95a5c4690b454d69126e4f6628ca4b0f54b0c8b8634b9269290603394d16359063f8eec755845a043f9170320d6acd07d45a1e25d0643c7f1ec91a0d9ab1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c667 : CS (state 10 0x1e4d67dbf99eca883523729) :=
chk 6 4 2 2 5 11 0xa5c545ad64fd4944654e8b94b2fe4a1669528453cfd1717abf52e2a9e8496a6b32fcc353c9fa6b0f2edfb31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c668 : CS (state 11 0x3c9acfb7f33d95106a46e50f9) :=
chk 6 4 2 2 5 13 0x4a9075fa5f0d0a7d5458a149d86a7290a6a0a14397f0d5a92d4d4a74de2a17eb592b0c0a74bea69b8691a11f3720626c9986a9cbf51e6acd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c669 : CS (state 12 0x79359f6fe67b2a20d48dca1f117) :=
chk 7 4 2 2 5 12 0x2b2588b59cb0c952eacd3f43f54a66cb42352dac8a697b2b4b53761c542f4b55c9a2344add25fa15195ac4f727ebf869512b759050b0cb92c6c7490718692a5c97f6d66cd41dc8f2c66b2517a2fc9d2f4b9334c9868a19a74d9285c97e61d662a0a28d13e97a9499099869515ea2ac324218d5b2258646b366b31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c670 : CS (state 12 0x79359f6fe67b2a20d48dca1f116) :=
chk 7 4 2 2 5 12 0x1352ec9b86a5abd26afd2d42cd43a3c544d93d7ea5a9a87ed95359b8216033d485394b44dcf74dcd6b2cd14e3f54a5d5652ed7a2a2b36490d3f65e9a8cd7b82657b6553525193353f66f312325093209b59972bd868accc53d51d374fdfa2665a4b4b94de2b4f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c671 : CS (state 11 0x3c9acfb7f33d95106a46a4af9) :=
chk 4 3 3 2 6 7 0x98a72998bb264a2abd334ac34b5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c672 : CS (state 12 0x79359f6fe67b2a20d48d495f129) :=
chk 7 3 3 2 6 16 0xbb4aaa4b10bf264fa4aa7a4d51710a639ee1f55e3fa054228efd1fa7b94d26cf73ea3c991167ea1562f51352323de2f471626195e4ccac30e0f397aa7483a1e0bf7a95f17a184acbb7aa3e324c66a54ad409cacea6fd11ea195f4b4a87eacc1fa8ca3c914593a5d936f534caf5898641d192a49526dee3f52b464a126ca92ee5ea5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c673 : CS (state 12 0x79359f6fe67b2a20d48d495f128) :=
chk 7 3 3 2 6 14 0x1329fceca73d415f4da64a583a334d2622069fb354e7a907a6b244fca7bfa6ea1a5e7bcd47a8955997e23c3f89f9fc8b2ed7e53828532bb40cc73dcb147d0c40cc730c61a764eac51f1934e9a1fa51d329fa42f516b4cabcb91212fd6a1fdea2ec7f668cd7e8bb2fd1ec30915ca863d4cd4c813af7a5873a8a7e5dbd4378ee8ca863dce681976cd30d1eb114d4c95123c99585ea69cbe6b17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c674 : CS (state 12 0x79359f6fe67b2a20d48d491fb29) :=
chk 7 4 3 2 6 14 0x1765714b0b4f56697abc16291a9261c5c951624ab1d4e5d8c92ec23c97215624ec5d7e10f0b28a9c94b516071f4f48fa07070bf2c4af648955dc5c25447d2d4a4ed2566f51ea52861afe8e9da1f19081c1d3751d221cc8d4bcc30fa43966a5878294bd85accbf4bd7731 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c675 : CS (state 14 0x1e4d67dbf99eca8835235247eca2472f) :=
chk 5 4 3 2 6 10 0x86a328b14586a729e93143587030b394b352c572bb2bc26c9ea025793664d64c386a333f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c676 : CS (state 14 0x1e4d67dbf99eca8835235247eca2472e) :=
chk 7 4 3 2 6 15 0x47d5e0a6b9344c31670d3d67f7f2065c903528d12e55f0720343286a70bd5c89fa6d6645c42a02bd11ac9538892154a1ea44a9d32cd083c0e6280a2a4b54526299a7e96a868ad657a26e564cd3d67e99829ec681c7cacd3d314cccf7f17180d0e6a9522a9a829e870d2a592325664acf425b797a8fa286a74e483ae50ab1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c677 : CS (state 15 0x3c9acfb7f33d95106a46a48fd9448a2f2f) :=
chk 5 4 3 2 6 9 0x294b1101a296252a735914553b24a48b92fd862fe8a1a6b9a78af5154f68cd45466a29d92f5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c678 : CS (state 15 0x3c9acfb7f33d95106a46a48fd9448a2f2e) :=
chk 7 4 3 2 6 15 0x149aca54b14dc2e4d1acce480a865c5724054a2cdea166a7a76af14a08b6723d4b2251ab91662754e4c88f5d922f54a8992024055b4cb0c3792669ae57e15648bd4a70b386c2c86b0d9a0b22795f832445ca9ca8829ce4a1a45724ecbb151c1bd51f611722e459a8a723d6c30d58cd51918e52832bd46991eb9244c19225988d23d7335027c93632eeb2bd4a8f50aca9735295728f588c32657f2d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c679 : CS (state 14 0x1e4d67dbf99eca8835235247eca24516) :=
chk 7 4 3 2 6 13 0x34425e6a5eae45ca953716612b0f638acac6a5c3e6a9bcc4b1a7e6982b18e4ed378792e7315e4ba0c4c4f52e6a2a2a9ebb17e57962d39a863d643358f3509b41eb2b1346731f4bc2ccb927eb1346b217a52ae4b19672c58e5dbd66b2d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c680 : CS (state 13 0xf26b3edfccf65441a91a923f20f15) :=
chk 7 5 3 3 6 14 0x324c35ec578566ef2ba5d0c515499585ed666296b4cac8a1a56a9895d6666f553c57a573b4dd6216668a424ad5490aec969664cc67a68fe5d95f2b529374b5332e5315e88d2949b2bd930b17a2f5665097e5a868d348d26ca6cccb314f45b1c5fb4dea4cc4cd16c79d898c3cc71215297ad361845d67b1993430b52549954ec72b4dc284d1b1ced5e28ea7a86f54ee5b29 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c681 : CS (state 14 0x1e4d67dbf99eca8835235247e41e292d) :=
chk 7 5 3 3 6 13 0xf5336b2b1132a50254bb6b2caa6a3c99a294d4dd4b98a76bd0cd5297a0baf52f4a924d7625466d145dbd53269c5c1a6b33457a535472fd9af91a259a3e1335d96699908bb2662e2ccc32333b5ea732926250dea59a1a5497b23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c682 : CS (state 15 0x3c9acfb7f33d95106a46a48fc83c52590d) :=
chk 7 5 3 3 6 10 0xb525690a66b117640a66bd27290b2426c8d5155e22caf2b3518794569a66f916a429a6102bb2c697d649317ad351e8b171625e92b63899151b1cad5e2cc4595ea2aa2995d85ca7c26d512a532bb9999323 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c683 : CS (state 15 0x3c9acfb7f33d95106a46a48fc83c52590c) :=
chk 7 5 3 3 6 15 0xb314d9894d50c84b9081d35454cca791a2e4e94d29d1f3dc2574d508a6cad6a26d774514e688f740e9a97ce46896a5fa4733123999669ca2e9d9489d14e2949b29e72be8132a5aacacb6943394eca4cd2531790bd4879762ccbb2bca1c8e421325a92f2be7291a922fcb32c44693658aee43297acf487a8a9991742e425caf519 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c684 : CS (state 12 0x79359f6fe67b2a20d48d491f906) :=
chk 7 5 3 3 6 14 0x15524ca5689033dd0f17e45cc602216d196af450ca6275a25389f274204772da84bf29d0315e50aec4d6b30f619333dd0f2ec954dc3456d0d4f56a4d456cb15dc353d50890a4c8d26d4ecd10f5290345c8bc3c4fa1e8b16a9350887c2d7e2570b47d2143d3622f3543d4e485a6f5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c685 : CS (state 8 0x79359f6fe673e596c3) :=
chk 6 4 2 4 5 10 0x1234a58a2d4cd8da5a12962a1696d8d5f0722613d44cd50b66855a529729c9327d8a4a54750d3d8a85f94e4fc6e1b0f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c686 : CS (state 9 0xf26b3edfcce7cb2d849f) :=
chk 6 4 2 4 5 10 0x2c75b48c8a935469559e82358b1522254c955b1f4bc2a61a6291b0716686c3c10792cdd234bd8b45 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c687 : CS (state 9 0xf26b3edfcce7cb2d849e) :=
chk 7 4 2 4 5 14 0x1232ad5122a28ad5434ad5451b97afc971aa15654c963e86b1c094a2e8ea74ec97499570f11107f5691b5392e51cbd0e44d0f4986f4d64631d3343caaa5ea6ab6160c743cff0d4d5623453d1114e63e4f6428dc3d2d55b34435255a99a47c8f2450d1f48d2723da769aa8b2f48c9bc2d9254c66b1d254b4a6a270f46d56af (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c688 : CS (state 10 0x1e4d67dbf99cf96530e4ac7) :=
chk 4 5 2 2 6 7 0x1272960ab53cfd2789b550d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c689 : CS (state 11 0x3c9acfb7f339f2ca61c958cbf) :=
chk 6 5 2 2 6 11 0x2564fa3c8ba8c5154e3fa9a2849ec4e8e9a851c9c88b4c7f8b94517d3255b24e9b2783b54274285458389f51d3486cd5479384fb549313ea38bb1428e4e8d94728f459581dc9c9b4d53eb5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c690 : CS (state 11 0x3c9acfb7f339f2ca61c958cbe) :=
chk 7 5 2 2 6 10 0x50d2146c4e8fa42a8d2b13f436268f2c48da962c66994b455191e95a7c4fc9e9469f27a8fa284892690862cf54e5896b4d93c1c2856a5394a95a7a6288f294b510e2953ec58b851a5243b14a94f44f58124545a6c9e0eaf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c691 : CS (state 11 0x3c9acfb7f339f2ca61c920f2d) :=
chk 5 3 2 3 5 10 0x1551d4990ca3aaf43aac4a927468a94a11554f56612b24692bf27d3d31d42d5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c692 : CS (state 11 0x3c9acfb7f339f2ca61c920f2c) :=
chk 7 3 2 3 5 14 0x66b14b59c866ce42bd639f97669d1656514a2a9242d649916a9c959a2d364e46cbb91c342fcbb27e36126bf3364e1595e99a852fc549364ba7e5dad61a1271748e8b3128b290a35794e19e625fc84a290a699314e88188590946919769b49caf669424a51113f232edaa2bcbb0a9acc450f12e519761acaf2ee9e171b5aa711a2c8490946a0c9c2f4875dc8c878879c55e509465dca58b3d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c693 : CS (state 11 0x3c9acfb7f339f2ca61c920d11) :=
chk 5 3 2 3 5 11 0x272a2a154e4fc8da429f26e9cabd2b62a5b172fd3d05fd3742d3d8b0f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c694 : CS (state 12 0x79359f6fe673e594c39241a211b) :=
chk 7 3 2 3 5 12 0xa72865d62f3118a4d89cb15464e5314ac23d0b1749d4e0c58baa73929d5e2d5314ad7f0d06698aa729b3751e1e1fccd24c914aca72be29c9986ab6bf93cd4689426294e28cc54dc2fa569ba7ca78b88f5643143f9369a0fa47927475e8912654f275fc542b34fa5852ccd6894327579155ad175557f2d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c695 : CS (state 12 0x79359f6fe673e594c39241a211a) :=
chk 7 3 2 3 5 14 0x4dd131a24894f0d4f64eaf15e15e53c9e1a96c5c89850c4e6251c5093495922a1a9c3f92e51c2d030b328e8f135f85fb142fe9b294e45393e479425f8bf5d4a1a6cc4988a5a86732d8b813a7f4fd9a2ea961563fcd54b5fa262745469aa1cf4fb3104ed357ea5a2626f2713531a4f434e44baa67aa11355fa7a29e264e54393b161ed5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c696 : CS (state 10 0x1e4d67dbf99cf965309a713) :=
chk 6 4 2 2 5 10 0x12f02449d43b54bd1630d97afc2730b6aa224ce4ac714a53c9c889a2a7ea714648976bf6a864a8e1b17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c697 : CS (state 10 0x1e4d67dbf99cf965309a712) :=
chk 7 4 2 2 5 15 0x12d4e851c2d1727e6251e4abf4f44ac344be8a27daabd092b14315668925546508a1428a368a0e166d541d1107d598b344a6293c958e25e93b548523d4ea51119f90d0bb92a1a64c1e629b13993a4225f0d8b9328a88ba4ec54bc9522ea523c99928c70fe1713fa7d3924d8a5397e4ca571788822b5fa4a4a4cc5e3618a97c353d49422ea9a4e95c353d5ed160eaf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c698 : CS (state 11 0x3c9acfb7f339f2ca613497f13) :=
chk 7 4 3 3 5 13 0x1ab3144455a8f2522a2eca351e4b1f46c2b6868dc3c5e96aa493255457cbbaa9470d15a51b1414f5551e7e50e1e51b567a10364976a72a6116bd9f94747a288195e518c95da9d4792cbc2455a51a5228cb34fc97a3a16514af49481a1a31a8e5f2709fcc5aa8892f869032b73f52c1927d62a87470ada3c9c5dabe4b17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c699 : CS (state 12 0x79359f6fe673e594c2692fe24af) :=
chk 7 4 3 3 5 13 0x20e86a4aa2cbc56c5c2b62f6315a9392245c21e170746d7ab30c542c9729e5e42cc58b89fc354b4a52d2574583a3613f6293ac95164a21a968e70746c4bd7aad09d2b5932593a4c38a4e42d2745d222448ba74ad15b2564a8c125b9a3d2627485a4546ab (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c700 : CS (state 13 0xf26b3edfcce7cb2984d25fc495c9b) :=
chk 6 4 3 3 5 12 0x277071264fc9d28ca78fa36d52d46a93a64c945a91e31d3251c344ae1b0f14e518b50a75da1f2f4392f1ec6f4fc8743e168d862a1a96a571146d5629d26cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c701 : CS (state 14 0x1e4d67dbf99cf965309a4bf892b934cd) :=
chk 7 4 3 3 5 12 0x4b60e489214b622458c9206a726429d0f46daabb97a1c27f316aa1a21c5394745436864c51b06aa74c6a2a8e4e62c5c1314a93ad512ebd59897c846aa8697c5d1f0f72751c2c5853531622908c55392b4846acd61e325734ac97c35031354ec3e4e24e713163628c6f28ac92b62e932168ba5a49d3d22f2d13587a2e85a55aa27b0f45c9ec7e2218b1747c86c9e36ab (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c702 : CS (state 14 0x1e4d67dbf99cf965309a4bf892b934cc) :=
chk 6 4 3 3 5 10 0xa34ac342747f398a4a76062767a2aca749946d51a2355154aa1abd1aa4f62a146ab928a3c955929d26ad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c703 : CS (state 11 0x3c9acfb7f339f2ca613497d25) :=
chk 7 5 4 4 6 14 0x2427f9d95691ab42469b45d5a11e4f9f4519033c942a191ead10e0fead909469b0ad2cedb071374da872d9da94568a31ed2341c8388748ca156a958a4d95607b4f95691b168aaf15a0fead2ad5e45d4a4ee5a25aa5a3c9c18aad558223433fab5232db3b23e7e2b4a550c14f5d504af56b162e22f3f13f43ad651b1543a3a4f13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c704 : CS (state 12 0x79359f6fe673e594c2692fa4913) :=
chk 6 5 4 4 6 9 0x48cc91169fc5411648ab4af86ce42eb6f4fe6262a9e10fa1936c52b62ad506a94a5195ec523e8b11 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c705 : CS (state 13 0xf26b3edfcce7cb2984d25f49224af) :=
chk 6 5 4 4 6 9 0x8bb350d0a596ab40ab4488952a8d8a25b5511a86b1496a94cd5694f110ad2c4bd27e5a24e91a2e758698b07 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c706 : CS (state 13 0xf26b3edfcce7cb2984d25f49224ae) :=
chk 7 5 4 4 6 14 0x9f6aa2283b14d126ead2f468cb423f0b0569570b50d4ad196a8a9a814ea54de23356285160e5195a9ac8e1acd2c62ce729494b20e2ce2e85956cda2852a7f0b1474b81fd5acd2862e91b540fead2daa56697b072474396923042a72ad5597acd86a6b3109c9230da18cd2cdaa2a2b327e0e519174342959a5ec1c28cb398b545594a51d0e5b27 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c707 : CS (state 9 0xf26b3edfcce7c44586c7) :=
chk 7 2 3 2 5 12 0x38a6acd07166c95153f50d05ecd523a28a29959a1214d532428ca52b3489929234ac1b532cd10695a6a1c53ebd2448986a9ca2a1e9592b428a2cb52b48ca793f355e90f27e87a56fd5284ad559fa5ab111a44c845290aa38aa4ab9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c708 : CS (state 10 0x1e4d67dbf99cf888b0d8d0f) :=
chk 7 3 2 2 5 15 0x4850345d2b0854f465b156695c640b6cf50b2117e4ba7e4e62f294ac5fd1517f59a2a85296db3523690936a59ee66cdd8a1fa4d98b290bb7ecacb6cd6320cd8ccd462c859612f2b10a6591e9b919a3aa33505e9568ba5c9f576429ac54f75cd3c4fe2b5909b5989b53846566a74784eacd5f25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c709 : CS (state 11 0x3c9acfb7f339f11161b1a1cbf) :=
chk 7 3 2 2 5 13 0x2a4bd8392e44cbd4f28a7b90d2f67e59a9641c38a26b36685990254d164b4713f2e55551e5a03cc662f479aa36a78ad8ac9733fa3a5ca741e5e51cd52d64a9f059cfa8ac85351524fa432f6292f4d61a2a52f4354744c9d92b245387b29671629155c8b925d2fa7a4b2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c710 : CS (state 13 0xf26b3edfcce7c44586c6872fa0f25) :=
chk 5 3 2 2 6 7 0x2bcc50911ef3f538d520cb54f84745d1e122c513eb53355f45 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c711 : CS (state 14 0x1e4d67dbf99cf888b0d8d0e5f41e48b9) :=
chk 5 3 2 2 6 9 0x4da7d2b13e95af421506489465d84db153e2349f5156b0d13f96a5715 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c712 : CS (state 15 0x3c9acfb7f339f11161b1a1cbe83c91708f) :=
chk 4 3 2 2 6 6 0x10342caf11934e1a6aa2aa7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c713 : CS (state 16 0x79359f6fe673e222c3634397d07922e11c9f) :=
chk 6 3 2 2 6 12 0x85107190935494a4dc38cfc694684690e5f4e92225f614fc519022bca32ec9146d14b240c7328c59bdd0ac521a2a6068ab2c2158a2ed0d3dc831e68a8ca9c4696a3c862d1a3ca9d762173f4bdee9b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c714 : CS (state 16 0x79359f6fe673e222c3634397d07922e11c9e) :=
chk 7 3 2 2 6 14 0x12ec50bb4dd2b2452e4e4f733454656a2aa6a3a2f0d2251953841a5d0359cfc2b6bb4ac914b90d355510c54f5431e5175d923454654e65cbc5161a8a8204875dc3424d76a92f49119b2b629960a5456c6a721af724d66af (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c715 : CS (state 14 0x1e4d67dbf99cf888b0d8d0e5f419ee9f) :=
chk 6 3 2 2 6 13 0x59851b16c2538854dc3425e972cd1b48d8b3d12da887d20c90acd236294e435362468ba5ec5448bf94f3f48ca38c848b14b592919232449372552d14b9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c716 : CS (state 14 0x1e4d67dbf99cf888b0d8d0e5f419ee9e) :=
chk 7 3 2 2 6 17 0xa54a425d665c90352ce42cc87bf94f4b429ccf3d434b99c885355471ecb9495233f12d66906948b108bb14cd599626ac4d29296725c859b150d354a512241a27472e67e929fc29c4359a912e6732f1233d8a28c59cd9d2548abc14a8ba8b3515290a6b3d4bd8a224b34fca2cbe1ac9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c717 : CS (state 14 0x1e4d67dbf99cf888b0d8d0e5f419ecb9) :=
chk 5 3 2 2 6 10 0x10b3f23d1b28d2f4ac9783cd2d2f224a547a4225cb511ea54542769e8951a4a9f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c718 : CS (state 14 0x1e4d67dbf99cf888b0d8d0e5f419ecb8) :=
chk 7 3 2 2 6 14 0x4d4a328a97a6b614ac8d890d867e979614bc5ea8d5e10a4bd65210be8a9352152e52a8cb0a9f2f4fa56c512f2bc51a5e775384854a8694e97d853e95c9489a4a41892a8d2f4f89c92333cfca34bc9f53c642dea34bc4566a429074f4f8d54354e892569294a2f440a949f8c9128aa3c3391e4fca8a7e062568c93f92a3d5e2d53507f4399a57b1636b3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c719 : CS (state 10 0x1e4d67dbf99cf888b0a26c7) :=
chk 7 3 3 2 5 14 0xc908ba8f3f8f8a553e466293f8cb542b67e05ea9f4556d853991a32fd08ba3d4fbb95d23c0ce47ae30b45cab56d867e4fd4f91cb44de7e5e82ae7ea9c7dfa21c0bd55d4d77b7acb3f96d541625ecfd3785a8e8b97b4fe470d096abb3f176a3c5d0e1233f2cd562ae46147a2ab4cd15aa528657c8d9325 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c720 : CS (state 10 0x1e4d67dbf99cf888b0a26c6) :=
chk 7 3 3 2 5 17 0x1fe168fa5e0c952a1a9fa9c5eabc978bb4c59a3ecb0539ef0d3f4d5147aa96a10e9e92269a3f4728ef729d7a47daa1172f3dc4bd170d494af649ee7e51c4b67e2b556a3a4af74ed6643423ebb22c47aad2d9fb544995e126bb3dc8b2bc7f47946b38b88fd54b510d9f89345c8fa2e979f43e90ab925e8f9668756826e7f0b18a9321d1748af52ebf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c721 : CS (state 12 0x79359f6fe673e222c2892e57ab3) :=
chk 2 4 3 3 5 2 0x45d3b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c722 : CS (state 13 0xf26b3edfcce7c44585125caf564d3) :=
chk 6 4 3 3 5 12 0x1370a917c875f9214dd5e4d63f0b15e8fc5caa95f2f232aa81ee16c751d1747cf79f8bf3deb625b558acec8ba5f2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c723 : CS (state 14 0x1e4d67dbf99cf888b0a24b95eac9a4bf) :=
chk 6 4 3 3 5 12 0x40d4d569368718c9f28c4bc9142a4c4cd554ac2990e9acbd4f9f88caaa24e7f3587a3e7b13bba89f117a3a5ea32868690a9326e8b0728e51a1651e8a18d4342d2d24ca346eab15 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c724 : CS (state 14 0x1e4d67dbf99cf888b0a24b95eac9a4be) :=
chk 7 4 3 3 5 15 0x11914f5550d419173f12daac549a8531194ad06486667b9f8795288b4b8a394d45266958a81c6672d4555383899cdd1f41d469f1618a94a20e8340c83a2aa34fc5c27e8a11545ced4547ce613f074dd3547d470b2864ce9e5183a9ed0b3dd3e21c834ad5e13ea3946a1d154e514b0c563f23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c725 : CS (state 11 0x3c9acfb7f339f1116144972bc) :=
chk 6 4 3 3 5 11 0x9fa9e5fa56ea31d4faac346397efd09fb1d0f9da9e4ed7f351554ad3f4d5219dc547b9668a92eab (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c726 : CS (state 12 0x79359f6fe673e222c2892e14ad3) :=
chk 7 5 2 2 5 15 0x47c0894fa8d8a24d5b174fc54cbc4de0e0f2754fd5a52e3297af49ba4a06aa1d2f28d8a0c957a8d2124b2f22492a7f1f06eb156a7e2e0d544c945eb14354b192ab48c95a8f638c92f49297aad7bceca7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c727 : CS (state 12 0x79359f6fe673e222c2892e14ad2) :=
chk 7 5 2 2 5 15 0x3697a4b642283454f8c68a84fa165192d57c8ac2d4328d034fd2b3baa8911cd2321e519224dd3e5683a95337254812457b3b3358a2c40f7454d52d0f65690ecd6a83da04ad5ea56322f46a8bd5363262b349f538ab12a51aba4dab4157671e55ab31369a87943e32cd15a4848b4fc1e52acd4da6a54b264ac7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c728 : CS (state 13 0xf26b3edfcce7c44585125c2919abd) :=
chk 6 5 3 3 5 14 0x1564ba0e1ee9bc28254f6712b69fa441667156e6aa8a9a9e90b1ed233b166519262acea53d16324d44b9665155983a54a786afc839078c92e177454d54d0f68bc354ec7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c729 : CS (state 14 0x1e4d67dbf99cf888b0a24b85233578b1) :=
chk 3 5 3 3 5 5 0x9ab2c56a1a92a6ac7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c730 : CS (state 15 0x3c9acfb7f339f1116144970a466af160c9) :=
chk 6 5 3 3 5 11 0x126a68712550d4956683afc1ed37a2a9a13f4de47451399fa6f2112a9fcd61a09b1fd0e47ca322d5648532ad24416687a6d5683a2e23eb348d0e959291ac7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c731 : CS (state 15 0x3c9acfb7f339f1116144970a466af160c8) :=
chk 7 5 3 3 5 11 0x24cab09b4ee0e3da47030952330b4ad2524c4f53b4961eab5f90f53acc11687232b325d7f1705991a6e4de5a13f48cf648d0f0f73f4b55628a9aa5a718b838acc9b2b52d43a56320e2042714aaac1fd5a1c44ece295599468703d9c55643a444aa064ac7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c732 : CS (state 13 0xf26b3edfcce7c44585125c29198b1) :=
chk 4 5 3 3 5 6 0x254d34552510786a168a92acb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c733 : CS (state 14 0x1e4d67dbf99cf888b0a24b85233160ab) :=
chk 4 5 3 3 5 7 0x1173dc9d2d42427b9eca3638389ed7ebd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c734 : CS (state 15 0x3c9acfb7f339f1116144970a4662c154bd) :=
chk 7 5 3 3 5 15 0x8aa7c7b4fc4fd8a8ac5c25f4b28e0e455358b9077bafc21d8a04f550f683b1483c36e213e5f4a87b2563247e46c710e8384ed5a41c1c8c95aadc7d4f26a96a76f74de1619ca31ec1c4f68388fab506316324ab1d3e336b311f4648321d0769d8e2e4f42aa53a1a965fda769979372c2a7255199191747d3d4bd7745 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c735 : CS (state 15 0x3c9acfb7f339f1116144970a4662c154bc) :=
chk 7 5 3 3 5 13 0x9a90f1f00fb162a54a7e1154d58a92a7d67174350720e4962e9aa1abf043a2d964fbdc27e9a997374f8f64d50e146c512128d3ead4352f8b89fc5d0b4bd7e2ccbf27d237bd142fc21721a2c3515044a7cb31ee8a91c955ac7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c736 : CS (state 9 0xf26b3edfcce7c44246cb) :=
chk 7 3 2 2 5 14 0x10d1fa9f09d4fa724aac4b31213b890a6ab39de1a4e54d3f4ad4353b59886bd5352749dacefd4fb2450529938869dc21af53c9fa9f589271eca8cbc2632581a7a28c5a64e7f2ed2586a7d2109ea9ab3c9d3b8690d90abd922ed036ac1c26aa76a992135b1b255f1f15e43a3e4f82be6fb188ca0256a4a96aae3e9b83cd253593b349daa69ba4f1327daac7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c737 : CS (state 12 0x79359f6fe673e221236531dab13) :=
chk 5 4 3 3 5 8 0x85cfc4044e5567f9fd0d1f1562ba8ea325293a5b4f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c738 : CS (state 13 0xf26b3edfcce7c44246ca63b562527) :=
chk 4 4 3 3 5 6 0x58c61e4d0750c3793ea8a8c488a14f95b2d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c739 : CS (state 13 0xf26b3edfcce7c44246ca63b562526) :=
chk 7 4 3 3 5 16 0x24ab33149f09b2564ab0ab45193e56c642a31750e9222f354fd439281258f8de671eec739808272c49a52aa4a565e95b450b197e7ea7a7656d3432763167b1d353b9fc9428e3e4e67f358cb348395d7ea869a86f22e5ea9296a9e95c1cab50c959ed9a216529459aa9299c7c66c5c1be2e8b23f2d27d4649451c5d4342c56a5b077bcc48ba0e22f4f9689ca8f1942c7f9f94641d0120e80a9deec3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c740 : CS (state 12 0x79359f6fe673e221236531da925) :=
chk 5 4 3 3 5 11 0x1432c4a341c13953a7eaf47d45668a341c7e952a1ab67623e9ab36622873f51c51c7e26c9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c741 : CS (state 12 0x79359f6fe673e221236531da924) :=
chk 7 4 3 3 5 15 0x22a938869ed5ec90af2ae7e7bc2c58cb428e3e27d4e334835d83360241a26a12e47f2cc51a9d8626aa3c7ca18f64fcfd2730c56a564fac6162264da7ea7a9a9ac0413727d475926ecd27f13a28337124fa9e6b0d64bf47e8af256584d14652b8bbf5860dafd5253164ce45793e1faaf618a30bb9ec9fa2a4eaf5ea3e12d8fd8c8b2ec57b0e2e1435d52a57c359307 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c742 : CS (state 13 0xf26b3edfcce7c44246ca6330d5ea3) :=
chk 6 4 3 2 5 10 0x7ea9c538c53bc344dd35268e245d2f8094ebd048e3cee194f5315152962ed11352441de02bd4554a3d4a54546294a83a728a9fb1768a4a9f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c743 : CS (state 13 0xf26b3edfcce7c44246ca6330d5ea2) :=
chk 7 4 3 2 5 13 0x53c9c2ec7f2ceb64354e80c5c4e4a1939932f113334b38bc9486a161429a8fe4654e59b3449e87132c62e53cc929e5efd1524f94a8b9392452b294b1929505ea52c5da259835af53927b291bd8a4352112143539b7c5d4e0a953966f55164b071329aa427b90d4ac2cace0e7b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c744 : CS (state 13 0xf26b3edfcce7c44246ca6330d5d07) :=
chk 7 4 3 2 5 13 0x53b260690a726892d5ea562de6aa9c875dcbc978de93d3c7ea1a0b23b5ea4a9e9aa2a26acbca348492cf60618a245413f5258b9aa5eaecafa9e362924be1a90c2cd51aaa7938d52b6a39ab2d495ee9f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c745 : CS (state 13 0xf26b3edfcce7c44246ca6330d5d06) :=
chk 7 4 3 2 5 13 0xbf9fa0676120485519636f0f2b796251c6c66a422ed39a1850ec29ba935948525336373f0b5314bd42a4221b353148529dfa6aa4a454852953929e0f9391f53a9b9394d5372955b1fa529fe36c54945eae5469f0a53d53e0a77aa7c27dea66b253d8da7e4e53f2029eb265e14a4ca7c548fea1cfe4a25d2d28c92a5a9eaa49b12f0309124a9fb143d63693a8a9fa9e2e9f2f5aaf7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c746 : CS (state 11 0x3c9acfb7f339f11091b298cc2) :=
chk 0 4 3 2 5 0 0x0 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c747 : CS (state 12 0x79359f6fe673e221228bb56272d) :=
chk 6 4 2 3 5 10 0x153162629673f0a32b698dac59ad65591f225462248d1fd1ea563ab48c9662cd022df5b171b7cfd4f28d4a98aec2ac8b4397d5d922bf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c748 : CS (state 13 0xf26b3edfcce7c44245176ac4e5931) :=
chk 6 4 2 3 5 11 0x15d50c50d015ad476393f5f90151cc72f497afda618e5fd0d47585ef452fea0a8e57d475ad61a2c9c34e76a9a8b39 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c749 : CS (state 13 0xf26b3edfcce7c44245176ac4e5930) :=
chk 7 4 2 3 5 14 0x4bc5f9ee69893952c723e45afc2cd4e9fb4d92054d055d2fcd3bfcfd4b50d7656c5751f3f296939813367f41a3c94408a4cbcb34fda607ea1ab55d29c6991623ed35ad5392accae95645862d755350e4b3f638314a734e7f257bce424b5d4e58e69845c94a74e57617a53d144eabb254e56729 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c750 : CS (state 13 0xf26b3edfcce7c44245176ac4986b3) :=
chk 6 4 2 3 5 10 0x10149439a9c538fe8f11e42887509275fc8c97a4ea3d4e21e6723c7f4ba3683b3424e730b62ba5e8e8589d25cfebf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c751 : CS (state 14 0x1e4d67dbf99cf88848a2ed58930d64bf) :=
chk 7 4 2 3 5 14 0x119405314b4a2919939ea28c8923d4b92a6296a7c244da808a323c9724447a657a24a5398a439ea429b4518da4e8f297a5c39a3c2e932894fcd445480cc4f51314ec947d4fb2415b9a94e978c84793e51a6a892464a8390128b258a9352465a81 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c752 : CS (state 15 0x3c9acfb7f339f1109145dab1261ac97ca1) :=
chk 6 4 2 3 5 12 0x28ccd1529693f4712d2ad8e133352054e47891214794fa62891025392f25f0f5493e9708f1e4a3a5c55070ab404be0812fa5e1e41835cbc98bdd3e12d408ee39b351ea5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c753 : CS (state 15 0x3c9acfb7f339f1109145dab1261ac97ca0) :=
chk 7 4 2 3 5 13 0x448fe3ea943e91315518a52c29588094e9ebb17c5d95b4b54a939ae5e9f24b0709f4e54a53d39272a5968ab28ca55164af728a7a8a59394323c44d14f54643251b98a8a1cc9d4a5ea83cbd0e4bc812944c94a548814ec952913f8784fd839aaa29f26aa998a52f57b84c94b25404f524b072c69fc642974d8ca6abd668429133523c7e9fc7aa043fc5546a7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c754 : CS (state 13 0xf26b3edfcce7c44245176ac4984d3) :=
chk 7 3 2 1 6 10 0x25d312b4a495a4a8b1a556198cb5011314fd475f9525895b2512f9f94650828c9562a7d664b43cabb2513f4fa542553f195688712a254c97b8bb27e5ead2846495a4face621aca113eb32b41629f95a324492a12b3956a9e4ea5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c755 : CS (state 14 0x1e4d67dbf99cf88848a2ed589309a4bb) :=
chk 7 4 3 2 5 15 0x10e954ad310238e23f8c64d51b42d02b34a9220c651c95321453155afca2a329692d4a8a1d1e4aad09a98d16518839cd8e59a9c23d5a2ac8d53883a34b316687a593e0953990eb358858912a191a7327c4fa1d4658c27e06a1cfc163894a9464f898a55254cacc439163fa063f4e6a1c1c2590750d0e975fbd452d3f8c845d2e521365a21e4a98837a249523e28a1c9289522632ad668398fea1b354ea5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c756 : CS (state 16 0x79359f6fe673e221228bb5624c2692e966bf) :=
chk 6 4 3 2 5 11 0x5368e37a4f1950464cd49aa4e23cfe5593a5751651c9428293a1d5a9a9032d28f1b08b46d2a4c8ccabb2524a8d927a0a555a23c43c6e1e5048fa4b0343d2746d3ef5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c757 : CS (state 16 0x79359f6fe673e221228bb5624c2692e966be) :=
chk 7 4 3 2 5 11 0x2b5194ac31c950f10e87895cb519ba88f11e7f4ac4aa9c87a58fd16d11a82ad51bd47aa32a4834a5a4a8f28f0dea321e972712d52cc427f1f7ea169381fc6a9c9472792893a9547535254ae3221c4592e438fe4aaad41989630a7448e2c906755cac19e1653c3e6a4c43c92a448e2ad4ae5acd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c758 : CS (state 16 0x79359f6fe673e221228bb5624c2692e96483) :=
chk 5 4 3 2 5 9 0x43ab44c48950d5a55bdc4ba6ab10a9234814492e37a8c28ce6a7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c759 : CS (state 17 0xf26b3edfcce7c44245176ac4984d25d2c904a3) :=
chk 6 4 3 2 5 11 0x5591a9140515192488cd244871e52e42c1952b194952752a2aad0a94f89f4ddea93b147aa4ea704c98d3e1fd9a3ea8e5156b4b52208ca628b4b4c6cd448cd18cad1029f4ba2abf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c760 : CS (state 17 0xf26b3edfcce7c44245176ac4984d25d2c904a2) :=
chk 7 4 3 2 5 15 0x21c4793e731ea1fd9a4398cbd119398b28a8859cc6356ac420ecd4c4c6a715a3994e378c72027f3dca73182fcc43193f072864fa5deabf13f92a32839077ac0c15acd3dc8905397d9a6739a0614a45a7e5694ecda189a8f792b342b4cd274914b4e63f87ad0cc64786464e9fa37432fcc5150fd4aa0696a257eab (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c761 : CS (state 12 0x79359f6fe673e221228bb517b07) :=
chk 7 5 3 4 5 15 0xb32824690ead10634d272b2ec9f051c84d32fd1fb1893958bf29e8e2456625c8fb1e9eb90a192669967598aa8aa689694ec752cc4344c52e6b252ace26ea318f594f92f0e243b1486a62a75d88aca43acc52da38b9236bf4be56c317212d1ca3f6351a062871540c3792695a32af5fcec5661a8ca425365acd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c762 : CS (state 13 0xf26b3edfcce7c44245176a2f60d1b) :=
chk 7 5 3 4 5 17 0x1354c52d094a4c9f2c64e9889087b94e439c61a9888f5ccd456e6afd17232cb43390f19d0ac561acc2cc5592a599cca39391608b36ae6621fa54afc67166af0eaa329d87150fa4993e5c91e19b2b1dc8f53a9429e2a9a851b154abb17227d26202c32e4da599159883e92a9f4c54ad3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c763 : CS (state 14 0x1e4d67dbf99cf88848a2ed45ec1a352f) :=
chk 7 5 3 4 5 13 0x42c9f1bc368e626444d16ad4b8ad57a4c4ba8d2d15b23ca79a8a5a4e6297253cd54a49e6217e68cd4a694a4050d346b2fd8784cc3e56c314a14afd9589fa272d434a6cc55ad309544d5e1464ca6a4794e97146539323ea9586bb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c764 : CS (state 16 0x79359f6fe673e221228bb517b068d4b9faa5) :=
chk 6 5 3 4 5 12 0x18e939864b5194a44590ec730c7751b148f0cd61a26a70e68994628c674ad8669ae4a085aea6a0b1e5a94a32ad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c765 : CS (state 17 0xf26b3edfcce7c44245176a2f60d1a973f54915) :=
chk 7 5 3 4 5 14 0x146499e4ac809acdf06a3b3d8c9a95b3b4ada658849d0ca3282a9d157eaf1065191a1cc9328d7e59814d2a519bc80a1c8d24cad69ae46884ba3ca35f8bf20cb1a96b312e6994633ae66a53a5253447afd292c656c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c766 : CS (state 17 0xf26b3edfcce7c44245176a2f60d1a973f54914) :=
chk 7 5 3 4 5 15 0x2e4c3080d65733533425b59535726682158a9323ca35f893a069f90d3461e80cd51918b2918b2d08fbdcad8615a33946b90bfa3a569fb0d13698cd29c63c4d7697135204952168744d5e5050b24d27282cd283135f92b4fd592c72d504a7ca4a789719d721a35186ab680cd58644d76b3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c767 : CS (state 15 0x3c9acfb7f339f1109145da8bd8346a5cfc) :=
chk 4 5 3 4 5 8 0x49cb156422d0e558934fcaf4a5275f97715 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c768 : CS (state 14 0x1e4d67dbf99cf88848a2ed45e30e0eb1) :=
chk 6 4 2 2 6 11 0x2952d12ba69472ee5a90bd41648340c552521a9287328ca914a4693242a0dea8ca9c2952563ae4638e6b30c925deabf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c769 : CS (state 15 0x3c9acfb7f339f1109145da8bc61c1d60c7) :=
chk 5 4 2 2 6 6 0x5649ba72a54944f8a0a7deb2112d4654a64a4acd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c770 : CS (state 16 0x79359f6fe673e221228bb5178c383ac18ca5) :=
chk 6 4 2 2 6 11 0x494f525ca713e4ba152d0a14c93e4290327d4f2f0929fa67089235878dd84854f93746c4fa72d14955ea305f42a5acd125669468f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c771 : CS (state 16 0x79359f6fe673e221228bb5178c383ac18ca4) :=
chk 7 4 2 2 6 14 0x27c5195ef518b153f421515495fa28c9babc96a429d7a842bf45065a98a5697bd5214542fe1a90a2ab54969a991425997e17f470b2bb7a93a28f7b4e55953ca7abd8a10236d347aa748d5aca43f4859ca2a94a429289fab298a732f1ea8aa4aa34849d3354e478a1a8d034fc5491286a428aabd7e23c8524c5fa429299aaf40d66c9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c772 : CS (state 15 0x3c9acfb7f339f1109145da8bc61c1946a5) :=
chk 6 4 2 2 5 13 0x3b4de6a9683bcb4f58d83b913359ca2a25c7f7e8535164a9f08abf47d225354faa431e9e978931fc7d0fa5322a894f91eb925a979359c92223c9cabd9a7a82fa7e2ad1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c773 : CS (state 15 0x3c9acfb7f339f1109145da8bc61c1946a4) :=
chk 7 4 2 2 5 11 0x405474e529097bd51a5f96a4e91ec915e6393e314f5a094e334b527cf54c8b53d502434929ea9f13aa72fd928919a968c52d6727a8c71e53929a97b4c671729f7ea5c314b94f8813257e5387525cac92e46973350bb7a98b297e8b1d144fbd48d95eb53164b15 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c774 : CS (state 16 0x79359f6fe673e221228bb5178c3832891ea5) :=
chk 6 3 4 2 6 11 0x2169f2064095e6b3452d24a539354b531495420d6a7912c7809a24d632cd11b39a32123256389120d023bac4465fa31caf40e4a3365b13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c775 : CS (state 16 0x79359f6fe673e221228bb5178c3832891ea4) :=
chk 7 3 4 2 6 16 0x10d97a7cc714e5ca620a77ecd5294b52f09932637317a850a144ca7429e6acd928a127ebf5a9b48da4a284c92742353264a9d9a4284fa64c97a80fe819aafcc95aa24b1066b252210a9699a7f26a73589321e4bf2c53a24c7f0812649d9aa52a6c956ab315b9a8992e4a110246a1489a744b5ea20d0a4eac5fa9711a11ac9296a12e4535417a8b35cac5fa2c56a0c97ea1493ad64b15 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c776 : CS (state 17 0xf26b3edfcce7c44245176a2f187065123a36fd) :=
chk 7 3 3 2 6 11 0x92a93474a55b1495461aa753c4d64a5ca9e9f07aa1d3e5884f99255a157e10a870854cafcb153c5410f4958a916489310ea74c8a727d5917e9d9a99a07d3f94ea7a1562b31025985799a589cd4e25b2f4953ea5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c777 : CS (state 18 0x1e4d67dbf99cf88848a2ed45e30e0ca24746df885) :=
chk 7 3 3 2 6 12 0x59d352726a5f4bf09bc3d4e95d36624aca794bd43f90f4acc92457e192f5224c54f8f52c54e27ca752c94485315f852acd4ecd1a25997e2fd473355b05fd4532adcc47bab6538bf21d32b314e5fa266a4d475245630d0ea6492210e9b8ff4d1f53e5291a3d4a52c54f15 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c778 : CS (state 18 0x1e4d67dbf99cf88848a2ed45e30e0ca24746df884) :=
chk 6 3 3 2 6 12 0x26335086a9ca19a84ea9b35988bf27e2a5a5214489d59bd4a6a2a0e2af27d661d50127d7eb5038a25315f89f8ef0353b344dc5f1fc77578795399aa5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c779 : CS (state 17 0xf26b3edfcce7c44245176a2f187065123a352f) :=
chk 7 3 3 2 6 15 0xa798cd426aa1224a72fe1a1766d1dd2b92b34a693e959015fad498a7ea593f87a56f51024b5a2928f54054ea517e7aa1e9c80ee812a6165da844d532bf2145fa568c9eaa727eadae442a325cac49cb152e15e8110a9f1ea194f5408854fa9c534ceb929e53b154afd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c780 : CS (state 17 0xf26b3edfcce7c44245176a2f187065123a352e) :=
chk 7 3 3 2 6 12 0xc71dcaf27cd317f7a8c76689ab34448ca3ba9686a713e69843cf754cc43fc54af22686bf10e4f8f53dd133395eb304ba847f2e43facc50972a5638c52e53e0931fcb639c3c9f0914049f4ca5c27d32d35f829497638994a55ea10af274854ba2ad12e43b8af2752e8a86b21e854fd4aa713587a2a578994a53f4bafe862ccb909aabca74b8a1464c55289759b3492927a1c4ccefd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c781 : CS (state 14 0x1e4d67dbf99cf88848a2ed45e30992d3) :=
chk 7 4 2 2 5 14 0x16644c34089908db4d1f56653890a5e05390a7c959da4f2556828cb192acc92ab5faa51129394a4bc24a2fa24831dd3ea346d8a092d146544821d1232bf54aa346c7d265668388aa8d4d4a52111f24e8a0fe539dc950d14a54cbd5aaf0a0acd314fe4a14f2f4961b13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c782 : CS (state 15 0x3c9acfb7f339f1109145da8bc61325a4bb) :=
chk 6 4 2 2 5 11 0x839fa528ce519cd130668fa8f44e4a335137ea0eb310711b98a1a2ce4a7d2369aa4a957a88f25e44a644aa4b076687333546494f5314fd28e26bf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c783 : CS (state 17 0xf26b3edfcce7c44245176a2f184c9692e97f07) :=
chk 5 4 2 2 5 10 0x1250872448f3f8e65783cd4492c6caf498c71fcaf46d46f526290a4acd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c784 : CS (state 18 0x1e4d67dbf99cf88848a2ed45e30992d25d2fe0d15) :=
chk 6 4 2 2 5 10 0x6294efd28c9508b7e822d6649c951e1e47e95a39a2c93a188b519250fd4295ab127d3128e36f51465050b5691eaf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c785 : CS (state 18 0x1e4d67dbf99cf88848a2ed45e30992d25d2fe0d14) :=
chk 7 4 2 2 5 15 0x3d50d44ca289fb149fbd4a4c9e522b6854050d9a8a94ed350bb3f1fa9ab342c48b47c4c1fc93bf8589e47347c9c43926af0794fdea9f0fe4891657a8e4a254af2a624aadcfd3525522f526acd8dacc29aad44ca386859ab459a649123c9d27e4a8909f224b324e4fab43c916449524ea3c6693a48a8e4a112ad2267aa6a81a1e8b21a44a8e5e29a14f4d36966f513538aa6a0b363731 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c786 : CS (state 17 0xf26b3edfcce7c44245176a2f184c9692e97d07) :=
chk 6 4 2 2 5 9 0x162468732bd5af511546a4a4a87aa4aa533492abd5aa31fa85a6207347ac45452537a5437a8dea485314959a2255eb3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c787 : CS (state 17 0xf26b3edfcce7c44245176a2f184c9692e97d06) :=
chk 7 4 2 2 5 13 0x3faaca398bd4235130d047a2ca32adea9da4e21d5f150cd15ea6a7ead86ce41168728caf8a89ca8b3752854d4b2ba1ccd0ae42a3ea31357aa1ab159846b349f08d7a95ab116644a8d4e43626fd02b48959b3454a3f13bf857ab6860feb32a4af4788f98ca92bd4613287132fd50c59aa4b5a86af15a52a9ea623ca329d0d254255663f52752ab562294448a352ab53f25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c788 : CS (state 13 0xf26b3edfcce7c44245176a2f184c8) :=
chk 7 5 2 2 4 12 0x2b4cd11e4c89f56a2ce6558bb0fd52a2ab912e52a2a93ab5460b25d95afd41d662b45dada4b682fd89b1c86a2a24d0d53449c549f56b4c24e9334dfa24cd38384abd5275682eca647bd427e8796a53075987ea5ef52d626bf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c789 : CS (state 12 0x79359f6fe673e221228b4bdaabd) :=
chk 7 4 3 4 6 16 0x25b134ed2730c6693e1192753f9393e81afd0f618c353a5c3692e9588ccfc4049a926a7619170f216a4a7f2744c4d64ea314e45a6b1b5fcc4ad18627e62569ee89b4c2624ba9e1ebb24e6997631498c3c9395387c658707 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c790 : CS (state 13 0xf26b3edfcce7c442451697b55792b) :=
chk 6 4 3 4 6 9 0x4658a1765393ead98a76d308ca7d4e8592e2069366afc284a94b94e2b31b43d2540d7e43c2a68a69c960ec3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c791 : CS (state 13 0xf26b3edfcce7c442451697b55792a) :=
chk 7 4 3 4 6 17 0x19296c1c34e0e8d8970b6495ee8ca9cc52261ec3043d4e96a328761aec4c6ca44c4c13a9f9ee4bc3d86698c38c8c35d824f315fc6c7a9250f54f4b63998b7b94aa73140c6a7a692ebf61976244f54c49765c3c13b5f535ea2ec5130e63194fcd426ea527a49d2f0f619766992746c89ace26a9393a533f23e975f93d47c5695245849c9c8b26ccd5f9a614a50c9c9b515865dc960f03 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c792 : CS (state 12 0x79359f6fe673e221228b4bda8cb) :=
chk 5 4 3 4 6 10 0x13e999ae544d522a0d35290eef743c2053e1ea27eb25dc360eb11394844ca773186a6ac9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c793 : CS (state 13 0xf26b3edfcce7c442451697b5194bb) :=
chk 5 4 3 4 6 9 0x28b070be4d8a534692a28a55ca1ec31329496243afc2c57f13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c794 : CS (state 14 0x1e4d67dbf99cf88848a2d2f6a32974c3) :=
chk 7 4 3 4 6 18 0x224ee52a848f14a7eb44509fb3f12751d2e0629135b9aa9298a4286993273b82aa62cd5214364e974f8a3af5293249f135486aa2bd925961a999fafcb3a7e4fd3e5255b34cbdcfc7aca672a3929485930721a8c82e53ea34fc999ca5264bdc3f4b94b88697b0769cac4057a7a94909f5fc9cd14adfb0f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c795 : CS (state 14 0x1e4d67dbf99cf88848a2d2f6a32974c2) :=
chk 7 4 3 4 6 14 0x2aa9ac34a38ad8389390f3f578b92bd3195847a948fabd314faf40d6395781ec724fabd2156b249f88b99a4e48487a64fd13aad4ad2669896a833f89813697a7a8b3310f4d57213a979393641d2757a8a93056d55479f90e4589aae5459593ed31261ecaf3b8970726712e3da0eb94fa8c98856937659fc4d7a0f5879169344c9b2bc13f2798a8c51c1d92bf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c796 : CS (state 13 0xf26b3edfcce7c44245169742daaf7) :=
chk 6 3 2 2 4 14 0x4b4ad08f1599fdc42b4b121cab9faa7395265a32455ce49b95d4de624c626ad94a1ec709514a56937296397e96cac12a66c9e5a89986bd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c797 : CS (state 14 0x1e4d67dbf99cf88848a2d2e85b55ed0f) :=
chk 7 4 3 3 6 16 0x1194e59a4a94d1556839a951550912ab23c9d91e52d2b7a9628b29a95854a1e624e51912b317a97f1569dcac3dc659a93acc9885d92659cd6322628cacd3324dea0b3bfa033593afc0ab66a76b30ab28497244992ed9a28562c72fe6acb09fa566725d7e196cd2f6bf52d665489721c8f11ea5acd8ec3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c798 : CS (state 15 0x3c9acfb7f339f1109145a5d0b6abda1d07) :=
chk 7 4 3 3 6 15 0x25c96a3e9ba969d843a768ca2a15a64bd652bf30e7e1bcc321d4993acc39898d24a59985d9a6f51669b9fa2a4c6329b8a4e3d4515e3e47ca5a5ab39d856acc32d2259d264e61b1c9399a61af41eab32b58e11f0df3f63a5af549c276c796cc52a47d9a618cd30d7f2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c799 : CS (state 16 0x79359f6fe673e221228b4ba16d57b43a0d1f) :=
chk 7 4 3 3 6 15 0x28ca38f54b936439355264e9689fa1d76b34ac49e523363224efd9a87325c7b34c40539438d24ca56b325a9b8b3a4a5634ea6a528aa9b247ea734719a5f95919745338bd69cd6625b42f68ecd245132942948f2fec628e56a44a59395d51e967bad85d92a98a1d273353b2ac25b6126c4dce50e55c4c2a4b1132a53db4e7ec7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c800 : CS (state 18 0x1e4d67dbf99cf88848a2d2e85b55ed0e834798f37) :=
chk 5 4 3 3 6 8 0x43c4d5130d5925a285876f1394d9a62b51559893a6294a56b3378a52cca14ad873f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c801 : CS (state 20 0x79359f6fe673e221228b4ba16d57b43a0d1e63cda7ec3) :=
chk 4 4 3 3 6 8 0x1564d92e48a5647a8494a2a8ca56b3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c802 : CS (state 20 0x79359f6fe673e221228b4ba16d57b43a0d1e63cda7ec2) :=
chk 7 4 3 3 6 14 0x1152534b1662f8874ad1f3b0a1cb6e29d8bb4e4ada694317e43b4c378f643a7695a72b394bd494a562525e9565fd0e6220256a731910f154ad669b2860bb9aa569de4d66cd0a5629421ed5a9c84a91f3b4e498ca49921d015995727149b08fd9882b4a12249b294a659815b7bacdc4bd4ed1f619693b2f63212d56a2c2b28f3165abb11eb325a9b0b6cb6feab9c9191933125b3923e8713 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c803 : CS (state 19 0x3c9acfb7f339f1109145a5d0b6abda1d068f31e6d3e) :=
chk 5 4 3 3 6 10 0x26280d645096680afc44cbd535592b2449eb7f47848d1cc95fd24ad17e619572b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c804 : CS (state 17 0xf26b3edfcce7c44245169742daaf68741a3cc6) :=
chk 5 4 3 3 6 11 0x4d58a5ad2a9126b01226ad03e9fc8f19c9721d5aa493526a7f34ca352602b30b324d2e3d9572b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c805 : CS (state 14 0x1e4d67dbf99cf88848a2d2e85b5196c9) :=
chk 6 4 2 2 5 9 0x11f49c59a628acd48aa6321079519761569da3dee28ea9a76a1cc45264e90c1d7e2729da2a2769959c9d5f0d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c806 : CS (state 14 0x1e4d67dbf99cf88848a2d2e85b5196c8) :=
chk 7 4 2 2 5 13 0x91505154c84cacc8ab1f211028aafe6a26a50abcbf34653271355064e8ca5290bdc59a2a4f93950e430f07aa932723c56c3d8e21a9ac9d214f92954d1913925549aa9492d69a8cc3429b2786c860e2266695593a6a7ab1c96a329c95af71ea9f23294a430f598a349d474ec69976bf23d372769baa6a1a26a3a4e69b1c49dea5a92aaf09f3c95e63c3e2ab1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c807 : CS (state 15 0x3c9acfb7f339f1109145a5d0b6a32a0ec9) :=
chk 7 4 3 2 5 18 0x146f53154905d94661b1ca084da546f9fa769393f5d672b32a5ea6297a2b6ab29129554a99fa56a4cc46393b5997e4aa6214ac726c9f2bca32fd5a136bf18aaf5ec5430cd39895e2aa9dce5490bd254a327692bf9393f34d270c5254d3acaa73995c34a4a626185fa6c5f966cd30e1b21 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c808 : CS (state 17 0xf26b3edfcce7c44245169742da8ca83b218747) :=
chk 5 4 3 2 5 9 0xbd2c49f9464c93e2fd59989669bc545f94d2ee1b2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c809 : CS (state 18 0x1e4d67dbf99cf88848a2d2e85b5195076430e8d2b) :=
chk 6 4 3 2 5 11 0xbb594a5ea49d722d6acd361b3f2bc9384b98f4d4a5715067e2655f210972bcb5316d64868294ab2bf14d4b94a5797ecd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c810 : CS (state 18 0x1e4d67dbf99cf88848a2d2e85b5195076430e8d2a) :=
chk 7 4 3 2 5 16 0x2b6a50a6c3549b1cc4ad973452aa524bf2e6c662d045269a2e562a0a53391ea285325554914daac34314b9acc544b6c741938a08b95eaaaac94a9f5c64225a9f246321415ed8d59988a5314f73351929b219c841a648f5d8f717a5298abb56c2c6b73994cfcc7ace4a4a513247ae2bb25ab2d567e27ed19c82648f5d9233f2bd8f43062cb69a5897aa089cbd4c594a2b37 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c811 : CS (state 17 0xf26b3edfcce7c44245169742da8ca83b2184bd) :=
chk 7 4 3 2 5 13 0x12b40acca327c9589fa76ad4ad5e26e622e29f2b52b93a4c30a8b25d264551f518a34cd9b470ad27e8fa6f4557849d26ad21d7224eaf23d4a296620bf49ae4a528aaf95845662a7a3eb9a3b4c958ad4c45769881518a34fb1c43a626399abb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c812 : CS (state 17 0xf26b3edfcce7c44245169742da8ca83b2184bc) :=
chk 7 4 3 2 5 12 0x21af549c9392795a3294a429311f25293d25eab30f63f4952b48f13e47bd4e60a54fcec7528449eb290ab5464ec569bd66c721a579fa2b45349156c364ed305d4cc754a51f146c77aaec2b46f4658ecd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c813 : CS (state 15 0x3c9acfb7f339f1109145a5d0b6a32a0d43) :=
chk 7 3 4 2 6 12 0x2c46192952cacc90c989ab410e57a4cc98a919262649631563829ebf5ecc4af2c4131b19cc8f15d8e5fcadfb0f1012b50f14687ac4c33258f3708f638a312b52a8e86af428cf6c912998a569084ed26a3cb5295e89358afd5af7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c814 : CS (state 17 0xf26b3edfcce7c44245169742da8ca83509fac3) :=
chk 7 3 4 2 6 11 0x12d4d458cac98ca40ea539f8b13252b479464f88f1228093e33a569712ea35f8286d64793e972cca3146a557c9c264bd4397e52cb35342e66280d3c5c9664bd544d50e5f97a52d24a4d9e4e4c5352c6bf0975cac65614331316530f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c815 : CS (state 18 0x1e4d67dbf99cf88848a2d2e85b519506a13f584bf) :=
chk 7 3 4 2 6 17 0x28c15e5ca5d67334878fa96998b987cd49a8ce2e47b07b4895e66cd5472744c28d275c99a4c6274712e13ea34fcaf93a4c4553f24c869679aace4e49d3f51e562ce3e23ef527e49c9e52c9021d0f4ac7c937aa662aa95a4c2f922435554aace4e04355b3faca832d53d474ce26b1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c816 : CS (state 18 0x1e4d67dbf99cf88848a2d2e85b519506a13f584be) :=
chk 7 3 4 2 6 15 0xad2e49ba584bc7d4615aa39399a4fd1f23d318992b47d3749c2ec9ac3dea23c7b5c88f2ed4a3d4a556accd31728f9664dd2756a8c16b22ca323d5a5dcb527aca2a2b683135889dacccd22644946a48b39ac7d1527e1bc992ad672704dc7d4949d377aca592c7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c817 : CS (state 16 0x79359f6fe673e221228b4ba16d46541a84fc) :=
chk 6 3 4 2 6 11 0x2cc86886a52f57ba3ead04959894a4e51a26f524e9ba8e2cd139fc355ac72ec3358e7b8c705ca269bd654d63c355ab114a63c9b9729f7b8f53358ec3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c818 : CS (state 12 0x79359f6fe673e221228b4ba14c3) :=
chk 7 3 3 2 5 13 0x4b9d503324a12cc62a36818b32845997aa725e7a2f4b35fc1c17e43a5c5f9193152e89a4ca713a4b94a7f5991931409d38c64c5b6afc4e9310e6852750ea744d7a082464f68393d4ba1d530f0f526b19438b349d0f8994e22aa13d52546546c718e1435f8197e51e7e26aa131cbf8797af7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c819 : CS (state 12 0x79359f6fe673e221228b4ba14c2) :=
chk 7 3 3 2 5 14 0xcb2ccbf40deb074551943c87a07270bf5ea07132321035990363bd459c4c8c91396a953f8f89a94959a069fafc4c62a8ca26c79393d40c48a631312a49626a58790f44c89936a57baac52e6e93a564fe328f94f47e2649d1f44d7e08caccab23cc52b54a89b1cbf87898c4d0f7b89b17a59a5a45a4ccb31e0f3b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c820 : CS (state 7 0x3c9acfa7fb2df307) :=
chk 7 3 4 2 5 16 0x153368fa4fa56bf06193f1b988a3c6d4b95a832114d90a229184fb14d148d9b450a292ad1919558f891a36438955d9169f116b7226a728ccf30e6250462b0e52fd12352e62246959084e6c6a5c8c48d4f1f7e895246a727caf28cc3668a5d04c32764dd3b48d1fb1a96af246bb628a0c8c89a4697b54a0b15a73d1162568247c912774f2628fd044c4794ca83236a93d12a56d3ca366890a7aa1335872d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c821 : CS (state 9 0xf26b3e9fecb7cc1a3f2d) :=
chk 5 4 4 3 5 10 0x11b454137b5a435346d5a356629ea6446d236a93e558fa9ea6341 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c822 : CS (state 10 0x1e4d67d3fd96f98347e591d) :=
chk 5 4 4 3 5 12 0x51d4b94a5615aaf9bd55351354cd4539042a651215651d8d3927caf56cf481aa33107d5aa7af7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c823 : CS (state 11 0x3c9acfa7fb2df3068fcb23915) :=
chk 6 4 4 3 5 12 0x99297719ed4d2f056a667aa49a33b029ee2fd9eaaf2319562d0461ec65054991cd54313b5053557b1c9d93f1b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c824 : CS (state 11 0x3c9acfa7fb2df3068fcb23914) :=
chk 7 4 4 3 5 14 0x10ab72c49f54428e96a794e07bd7cb7a5d4e262fca92de06d5098d4d1127e828196e558a195af74aca1aa30327d4ec532a8d98e2871148ca3cc4aeca51b5384aaacb713b615565bce49f68bf45059a12a48b3453aecb1243119e91b989422228d90e21d3ea76294f4451b7e8bb2bc2ad2a5fbf44fc6da33512b28d8a509a2b5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c825 : CS (state 10 0x1e4d67d3fd96f98347a271d) :=
chk 6 4 4 3 5 9 0x25698a84d116ea18891f539989a2b5050d3379a296acd4f49e91aa19370fe2ed7c9e88baaca435a62995b9922731b28cc73dd56ad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c826 : CS (state 11 0x3c9acfa7fb2df3068f44e3915) :=
chk 6 4 4 3 5 10 0x28491a3697a522bcfac512ad115750ca7a4863a97431f652556422ae3697ab42af5362853a6efd91a5e4be8622da73d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c827 : CS (state 12 0x79359f4ff65be60d1e89c7228fd) :=
chk 6 4 4 3 5 10 0xa1b2b449526ea1cf4699165097e55d83296a8d7d6e3455129d561475f2ad8731147a5a8a9caa253887a9d5657cac29e631b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c828 : CS (state 12 0x79359f4ff65be60d1e89c7228fc) :=
chk 7 4 4 3 5 15 0xb55b4a12649102df7d43b2475244c72ed4798a928d4aca492a628af8596e88a42cd0adaf929a192a28e9dcc4569423dcbb98a46959312dc8f87d7c509325db4c282ae95af743e63436aaa21862d93655c0c11aa326d4ba9b24a9a06ad2a6bb0a7818fe57937a59567bcad8b3d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c829 : CS (state 9 0xf26b3e9fecb7cc1a3d12) :=
chk 5 4 4 3 5 11 0x21e8da86255573515ea394e6185466a8da5556fd2b5452d45453566a5e9e95aa5c74f7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c830 : CS (state 8 0x79359f4ff65be1a315) :=
chk 7 3 3 2 5 13 0x1f4aaace3ed3443c835494202bdfa9f50d571f41d2b050fb2913733d331d07b8289346e3a24c8724687a2caf46d6e2bd1b55ad4253131e56e4392a4f832a628b1fc91122831227921c94a9a8daad32ad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c831 : CS (state 10 0x1e4d67d3fd96f868c520b07) :=
chk 5 3 2 2 5 8 0x14d4dd274a49386b47d76aa9422372147d3eb70cd57846d0636c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c832 : CS (state 11 0x3c9acfa7fb2df0d18a4160ccf) :=
chk 7 3 2 2 5 13 0x177234a52108d29c931f56b1d16a3ea6a23b435153593c044d450e7a9a95ef712aa78da46284955564220287cf5215164e2a4a12bc15e715aa9d37243278ecac93a569e8875d821cce3aa555e05d54a7a8d16aa72849b2be3b1f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c833 : CS (state 11 0x3c9acfa7fb2df0d18a4160cce) :=
chk 7 3 2 2 5 13 0x2027729cd347c4064e9d94f4064223b439b91d27e3eb726a9592b939169b9eec313e5da02a0866a9cbf14eab3de5620261d442bd4e63caca8c9e3a2ce8d24e55aab2b90a6f4d0939ac7d4f94e8e94327c8b31c2656e4f95e6b1435a9324850aa7808538cf3d4a545898a79b8a72ad432be5618f6155d1d50c8ea06b78f894a7b6727b1f2857723 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c834 : CS (state 11 0x3c9acfa7fb2df0d18a4123acf) :=
chk 5 4 2 4 5 12 0x1270891d47d20c8f24ca15a91f4dd274ad1b4e932bf08b2751a57898a6a8d4dd395a94321 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c835 : CS (state 11 0x3c9acfa7fb2df0d18a4123ace) :=
chk 7 4 2 4 5 12 0x404bf16e80cbd212aa5a94e7acac14e99959ea15f8fa36cd5b83b98e6b3f5562375f2ad6a02eca99e9ad1af52d49da6a249c8ad276864e66e156a1ab47d0eacda282873d55b366a152459acbb06b50d3761a743ba6e7d7a94d4e43354e4dd0ca147cb3a5681a36ab5ac8c9a814b5b94e6b4ca342f9262345d61a75ea5683491a90add6b31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c836 : CS (state 11 0x3c9acfa7fb2df0d18a41238fd) :=
chk 6 4 2 4 5 8 0x227453d456a54276469392b3946c9194e8d92746e5633d3d27e3e1772350d1b10f18f2355cac9ec7d1b35 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c837 : CS (state 12 0x79359f4ff65be1a31482471f8ad) :=
chk 2 4 2 4 5 3 0x4a4eb45 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c838 : CS (state 13 0xf26b3e9fecb7c34629048e3f15935) :=
chk 6 4 2 4 5 13 0x48d2f24e91a729e857c8e862469997c3c919124845ca349555c6c85a421195794e8798e95a3eab2ee4644b34b5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c839 : CS (state 13 0xf26b3e9fecb7c34629048e3f15934) :=
chk 7 4 2 4 5 15 0x91ada246cd46a4ef5050e1f237acf4668b2bd53d918b783c842dcbb91a4f31176559392fa90d553a41eda2365dc8ccf9e85b94ef55749cd142656f0766ca47aa7a0b72ad234acbb8583ed552b2ee36999888d4ac4e51a3e85d3a906959769915657a3683942cd94a32266424ed3498a1e9099a3d52147d1b5585392a50c8d0725689a36919394ac9899ebb46bd652b5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c840 : CS (state 9 0xf26b3e9fecb7c3418e99) :=
chk 7 4 3 2 6 15 0xcd829ab0745423a94a43558a8a1aab152a68a99a9cc8e3e10b49dab214a5115051583ab44487d83a2a10285a8e462a71f2866a2fe4ea184868b1d112a1d3449e8b074b52329a43a431556c0425a43a16ad07bab4872ec4a6d28c952be10b56c04a3a6a4f2125aa6a2a87aa5aa94890a1669afca12a4355a64590b7bab63a04a6d234a12566b31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c841 : CS (state 10 0x1e4d67d3fd96f86831d30a7) :=
chk 7 4 3 2 6 13 0x11947d151260ad2a4f6379227328cac5091a2b4a14659a4ac8d130c5254a195a2a9ca4e5250149e47051ea8fa26918f5205054452a449228e9428a889bd51556aac97a8656890d25290ab5692a50a5319918a4c15192b4fd4560e455eab1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c842 : CS (state 11 0x3c9acfa7fb2df0d063a614cab) :=
chk 5 4 3 2 6 8 0x13b43d1d40444a072b12a4498b1318b230c5254eb31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c843 : CS (state 12 0x79359f4ff65be1a0c74c29954b7) :=
chk 6 4 3 2 6 9 0x55487a0e556333b0bb47529a5a1f1311d4451221e2a52e2694d0c80a528e8ad33687230411ac871e55b31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c844 : CS (state 13 0xf26b3e9fecb7c3418e98532a96c8b) :=
chk 7 4 3 2 6 11 0x27695a1e4064612a7ba18389ea83cee264553113e3da92518c83cc651143ab444a0ea1142a19fa253437a9214d52f8c9454549c8875694295a43612de1b5431991837c4d3b2928c9fa82c8c235726a95a8a9ea918f57ed060eb1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c845 : CS (state 13 0xf26b3e9fecb7c3418e98532a96c8a) :=
chk 7 4 3 2 6 14 0x90a629d8f245546bb09f1e4a24550ead17ea123a948d34b5433d5298a84853f052432983ac4969154c48991a6f5187d1153ea3495578af668831a644a7c8fa349b44c872467903dc0646818c595a26439bd5a15f1348d522e43fab4932264a5fa93a86f515a43a871f03ecb51f215726a90b23420e5a7d7aaaa1466f27d5a2272b7ec1c5686aa3f1533535a4c8d6341 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c846 : CS (state 10 0x1e4d67d3fd96f86831a0713) :=
chk 5 4 2 2 6 11 0x1566493216e30cad2dd5329152ab26454abb435ac749ea3afd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c847 : CS (state 12 0x79359f4ff65be1a0c681c4a62c5) :=
chk 5 4 2 2 6 8 0x95a1ea1a9c19e32c32ec576325492b2911b2ad4e4f923aea52c9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c848 : CS (state 13 0xf26b3e9fecb7c3418d03894c588fd) :=
chk 5 4 2 2 6 7 0x11f21e214f561abb29186558b72ac7d0b77aa3e755fc745b95b41 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c849 : CS (state 14 0x1e4d67d3fd96f86831a071298b11f935) :=
chk 4 4 2 2 6 8 0x132459524a42373a2fca946d329d61976f5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c850 : CS (state 14 0x1e4d67d3fd96f86831a071298b11f934) :=
chk 7 4 2 2 6 13 0x23687aa491d740b556d94a1d363695aba11661d9646c90992d49d93861cbd4b50cb72fd3d87d04a38c316f0b29ed6a0a7b290a736aba33c61a86ab12f5fa86b729d214e8a689d94a8ec3085a6a86b71eea7a8eab157a6a429e969a5a86a3a65522825393645a868fb247514e8fadc2dc9fbd97e85a868fa655a16f5d28e8ca2c23d531b0a0c7eae8d88bae8daf74856b1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c851 : CS (state 12 0x79359f4ff65be1a0c681c4a611f) :=
chk 6 4 2 2 6 11 0xa72d54f4e5190a4a32b14e54e4ccd44e455c654eabc74a4ca54120a2aaa2c644f6c3055aa522453532495c14b5539324e45acf45aaa63acf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c852 : CS (state 13 0xf26b3e9fecb7c3418d03894c23ccf) :=
chk 7 4 2 2 6 14 0x2730f08ead4b1264959ea929ac9c8ea732b12729cb73f67a3f69e95a6b2328e133434aed7290c9cf6ce9592ba7a6b2108f49d7e518b1459ee08f45a5253a7420495b59438ead449d2b254bab17a94311ea194e9d2529ca46957e8b5051964909c4875a8b561a7422e8647aa445a7a4690e41a84a3a55ab19 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c853 : CS (state 14 0x1e4d67d3fd96f86831a0712984799d23) :=
chk 6 4 2 2 6 13 0x30d355050b14da0ca424e7d20a4897694b154e2c50e415295bcf490a5e3f54e4384ea9e6b4f2ca4e53d82a1694cdc4f586589765b90e31450ca45095ab10ab50c754f190c54654f2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c854 : CS (state 14 0x1e4d67d3fd96f86831a0712984799d22) :=
chk 7 4 2 2 6 12 0x1ee7aa8853953054d4b593c3c2d4c32ae56a1a9e7ec6c41567a394e979272dd7312f6196e55a267a49d4727af71ee56d055195941a1c74a1aaa85a93290f747823656c52b450a254e15fb5dfc8b11d5e4b593d0d375b847d1c8708149d7e2051e5d85da3d0e0d2873dad5aa152908cf4728e5251e3ccdc4466e9cadd273dca714e358c57b9ed8719 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c855 : CS (state 11 0x3c9acfa7fb2df0d06340a6a9f) :=
chk 7 3 3 3 7 14 0x9199c85c04077559776791a5e82bd5374c442d1d2ecd647a628d84ac55318f92717657b560250a645d95e22aaf9b90e5092358a2c18a4aaee4649a36a725e103199bab64450514f0f958f556e36354f5284c59192b28c61deb1b13a9ebf6621566ac662a14262c8d314551d3564ec3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c856 : CS (state 12 0x79359f4ff65be1a0c6814d53c95) :=
chk 6 3 3 3 7 11 0x2d4a72449da324cb54415624c9568795e43c8c8fa32256f547c8ca3e95aee9e46d6acf2829d90e55a526785db55325acc42d68e5d94e4f64217687ad63315 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c857 : CS (state 13 0xf26b3e9fecb7c3418d029aa7928a9) :=
chk 7 3 3 3 7 15 0x8d2e4679625593d9391a19c8d8d9eeb50f695a462fcaf67962a714b518cf87976234b18a848b0c9329d8a4e91d4c4cf21ea590695b0caf11e14f6355d2d52d76879a661d3dab191435a831a8705053d0f2f156194320a9e9ee40ad59f011fa4e94ea788d91a6321efd415294ad8646d234ad5658bd4474554be7a3291a268654e835c8c20d21619768dcc5ea99 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c858 : CS (state 13 0xf26b3e9fecb7c3418d029aa7928a8) :=
chk 6 3 3 3 7 10 0x10f2ec69d548e9329d94f2751d6a986aac05370592ee469da1eaaa36f5051b557e355015a9425c93251d7731 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c859 : CS (state 12 0x79359f4ff65be1a0c6814d2569f) :=
chk 7 4 3 4 6 13 0x1270f69385d8f693a9dab4d11245a0c15a54a2cc544976939629317e3d48d314938b61ead893c14f53f90f56d1606ecd1e50519d5ec301fa7d41ac682538c3264908a0a0e168fd8c8b09e31d2d5e127413365f95e62b0e361fc8b5dc1ca081e586a78794d41e36354465874d938d546e3b312a27ea3285a3e3f4d526422cfa62d8c6a9328ea0aa75d9053f47eac6a8a9e1f23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c860 : CS (state 13 0xf26b3e9fecb7c3418d029a4ad3c95) :=
chk 7 4 3 4 6 13 0xad11fa9926a714e9eaacc9264355fa9390f7aa5331127829fa3d54e2c64357853907632366291f5793d93aa3416a84dd04398fe939ea82a9d93070f61927b0f8fe3387d44d4354529878356830757c8c52cf749c9146c7a87aa665a3d63371445236a96a94850d5eb529cafc3c53c6d4f3dc57e7a96c9e0acf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c861 : CS (state 15 0x3c9acfa7fb2df0d06340a692b4f25152cf) :=
chk 5 4 3 4 6 8 0x31c6cbb14f8d883ad57629e1e2d5ee27a96c064f0504da84932ee42589eed5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c862 : CS (state 15 0x3c9acfa7fb2df0d06340a692b4f25152ce) :=
chk 7 4 3 4 6 14 0x2150531420d1ea1a1ef514d6288dad63a29deb31037922c5a096a4154f07094d2c1987b879330553c8c8796a5da4e4c86321e50a4e8dc149892689bdd4e46447d1928c8c539070709e9957b543fa3a43d1b224a10ce0a4dca714e919eca11224c91a4590650a0b0720a8891a3aa255e14ea1943055fb0c0eeaf619325a84991eb5262997ba46ab20ea1a328f91eb1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c863 : CS (state 14 0x1e4d67d3fd96f86831a053495a7928a8) :=
chk 5 4 3 4 6 9 0x405071f4838fea14c46199e98850b54c320ecf4c6be9b3dc0cf4c697474ddab19 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c864 : CS (state 13 0xf26b3e9fecb7c3418d029a4aa631d) :=
chk 6 4 2 2 4 11 0xbaa46b546cd527a9ba8ebc96e99236a7aaccf53453d4b8d9a634dea46c56a66268b0a9bd63691a169f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c865 : CS (state 13 0xf26b3e9fecb7c3418d029a4aa631c) :=
chk 7 4 2 2 4 16 0x47e261b6366791b97a161769ca035f284a92545d94669a650f27e462d64e25a7ad748aad676d52368a9169681c6329d3241ee9b1bcc9288c2ad0c616e8b26e7667aa41774f9d94e61a7ca10a753cd2956ad9449c56c648091b43ebe53da613e5d95a718ca2c21ea39c632a913e93a85aa08d1c4a94ed0f28883c6d0f64a7d8b4d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c866 : CS (state 13 0xf26b3e9fecb7c3418d029a4aa611f) :=
chk 6 5 3 3 7 12 0xb769aa653c142a70b419462cf412d55e2bd0e538994b56e28c834fc1c266825596e16d3567a9912a57ad4a4d06763142dd5ea934e271504ca55aa82a5acf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c867 : CS (state 14 0x1e4d67d3fd96f86831a0534954c23d19) :=
chk 6 5 3 3 7 10 0x1154f52d19a534cfaa87b33d428793743d390cf53e7a9cc6c3d545bc93f235391b2a48327c9c93f2333d8608357a3687a2cad5556ad5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c868 : CS (state 15 0x3c9acfa7fb2df0d06340a692a9847a3113) :=
chk 7 5 3 3 7 13 0x8ed2d6f15a96a7214e994edaa64a6f6143c5055e4ad5cc508b554968aacb53d4c94951d3da0b5434d16b1568b72c4959c843953670b5a597b29723a785ad2e8224e8e8b5d93d5054918a96a55930709b26489578891f5a62a6b12ea69b252a2c2bb4750f3251715 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c869 : CS (state 16 0x79359f4ff65be1a0c6814d255308f4622501) :=
chk 7 5 3 3 7 12 0x12d2742472fa4a8a9da9f0520a7a8fa990d32edaa29b1b0f3232470724727455860faf528491a4e36a0ed51a68795e8da4649deaad4c9394f4c4a4e9ca7b2353a7c829aa0c33fd3e5a97a7a2cec9354454d6b79d8bcd84850c3266723367a1867f96d7e46354b7115b38b7a7c8da68b19e9ea46a2a169382ed6f4f5565f1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c870 : CS (state 17 0xf26b3e9fecb7c3418d029a4aa611e8c44a0107) :=
chk 7 5 3 3 7 12 0x12716e4be82a7ab44ab2450aaa62aec2ec9d7a94252c4b6f2bbaf826a829506acf682509869f938b7505a629d412dd2930c13b3dcab258b232caa3aaaa698612aa79864fc16729e8619a74f94822d730535682324a924d412dcc327a9f62c6c24f15a498a5054951d2d132d53352a29e872653f0b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c871 : CS (state 17 0xf26b3e9fecb7c3418d029a4aa611e8c44a0106) :=
chk 6 5 3 3 7 11 0x16e6197653c151d23a21eb12529eaa6be4f443a534f505a693855e3a3ca536734e6e17693a6e9f62c8c08d2653f57a0854d5e5248e3b151169daaacf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c872 : CS (state 9 0xf26b3e9feca83b4e2f1b) :=
chk 5 3 3 2 4 10 0x13920aa6a82b92fcad08ad86669695a9cde45da72a112119249cb6c294b142b4bf5065a2fe2b31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c873 : CS (state 10 0x1e4d67d3fd950769c5e348b) :=
chk 7 3 3 2 4 13 0x4cc1f6329892250d1c4cd314552abb14d515ab0112d5be928087ea5a6b918356934b2566625a99b54fd89899a822fe9ad545662ad17a0ad20e964a9f4a14c62ab9046cb5412548528e28c9321c8d2c6729f94999a82429f57305 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c874 : CS (state 10 0x1e4d67d3fd950769c5e348a) :=
chk 7 3 3 2 4 12 0x2951522aa6a8226ea55b89bb551557926ad1263f96f1459ba5aa0d8d5e43b1424d5a3554180afc1415ba360a4ce2a5092a2661c6269714a4a91a8724d8a106951c57214aa0846d2d0721107132c49524d5a22699a62d52b57ebb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c875 : CS (state 9 0xf26b3e9feca83b4e2cd1) :=
chk 7 3 2 2 5 14 0x9c9776d2da4a85fb0d3b2914b2fcbb46e622453920cbb94d3452c7d4bcc524220e8ea5a681452990a264aa82a512f44d6e99568852644b875579334715e45c0442d5e4bab4b492abb5ec544c6464be2a25e9bc6420cd647aaa4aa3f3913b315e85b9064a93b317c820cd647ade8223291d953122697d055afd11a4897627e89a4694b155e29a4788f4c9228fa356e0bb46e4294abd7a22699a0d4b05 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c876 : CS (state 10 0x1e4d67d3fd950769c59a0f9) :=
chk 5 2 2 1 4 10 0xd528e9d12abd29a888fd08722691a6d522427d57cf59294827f134cd234b91ec321d76c5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c877 : CS (state 12 0x79359f4ff6541da716683e17ac5) :=
chk 6 5 2 4 7 8 0x25c8f0754d9768714a1bd5a21c9323d764f531222ad406a64fc10eb996c85293accc4fd224d89726d5323e0223d76c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c878 : CS (state 13 0xf26b3e9feca83b4e2cd07c2f588b9) :=
chk 6 5 2 4 7 12 0x15308f61965998ec1f4c3968c59d4ad8ac2c23d3f378ea08f82a2690a7e529063ace5869b12a4462a2146782a4651c5692a80c553d10b4d9892d31315414a78f24aa0a9781699cfd1e8b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c879 : CS (state 13 0xf26b3e9feca83b4e2cd07c2f588b8) :=
chk 7 5 2 4 7 17 0x1f64347245538cb0d3308b1d6669515361847dee6630cbdccd17011234b91e23d168d896a948d5b90b0fa98a2c98a2a96a3e418833e92297116a28fa1f4752428b5153f37a6c1f555969dc3e8b248a62932fc22d22498eeb71163ea7246c6f4a5119fa3e6629e1ac927d0c65ba44931aa8b2622dd064991ea512691a6d32ad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c880 : CS (state 13 0xf26b3e9feca83b4e2cd07c2f18ec5) :=
chk 5 5 2 4 7 8 0x950f69715a9b09097c4a4d71326d5aa51419085053390ab6c68d14a93 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c881 : CS (state 14 0x1e4d67d3fd950769c59a0f85e31d88bf) :=
chk 4 5 2 4 7 8 0x12a4cab44b666a10a0ab4ea4ca52829fab1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c882 : CS (state 14 0x1e4d67d3fd950769c59a0f85e31d88be) :=
chk 7 5 2 4 7 16 0xa0a53134854ac347caf12d6a89cb0e5245a848a922484a37a8aa96246922519ac2f9ec830a5244d63d8a9bd54b5190733378a53252f44c3aabca32c4fa1dc269332f92a89a94b71493d642419338aa264aa3457ceab144499a4698ca51652c0fb2f6492952ccc3a8fa6a9ed364852d3f48312a2ba6d32ad115529628889b1331fc93459f51f828a7a3e4ace5fab9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c883 : CS (state 13 0xf26b3e9feca83b4e2cd07c2f18d21) :=
chk 7 5 2 4 7 13 0xa914a548991268b2a542bb2dc458891475556596a7b331ab414a87aa2c6a932831aa29b3382c053abf28e4aa822dc9514a61a025d9f44ac7e0a47c8fd05eab90af26cbf4c8a526cc91ac3aa533317e994a8fa1633353cb926499a9a94932bf09e5f8ee418588ec4a5628352972b745ab4404bb6190e2ed4a2b69728c876493d295290a354b252ac5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c884 : CS (state 13 0xf26b3e9feca83b4e2cd07c2f18d20) :=
chk 6 5 2 4 7 9 0xc308b5b94a98ae49482926e82262a0a7ac93e8c951cbb26d86c50faa103ea5caf649264596e1f4bb2dd32ad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c885 : CS (state 10 0x1e4d67d3fd95076930e3723) :=
chk 5 4 3 3 5 11 0x4069a2de92b0c845c97a7ace49cd0d411fb312424d9212f5435c85cc858b2d2323157b3d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c886 : CS (state 11 0x3c9acfa7fb2a0ed261c6e44bf) :=
chk 7 4 3 3 5 14 0x39d24c92434726c999f2a18f9346629e898a7a3b5ed4c98823a45014c440663535e89e93250a6301909f28b2ae56d214f451916bd9984dc84f9968484b95b4f95269aa0d5e6214d5b93a7ca8a824a54182a5a26ca9314b509d2d4b934a5b412ab49afa860549a5162324e8e2629ea5a73939534b49e9fa96d1d2757cac22eb6a1a8290a563d4a13156d94949116b9284c5968a322e6317 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c887 : CS (state 11 0x3c9acfa7fb2a0ed261c6e44be) :=
chk 7 4 3 3 5 13 0x330e67720a68a2c4997210548a028b314a13badc94a7296842b448b8285caf62658a3c3e51e5b91633a6c22cb78b9f2a4a8ca715257946142cda7c2c49f3395e51a9c8f7a89f20a4fa2ca32c48f18b4ad1e06945d3662bd5c8cd455210735388b4fc1490abda26f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c888 : CS (state 11 0x3c9acfa7fb2a0ed261c697723) :=
chk 6 3 3 3 5 10 0x13d4144f88d4f5522bf214d9314ac9f53bd4179a2ce5317e8b2a9b29505ea284994a55182b4429aa17a96a1527b3f53d82ae4157b09ad3e4ad6f538409ad5e27d2e14e96cacf63e4794ad36c5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c889 : CS (state 12 0x79359f4ff6541da4c38d2ee4533) :=
chk 6 3 3 3 5 12 0x314d14452b2e4bd31c0c58a7e98ea723c50ac42e5052847d6397a7ca6c8299a5e8a8b1c899629eaa5217a898c4d210a963c15153f4bd688b54450529458bf57283 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c890 : CS (state 12 0x79359f4ff6541da4c38d2ee4532) :=
chk 7 3 3 3 5 13 0x13124250857b45064d962479733f4bc515494565296abea0a7a234d1136c52e53d08f5c98a5ecb46aa7b319f92928b1722c5eaaa6296d4f6633fa385bb44c526cc797c4c56d2e4e6be243454f4469faa7042d9b29505ea08d54c860a7eb441c642416227eae490a52485294b921afb16c6142c727ca6aa44b94e12e53ded7a5493ec5141535ea5e9214a60ad125a90a2262ae67f2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c891 : CS (state 12 0x79359f4ff6541da4c38d2e936a3) :=
chk 5 6 2 3 4 10 0x96c04808ce8b085c851580a7242c672732154e66bd03ea42f53f48d2f52e1fa82ae646c7266f9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c892 : CS (state 12 0x79359f4ff6541da4c38d2e936a2) :=
chk 7 6 2 3 4 13 0xd297a633f1c45352dbd9211ea6a9a43ed152d999fb2b243012562437d1d53aa989cae4911d67ebd0a65fbe47e93e142999097a082a76a69ec84bd80895a9aa9a430525691bf5155c8556da97c85ea153134452126690c151524216d95c853ef59fa2c1ea5edb6668588d1d4bd1724c97a46a0e264b47a9733313341abf2b828a4a5690bd448ae4bd9782852182ae646c7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c893 : CS (state 13 0xf26b3e9feca83b49871a5d26916bf) :=
chk 6 4 3 3 6 11 0x45c95a5e264a390c2c6693aa98b93450144d295e8aac4d3d4b65620a8aae4a3bd5314062e22a2f4cab98889919a6ac2c80ade4333 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c894 : CS (state 14 0x1e4d67d3fd95076930e34ba4d22d7cb9) :=
chk 7 4 3 3 6 13 0x4848aa5e90d053d3f47ea429ea2abd0798ac44428d24ac80ccc4ad33a19a4834b98e126419c53e5bc148c9054550a284591f4917e96eb11155e9113c88aaf56216e6897a7e8df3382a3c44e6648616a3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c895 : CS (state 14 0x1e4d67d3fd95076930e34ba4d22d7cb8) :=
chk 7 4 3 3 6 11 0x85a264b91341a0ac710219b852c93fb8a031722682946a948494891ade428c866a27294c42a48328653217a8715e8a150d310999c97b13465fa2672b48c4cc83549335bc860a1ea486174d10afd10647af62ad1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c896 : CS (state 13 0xf26b3e9feca83b49871a5d26914a3) :=
chk 5 4 3 3 6 9 0x4fafd2313e5ea520b29f5f92d5c943211274dd2962be42a20dd2572c7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c897 : CS (state 14 0x1e4d67d3fd95076930e34ba4d22944c7) :=
chk 7 4 3 3 6 13 0x115998d75b27ca684f92e41aa5278299a2a5fb2b064a72809ee66918cd2954324ea1c0555090a728d3f6f2aabd53195a9c99890a52cd22efd2bf2d95a8495a024f86f3f499455a30b10a545fa41475454f53d8f545616b9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c898 : CS (state 15 0x3c9acfa7fb2a0ed261c69749a452898caf) :=
chk 7 4 3 3 6 17 0x4fc86314a7121515aa275ea3243b9eb397e84f27e7a6b91d6c484d63d543539452b6b69454a66e29d6d2f5239ea832122e91a832d6292d13d62933215f89d242c550d391239cbf5a206f44ca74de7aa0a8ea8a52c50a990a848320a94b467e053b167b4d5051193cac4a41ce569f8ee1d4bd4f9226b23d8a25339132fd4544cc85a20a4d354193cad7f0b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c899 : CS (state 15 0x3c9acfa7fb2a0ed261c69749a452898cae) :=
chk 7 4 3 3 6 14 0x90a6e9e89ca9c9f919233dd6c828ad97f4d18b3d516427ea5b2b18b0b0a929d8a484fd689624f4fd4b54d5c8d13f4a92f45f98ab08b5314f589a7a58d16662b6a2a7b212e52d9387ad44c51026aa848329c19d2d959fabf0a53f4cd0c64698ab5a568599b4414d95d158a5fa5af93d854cac0e3275b501908f27c99a89b144f880cad214192b93afc4ad215eae61697 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c900 : CS (state 11 0x3c9acfa7fb2a0ed26131e16d1) :=
chk 4 4 3 4 6 7 0x9948c8d252528a58a9327e97e93 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c901 : CS (state 11 0x3c9acfa7fb2a0ed26131e16d0) :=
chk 7 4 3 4 6 14 0x14b17651a264bd214c50115b89a5d16404de91ab41bd4d4a5015296ec506f649164989f58afc3165a8aae4398bd18a5ca5ca65f8116bd5155a4a4b72f58b2d2269493e5caa6f514d96c54568795e8fa45afd462e2cdc54791f41cd5a6a96e8b1ea628b71ed5a25a46a2d7a4fd2c6aafc96c8d3626ca90fac525a8aae4bf07d5faf5273304aaf6628091348cbf24689a6d5a99 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c902 : CS (state 12 0x79359f4ff6541da4c263c297723) :=
chk 5 4 3 4 6 10 0x41448545505aa2365a7eab4a2a0a4ab447e9334860aa0ae48ba5699a8294a0a90a5ac5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c903 : CS (state 13 0xf26b3e9feca83b4984c7852ee4513) :=
chk 6 4 3 4 6 15 0x8325c9b294d59d9f41ad2e5f931284bd41c5cd127e252f5c1a96a722ea30ad34676990ad355ea4ca2c8287f52c8356e2e4d9323d5054a5a234516b708d5b94a4c88b265aa4c52f7e97a93 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c904 : CS (state 13 0xf26b3e9feca83b4984c7852ee4512) :=
chk 7 4 3 4 6 13 0xbca3efd13ec54444fa344d911a89fa444a93f4f65459e83172889fa20cbf8b9a2931217a9724c97a47d2b0bd96c855a45cd14c466ae482a229ba88f508f2d29c6aa425897a83548cd4548faaa8a95b5564226e5ead5b8332247d1ac8a99a5c91a9898c909e4298fa3dcb49312d8b9268aa225b47d1ce434b628f533431a564aa42969214db54932c57f33 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c905 : CS (state 11 0x3c9acfa7fb2a0ed26131e14ba) :=
chk 7 4 3 4 6 13 0x1314cc9315a64cec8c9fa0de8a8c6ad469265ba2c7ea5a46856a5c4e55a33a523ac854a455334b52317e418ae919c57a1f4fd2d691cb48aa0a7ea5a636493f09720d23569fa829ea8b5b87d25633a9d260c94b66250a42bf48c91ab5329b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c906 : CS (state 9 0xf26b3e9feca83b4984c6) :=
chk 7 4 3 4 6 12 0xf599a2c732bc4691685890ccd362164c4f5336672110649cac54942989268cc5d7e20c71152b5854c166691cac2360a5291158c5d7225290a66991335ec544a97efd0a691aa9544fd998a995c15a2bb17a8b882826d2b335e9f224298d4d2d8bc6c4aa425ac2d7e2edeaa3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c907 : CS (state 9 0xf26b3e9feca833455af7) :=
chk 0 4 2 4 5 0 0x0 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c908 : CS (state 10 0x1e4d67d3fd950668ab5ecd3) :=
chk 7 4 2 4 5 13 0x12f23d7a6392f4754a4fc648aa829493d145454c7358f64f9372f15335a963b1f115a5a5e07d5e87d5292719458954744aa953737046d148509920d5f155b862d953d474a2a62978fa8dc557a46c1429897d4f47c9b12e57cde7215f218dc754b13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c909 : CS (state 10 0x1e4d67d3fd950668ab5ecd2) :=
chk 7 4 2 4 5 9 0x11d55c8d0b11d52846aad4f191034e5237e848d9aab26e3a8ac7c7e83ab363a90847686ab42d4b2b12f8a9154c9397c91a1370b515218e8fd136a2c74438c315558508a290a1642c998ea6c5b44688b236870b8e9698aaad4b13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c910 : CS (state 10 0x1e4d67d3fd950668ab1facf) :=
chk 6 4 3 2 6 11 0x1314e5170a7a59769e97f351721f57f1d0a75e90e5fa7a4ac642acaf4553d12a9e97ebb7c8244f94a93aab2468da66bb9a84ea46ab2bcbb8ec7c8da4611eab2bc9716f235d9368ec1457a3f37 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c911 : CS (state 12 0x79359f4ff65419a2ac7eb398719) :=
chk 6 4 3 2 6 10 0x5343349fc4cea97054a368b234c495a3a898a7918cd04522e56a1afc1a69e9b13b134b91b48d134c62abd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c912 : CS (state 13 0xf26b3e9feca8334558fd6730e3113) :=
chk 6 4 3 2 6 12 0x4bd232ed2b5049e9762dd4729c97999059797b1530a1eb3f3e523a88275eb23456831d15d5f5435b53209729e469f932f5247458e8855147d7c88525c53a87455ece42edf25ea8e9ca3b31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c913 : CS (state 13 0xf26b3e9feca8334558fd6730e3112) :=
chk 7 4 3 2 6 12 0x117559724b91d4e53691d0c53e2e8a9358d853e9a4ecbe3aa71314e91b4bc41a1e8d90f53cc532bf06e5398e45c8ba373518e49ca1aac759a48c9712ea387aa35552e6a31d9791b28e87a162629d9392f3545c7c93552e623dc757e4c5272722748d334bf1f24ba7c2ad4f239ac3e7a4cd3d11d53a1e9e9ed1721e8ea5c29cbb22caf9ec8e0b2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c914 : CS (state 12 0x79359f4ff65419a2ac7eb3984d3) :=
chk 7 4 3 2 6 16 0x10e52e6e26285244975f9234a86b26c91a169d922af2ec26e2a26e464ba7e3e13a4392a48932af4c4bb89af44ca3a0854faf63208535a644390aa18993913e46c753d13f058fadc4ce2e63ace9f91d508955051d98947629395145262b0522a03da56c323224b923e0a4b88d9e93b3513d4acc49889cc8d3146a6a4ec763eab (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c915 : CS (state 12 0x79359f4ff65419a2ac7eb3984d2) :=
chk 7 4 3 2 6 11 0x12326c8e882c3d172631d95a3242cf9455318f84c54f35315051393b94ea1c7d19918a0a73234ac33a733111a7aa631d89aac59d3926426c9346a8487a0ac51769ca3b318985d93f3145497a631d4163eb7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c916 : CS (state 11 0x3c9acfa7fb2a0cd1563f23713) :=
chk 6 4 3 2 5 9 0x505293d49f94a27f2f4a54161c1429d36988f956d5f1ea52a844dcc56e142b726d3169c745e96e4285eadda715 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c917 : CS (state 12 0x79359f4ff65419a2ac7e46e251f) :=
chk 5 4 3 2 5 10 0x1779eaacbb54e0a4e9532ae2acf20a136bd2fe6a2f4b99e83893647af62ad3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c918 : CS (state 13 0xf26b3e9feca8334558fc8dc4a3d2b) :=
chk 7 4 3 2 5 13 0x66a5e670f56687182c5c4059a82c9c42a9a5098a5e9f229452a34f526a7aa6485668469c4a114349d9a9919aa1a1e8582a9c9aa329397a0cf4945d2729d3d628c50ce7b82afc42a6cf70a714ec326c235566193622eab26cb68f8281c67b05555352f49d2949a94a9926e3acf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c919 : CS (state 14 0x1e4d67d3fd950668ab1f91b8947a5543) :=
chk 6 4 3 2 5 10 0xb525557011053d56e22d017b93126ab8cf4bd2527ca3acd08bcd5ea93c151e07b66cfd354548ea929ca7a8ac054ec31154f53561a624a5314d632bf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c920 : CS (state 14 0x1e4d67d3fd950668ab1f91b8947a5542) :=
chk 7 4 3 2 5 14 0x12f1178791e1d9764fe2c46a7e2367a2158b5b61a9c2ac9fa4a6a8e88eb0e2abf0ab1ac8b2ec4f63a82847c15867ba6c5eb4e9e1134d4f4952144ea6469c744298645af4cf5fc042723cb0d4e21e5da6453c74955fcc4187296294d04beb7534c57e53af4a58a813f95538c334cf747d6e6b19 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c921 : CS (state 12 0x79359f4ff65419a2ac7e4696f39) :=
chk 7 4 2 3 5 16 0xb3aba8fc848594325e2623e89a87039eca49bd349b94e8fa861a7234fe2653c4d9322e245a583d642ab1ac4692e9b12e469568b6388f9724590667698ab244978bc4c8ca3e89cbd4b1d0834c4d64799ebd06163a94a7b1346444e52f523d861ad5523cc75d83b934f5558f92ee3ecd094c85eab5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c922 : CS (state 13 0xf26b3e9feca8334558fc8d2de714d) :=
chk 7 4 2 3 5 11 0x27def5b1198ea029b4dc8ea4690a2a26d8b3317e94a628e937474cd2fe3217f1d80c2c5aa16203236397e99aac8ea322ab294753124eaa83131e3b19a1a6f0323aaa88f809154c4bd5fa0ad316a23a8ac8d334154ebb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c923 : CS (state 14 0x1e4d67d3fd950668ab1f91a5bce29943) :=
chk 7 4 2 3 5 12 0x1294f531454c348c2153d66a2a5ec651f22a7c97a1fe0a55c4ca0846b0e7a8597b010b5389ea4585fbd49917e3cc7e0685822e264799a578579171323d4a53d2c4592e25d4a9b6181324f1745592e6b89a948303ba954589b358f1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c924 : CS (state 14 0x1e4d67d3fd950668ab1f91a5bce29942) :=
chk 6 4 2 3 5 12 0x11548d2942d1947c9e8c36697b552330f13622d869ec4c2f4cd8f8c54a4b52f4cd43e2653aec1870566a7a5ec041ea99295374da968ca621329b44d8e4dca52fda60d71f44d7b1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c925 : CS (state 11 0x3c9acfa7fb2a0cd1563f234b6) :=
chk 7 4 2 3 5 15 0x4fa1e14f239a923a19154d61622b4f50d0f117231eb0b808a714e9b92f1d1294c54f0f48443e6f0b9585061e95c149eca44fe87154e53114b1d22b0b89b0c1014d94ec30a724cb643a2b1342d1f528476f2958fac32fd1f66b1c2b6bf1474e69a9ea3b3761822a9f2453685af63e23a82b0cbd89b4c1ee2647829cd74f20b2b4c51323e98b4d7a30d9abb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c926 : CS (state 10 0x1e4d67d3fd950668405a71b) :=
chk 6 3 2 3 7 11 0x13ead22a91ccc4c57e93b0c4548a9369930d7e51d3326e3f5309f30ccf266ae1134d33c4a97b311574f97ab75f931898b751e3f21082a7a87ab84f50e5bccc5bd06273f11d3554198a9f17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c927 : CS (state 11 0x3c9acfa7fb2a0cd080b4e3539) :=
chk 6 3 2 3 7 9 0x27490a9a9aa848c90589a828ba6e8f85ea2f1347d215bae42654d6a82ed32a6b56425362e5352d47d7aad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c928 : CS (state 13 0xf26b3e9feca8334202d38d4e1ab17) :=
chk 5 3 2 3 7 11 0x17aa36790e4dd165d8cf45442ad6abcc6765ae66bf0b727d769d9431f14598a7f13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c929 : CS (state 14 0x1e4d67d3fd950668405a71a9c3562d13) :=
chk 6 3 2 3 7 9 0x2ecaf15a5b85fcc6d68b045ab6d64d8872dd575266229ead918ad9faf48a89913643d5e629fa46c7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c930 : CS (state 14 0x1e4d67d3fd950668405a71a9c3562d12) :=
chk 7 3 2 3 7 14 0x53666a2afc2b6661315eab66e4ec4c98a5095b334c57f1508b0e29931c81284ada6a8b0b2ae47856d8e50843171a69774f90ccd355f84fa429aafc22e42ad9bc745694217b372ecfa0a12249da5cdd871917a2c298ccc9ea3b6b5057f2709f2553d568bd2bc9f4fe6f232662ba994ce422366a4d57a2ba9912363d042dd49a0a629191d5ea429acceaf1f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c931 : CS (state 12 0x79359f4ff65419a10169c6a70d4) :=
chk 3 3 2 3 7 5 0x5ecf4455315ea2ebf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c932 : CS (state 10 0x1e4d67d3fd950668405a4cf) :=
chk 7 3 2 3 5 15 0x47ca7057cac8f618485233dd4ac34d8509365dcac5196b0b5f887a963344c9226b1ed5f2b53b54919725f91753adc1861ac8b519362b6b749e63535f851d3d4e29ca3a182fd4fa9a8cbb8f9315e41312549ba9a8c54a624db0d7e146a15551d055c76bf3153d3d1f90a7e14fa1aac5f8a95396b2a64ec39591512198a7e273054754d4c6862ac9595a9c8a86ad349598afe2f1b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c933 : CS (state 12 0x79359f4ff65419a1016933986b7) :=
chk 6 3 2 3 6 10 0x5344ca0a9d2945f94e8d8bb1e5369f0b52649d5f89d235728b14e1778d5862699828d1a4e99aa756c11e7322eb6bf8dc5c1ac9b5299ac7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c934 : CS (state 13 0xf26b3e9feca8334202d26730d6d1b) :=
chk 7 3 2 3 6 11 0x9b24652a2aa7053a6e2abf08b8aa3c6289b4f4af8994d3145498a5ecc57e26c4ccbd394f45ecc51353c845791e3d53d5c8a562862d357e4148f2647f14a82932bd2a54e172a529d3193cac4e5312a4455025ea3a66d0c98cad4e0cd4ce9aadc7493c5453ce531479154c57f17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c935 : CS (state 14 0x1e4d67d3fd950668405a4ce61ada348f) :=
chk 6 3 2 3 6 11 0x1b65731045c3d272ee56d528c6ac541316a9732b8e80a2976acae1e17f0b50d2b9392b898d58aaf49a8971e4af15e3f9ac43c97455315f8fe8b22628d0f62aedab17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c936 : CS (state 15 0x3c9acfa7fb2a0cd080b499cc35b4691c99) :=
chk 7 3 2 3 6 13 0x9f20c9092f4fa6c1366d6393e5ea425094f4c65e0fea1a4ebd2469f0a52ee462864289a4f2f0bbb195f153584ecd52709b8eb1cf210290b548d0ce1f43ec153550e464ba2abd1029d51a9c4c57a2866a27e4e8b96b1ec9b95a262f6162b7352a4bd17a4e8bd93a5b0b44ca5cae5ebf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c937 : CS (state 16 0x79359f4ff65419a1016933986b68d23930d5) :=
chk 7 3 2 3 6 19 0x2ea4246a9435a1627c1ed5e939de565188aabe26c51133588aa628d2757a4f8a5454898b851225464bd214cc57c4d761234150f4c51a44922bb0a528632c750c98c9c31d4a46abc66a5c57a765618cf6a7095c752144c3ea9d4a48844e467b92b4ba9d155e88ea33513dc794f89f484bb45a6c26c9ea6a9ba2e4221f314557a8b931285172247b89898c3c9b25cb5c9caf1ee56534204914baf616bf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c938 : CS (state 16 0x79359f4ff65419a1016933986b68d23930d4) :=
chk 6 3 2 3 6 10 0x54c632690b5ea5c249eac72868a8c72f49d91a9c8ea2a534bd85afc18b2d4cd7b1307f5c8bd27450d8ef54d8810546965dc8e0a40af54f39 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c939 : CS (state 13 0xf26b3e9feca8334202d2673098eb7) :=
chk 6 5 3 2 5 9 0x2ed0b50c4fe5f13027e77a1aad5a2f4f553c85a26ad4da2c5d89caecab4c4a1c76271711326d852264dd163a21e2a99 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c940 : CS (state 14 0x1e4d67d3fd950668405a4ce6131d6cab) :=
chk 6 5 3 2 5 13 0x10ba0a264d97a4c844dea9fa2ea545489a468acb4bd079a589fa2c7f47e160ee7f89936939471d26686ad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c941 : CS (state 15 0x3c9acfa7fb2a0cd080b499cc263ad9550b) :=
chk 6 5 3 2 5 9 0x874ad3689ab49aafc4ad3621c8eaf6265fccc47dea66825f4956a6e9a64d0428daa44c96a3a4754189a6d5a99 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c942 : CS (state 16 0x79359f4ff65419a1016933984c75b2aa1513) :=
chk 7 5 3 2 5 11 0xb4a6291d244157aa0ce42332f53852b154618c751b4a521c4ad7498a7299a46bd4db545d93622c9ca5ebb2e243a6d4a262d54bd2d475395e8a9141a194397897cc63a9b64ab4355154d898af5462f4d54b57e0618aa5a8ea6d5a99 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c943 : CS (state 16 0x79359f4ff65419a1016933984c75b2aa1512) :=
chk 7 5 3 2 5 14 0xa9c7495454bf14e21c912549724c7920d8a29e4c63f534d862a9c98912730f68324c1cd4ea52644cea69b95831551829191ed9aa791b5425e324592a048cbd8aa70c69b528d54bd234386aa5e30a6d3229e8fa56d529a96a3f2f2671d5eab48f89ca9c539323e90ea7a6e46a3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c944 : CS (state 12 0x79359f4ff65419a1016933984c6) :=
chk 4 5 3 2 5 7 0x266519ee9a4ed4d113534aca9a826ac5e631b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c945 : CS (state 11 0x3c9acfa7fb2a0cd080315a71f) :=
chk 7 3 2 2 5 13 0x4c557103bea0a63cbc89ac291a7624237b54c997d0418f712f6c24d4ad5854112e4dc84c797ccc25c9b4c66694bf4ab20aaba8254c774c6671b020c774f9f4a0c849ecd4c799c445f86a9fa835da964455717 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c946 : CS (state 13 0xf26b3e9feca8334200c569c7a2717) :=
chk 5 3 2 2 5 9 0x7ed1c8c9fa5faec28c7f44aad2928a9fc445d956ad17731 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c947 : CS (state 13 0xf26b3e9feca8334200c569c7a2716) :=
chk 7 3 2 2 5 16 0x3f51b51c0c7337ea5e8da8e2fc20c87b394655bf6625162294a7af92e28ca7a4c68e97931172bd7e92f4cd2d5062228e4da7aa7a1e373f05792ac91fd47020d0f3fabaecbf6a93d12e9ba8e5fb0c9eadaad97f3388c840c67d6492f1214ba63335eab49784bcbd3112f294dc9ba6294d1d87031316a94a26290a5ad541a8e28246a526b26d5a55a22c7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c948 : CS (state 12 0x79359f4ff65419a10062b4e3d12) :=
chk 6 3 2 2 5 11 0x14656c845fc548ac8c4d5035fc6c4dc479768daf483a68a6ced2f255310d65da6d376a8bb27c223478594b938bd4d636bf05ea0747858d64dcdd8617698afe2f19 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c949 : CS (state 12 0x79359f4ff65419a10062b498f13) :=
chk 7 3 3 4 5 14 0x2945e8a76acbc131439ac975292d5e94efd0c63f90e5e86729cbd7e8a9d053317695a0a8d29daa9b27682a469680ad7699a0c9b43818cc4f74544bcfb4f09121d715dc8d7a2ec5b17633bf42255a25d226b06319cfa9b52a8c20a95a62909f5aa998d528d4e4ae2e9314e8ca2a9fa62969234b4a31f295c5c91a9dfaab13656a425fc7ea5298aec9124e2eb725299a0a95a7e96929486ab11 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c950 : CS (state 12 0x79359f4ff65419a10062b498f12) :=
chk 7 3 3 4 5 17 0x53c8aa629aa5a4565e88c7c5fa52a18a7a63172869a9463da9e322ac9b14f3505593ea77ea6b318fc0cb887928d032ad4ea184d6c682a5a29d317e882a9e5ebb2ae3f230529f6668fa330b0934154e26daa06753936a55045f936418309cd174cd3f43d0548d4ed514e355358ca832f5da1623e8c94e7b294bd1aa5ea5a94a6d5a4b43d93e27e2ea0a0afd5593545d2d47e232b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c951 : CS (state 14 0x1e4d67d3fd9506684018ad26330e2717) :=
chk 5 4 3 3 5 9 0x232a1b551128305232fd057a0c8fa58b725c8f5dcb531049c451f2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c952 : CS (state 15 0x3c9acfa7fb2a0cd080315a4c661c4e2cbd) :=
chk 6 4 3 3 5 13 0x91c6447cc52d1575784e92249a57472b93648d2f4c5334acbb53b544b5232172f4b94ea315e2bd294ad33418a725c8f4b5760cd231105b24cf92951553c6cf7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c953 : CS (state 15 0x3c9acfa7fb2a0cd080315a4c661c4e2cbc) :=
chk 7 4 3 3 5 16 0x4ad334bc15188ae33f9e9b52111152ca5310968d4a320695b24a77ea5e0c63a8f6af28c4acc651a9daa4dc4ea9c0be5d48c834b8a09a4931ed2353bf4a382881a571b949214f52d0975467b3f0aba8a5b2b88aa455c5b67b1190a561465794e47936d53f44dc3d1b12e4daec98caebe3f44f64295c45560a9a5d4726dfb313aa52f9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c954 : CS (state 15 0x3c9acfa7fb2a0cd080315a4c661c4a332b) :=
chk 6 4 3 3 5 12 0x9f22b352f2a426cbb9797ebd25e6697f2913127c891ed7e2b693a6e539376b90853a965f92e9fa1e9bd365ed525225c7b5fa5a25d2d66c445c8a4d36b62964f97a8f112bfa38cd2fd4f1b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c955 : CS (state 15 0x3c9acfa7fb2a0cd080315a4c661c4a332a) :=
chk 7 4 3 3 5 12 0xa307ba5e6a1372f2fdaa1227751af428e5e4dc5ecd6229f13e5bc8414e448f66a97f354c69e08f29cb7a594f4dc444fa8ed59bc0c52d4e58cd53f52f28d3e25c5b9aa51a9d7723053b564226c4f91ea75e95523e7e0a5a4af6520f75397ebd1aa5ec8453cd6b653e871b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c956 : CS (state 14 0x1e4d67d3fd9506684018ad26330e2518) :=
chk 7 4 3 3 5 15 0x40a9c91c0d154b48ba1e4853d040adca353c5d0f91891c860648e16d52069a882a7e428a8b787cbc48d338bbf42054e3d8ee29c9f2985485dc8d3ea7242bfadc6c5fa529a88dafd0528d534319a8794e8b84f60a98c3c43ca9276ba96a7b2145daa23c9f25a94a631711e40cf266a62a726e372b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c957 : CS (state 12 0x79359f4ff65419a10062b498cc2) :=
chk 6 4 3 3 5 13 0x4c62f0346c7b485192f51f3e44852d45d925b97b132069990b4d5118784ee26d54154d95a6c4c4f945e3644e22ab (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c958 : CS (state 12 0x79359f4ff65419a100622e62711) :=
chk 7 4 3 4 5 12 0x4852b45c23ebaa08fa8b88515229ebdaabf52d2aa959530523aaaad58616ac3255773f1034b8a0a3a9b90f3f485168b8a920d2d484ab25b1741447af58621ca75da942ab4ba1a0a25e61cb5054745bebaa78852958653d54aad0e7ec7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c959 : CS (state 14 0x1e4d67d3fd95066840188b989c417b15) :=
chk 5 4 3 4 5 9 0x2b435bf51653a6c22d055251da7a8c14799d26ca8e88ed765ed312f48d317eb0c999871b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c960 : CS (state 14 0x1e4d67d3fd95066840188b989c417b14) :=
chk 7 4 3 4 5 14 0xa55c52312f186bcc8d33b2ce4b8a564ccc302ccccc7aaa7261d967e5c52b526472d063a8cb79c95b310c79c863d0c8fb2836b1cbf1855196e7e85156a94b2aea859888510aa72dcc72b531047429464895a9724246cb74295aa5aac74b89864c53954422d6e90a56973350a4acf4a489ca144d91641adca34b841a365196f394754b05 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c961 : CS (state 14 0x1e4d67d3fd95066840188b989c417905) :=
chk 7 4 3 4 5 10 0x45c0c2c4a32de728ea83172727e8972fd3711a52adc459394bcfd9f949529de0646c4f63a96adc1f61e5b915a4bf552c3052ce52347da64b442aaac30674a94f4ad2d47e92a57e95514a6b10f46a5a8ea6d6ec7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c962 : CS (state 15 0x3c9acfa7fb2a0cd0803117313882f20915) :=
chk 5 4 3 4 5 9 0x16e7eb0c96a865754f155aea873ba09fa8eb1d21 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c963 : CS (state 15 0x3c9acfa7fb2a0cd0803117313882f20914) :=
chk 7 4 3 4 5 15 0x9c9565d9872d096a5c7b485eab112122e95a43417aa948da5e5682a3318da5ec30ad9ca5ed3262bf27e2bec352a62b781827f75afa62c334c1568b69a17399084794ec34be5622c464b552ce62e14af545d311170a37ad0d0b52ab43d4ea1d5169986154a6b8badd2f63c745558e9684fe5699a72c310b3155496aa452b1c14b95a669f96e55d45eb178e92afd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c964 : CS (state 13 0xf26b3e9feca8334200c45cc49eab1) :=
chk 6 4 3 2 6 12 0x31c0a7c751945bf59f031fb2328c8b98ebb46c46d2f958ea11a4911e959068505929e91cd48d8bbf5164ad8ec3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c965 : CS (state 13 0xf26b3e9feca8334200c45cc49eab0) :=
chk 7 4 3 2 6 14 0x34cbf03ca0a293058bcacbf26b43619a68f0bf6789ea3eb4861caca747c8b354688b083679a6639774b12b29c8f61a76439a72f52bf45c4c72740eaa1c750a4ec158634cc747c8f11e8f91f63c749f20cbb52a8c1873750c63c7e734123a099a6d1f8591d81b1c9b9418f91ed352ab49ba9e4851b5f9034784dcfd0317f2123d868f88da832126f0353845b0d1d46e2eb7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c966 : CS (state 12 0x79359f4ff65419a100622e624f4) :=
chk 6 4 3 2 6 13 0x2e92b4c57afd037d3d7a2f58655c742cabd7ea42b145c66881a56a1a5e8b30d178e9d41168bb3e22b2a6295061c2d7a2f6228dcd40fad346cab2363eb0d5d5e88db0d5d29e6b1507b1d5868da2ab5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c967 : CS (state 13 0xf26b3e9feca8334200c45c2b5ead3) :=
chk 7 4 4 3 6 13 0x46d4f1f52f0ab8f91f4d91f89c0c27297898d5234af90952bb05d8f8a9898d608552c4d16b70c92949b050ce52d52dc41928b2f9373b29e29673292dc5048b47672ab8992f19252915899f4ab4a63ec71322327b44c266632140daabf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c968 : CS (state 15 0x3c9acfa7fb2a0cd08031170ad7ab498ea7) :=
chk 5 4 4 3 6 9 0xa520c8d12147daa949573328c98a9a28c9b6491f49cfd4bd4a58c0c8b95694a5f13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c969 : CS (state 15 0x3c9acfa7fb2a0cd08031170ad7ab498ea6) :=
chk 7 4 4 3 6 12 0xa91192acb141cacbf2c650e66378a32927bccd7e8fc2c2acbb9885d9bc7d2c47727e56475295063f030b10859acdea525d4610e3787f22cd6a52dd7611299d6c8ba661ad1f4b6824cd4185a943f5171508bd0ca145a3556294833567f1323e8992a64894c4cb4b24d548481a168993e90d04fa43c3ba5c0f8fe5d9064ee1e978774bc4c358974a9072b27d169b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c970 : CS (state 14 0x1e4d67d3fd95066840188b856bd5a4c6) :=
chk 4 4 4 3 6 6 0x8ec0d0b2ac2de0685a5c7b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c971 : CS (state 12 0x79359f4ff65419a100622e15af4) :=
chk 7 4 4 3 6 17 0xde1be16a307ea1d16968a36aaec22b0b476867eaac13d7ca628b8191d5189142d5696bdc45a920fad59096e22c635e9312ee064762ed302969da5ad34c51b3990e8b0e6ab3a88b8eb1d4b51b28a3c90a4a94e975e843aed0342c4c67627c639ecfa51e2ed36a9032448729d622f429a8b6a90b46d7b4f4a4216912c7061f51321caba7b1ca78a96b19 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c972 : CS (state 14 0x1e4d67d3fd95066840188b8563d57ec7) :=
chk 5 4 3 3 6 9 0x2448aa6240c9544daa7eb2442d2ea112aab0a97ea5a44e2ab1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c973 : CS (state 15 0x3c9acfa7fb2a0cd08031170ac7aafd8d21) :=
chk 5 4 3 3 6 12 0x8aa62c326a27682a669d2651d698d35d93d2ed3b81b55132aa8e96a54a6a4a9771b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c974 : CS (state 16 0x79359f4ff65419a100622e158f55fb1a4115) :=
chk 4 4 3 3 6 8 0x1494a49f4b53123e36c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c975 : CS (state 17 0xf26b3e9feca8334200c45c2b1eabf6348228cf) :=
chk 6 4 3 3 6 10 0x7e9464790247d315dccc64836c753a9a838ca5314c935116a7588b14a88f8b18c943354f52726a99a871d6a92950c8fcf53b22f3131623a6493331a1a2d6f03 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c976 : CS (state 17 0xf26b3e9feca8334200c45c2b1eabf6348228ce) :=
chk 7 4 3 3 6 13 0x4be16c3354c3c6c30d325da1e11b538eac309153906b3a3eb750e3a46c475ee85255930328661857d4eadc753554c0db1d1e50a4f91ec38d9aa5dc5c3f58630c97c2ca34fa765cd4f4650f2164dc754347e068993b44c2deb6c38b976970c336a3a1cdfa5d93e7b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c977 : CS (state 15 0x3c9acfa7fb2a0cd08031170ac7aaf94ec7) :=
chk 7 4 2 2 5 12 0x20c4be522ad4f2349f8ea1e8bb0c6688bca54127d2a4ad1f5891f97c0c4751fb5a5f1320a41521418cd2bf219981ef31adc751722e2859a82cad8614a419176b4be26d509cc7d764bc97a731f81a26a3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c978 : CS (state 16 0x79359f4ff65419a100622e158f55f29d8cbb) :=
chk 6 4 2 2 5 11 0x1512471b2dc22e90a326746daa2b72346d6e335fa4151e9f099a2ed535a2644dfa3ea3645d1322546a9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c979 : CS (state 18 0x1e4d67d3fd95066840188b8563d57ca7632e9869f) :=
chk 6 4 2 2 5 10 0x8bbdc16f23465ee87a069b1321fa99234a926e1e264ff2b2ac3f8fa549422149923c4ca0aa13c93f4653556d23668a11f5ef1b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c980 : CS (state 18 0x1e4d67d3fd95066840188b8563d57ca7632e9869e) :=
chk 7 4 2 2 5 16 0x99a26a5bf4b728c4fe9e959471b14a1fd024dd6e12f4092343c6b4f4cd12eb19593989bf4a32dc9fa9e285513365691c6cce11b3f92efd2dca364c0c1ad922748d4c45363a959adaa23ab1117339066b08335a8495cc5fa2972344c52e466b5b89fc3c635e40ce8120a84adcc63624697c4d3711ac921546a9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c981 : CS (state 17 0xf26b3e9feca8334200c45c2b1eabe53b1974c2) :=
chk 4 4 2 2 5 9 0xb5a2dfa28e9992aab52d398fc0d2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c982 : CS (state 15 0x3c9acfa7fb2a0cd08031170ac7aaf94c95) :=
chk 5 5 4 3 5 9 0x3f52655857ce546c734c67863c7d1323dfa8daecb512b6791f33ca35d85295e549f4616396a9b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c983 : CS (state 17 0xf26b3e9feca8334200c45c2b1eabe532518e9b) :=
chk 7 5 4 3 5 14 0x18c4d2f194a315e7d094c4d315ba56c347c51ccc485867ba26a1819c8ea194345c4d6e2dc19cf761d0cbb5189ca629aa5697b0c5da25fa8f85b11d2b146753249f43c44daa2671351aecfaa5040a2c7da4a4489a6a979aa01b672968eb1db8a5282c4d6e50d4699a8424241a7f2b1129fa5e82c4c59626fd252a1a8d86a9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c984 : CS (state 17 0xf26b3e9feca8334200c45c2b1eabe532518e9a) :=
chk 6 5 4 3 5 14 0x99b4c99aecab42c6696219a82a42c30cf036aa5f2b1294167297a2e04b91655926c34ac9fcb6e254c75fa518a913345cce48a95ab13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c985 : CS (state 17 0xf26b3e9feca8334200c45c2b1eabe532518c9b) :=
chk 7 5 4 3 5 18 0x9c90687adc9789a668da5e9583de97394cd2f167a5b068da6697cfc97a5c38890a9489bf4b14ba372b0518771b531284cf3943cc95296242c935bcde062ce98a9a8da5f1d20c2c646414f76a8fa2871d51a5d520d52dcd623a52b55ee3ccdd3ec31032aca914a3ca7d1b6195e2a48b25d1f27d76d30d561a56cf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c986 : CS (state 17 0xf26b3e9feca8334200c45c2b1eabe532518c9a) :=
chk 7 5 4 3 5 15 0x16a5b8b7b6c0c13251adcb581c7d374ac28d1b8c8999acab0851adfb2b46c2568344c8f52887a972b28c8ec4dfa8da2e2e45c4b91b356da2666f2b2dc4750545e7e4b88dcfd2925d6f138183d93d43d2d4a56e4bc4c3f52f2b54881a2e8f23a66a4282852cdc774fe5e45c559de372b4fb0c52d0b242b723c4a55223c9781c4d86d3027d1725d1ec395816e909b5870345e2644cd323d52bb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c987 : CS (state 14 0x1e4d67d3fd95066840188b8563d23315) :=
chk 6 5 3 2 6 13 0x10f2456e7ea2642d2a34d293e94e1234727e362265393f1b61af4538a794e87a04fa27cc75087d58b5442c4fc6d86b5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c988 : CS (state 15 0x3c9acfa7fb2a0cd08031170ac7a46628b5) :=
chk 7 5 3 2 6 16 0x25d3122487a2c9b1ec23e4e3dc4467a421464b93e3d92b354ac89888102bd4b912c36a9214d49f97c2c9da3e93845b3c8f26e1e20d3e4a51f12945d0d278e88f11e8fb565698c0c23a95a5e22989aa97c4c30ca34f50327daa61e6b1b22251a068d92abb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c989 : CS (state 16 0x79359f4ff65419a100622e158f48cc516895) :=
chk 6 5 3 2 6 11 0x2f46a9ed3527d1145c6aa241ee225e8b128ca146c959f42c57695c5ca76a8d30bb94c0dfacf11b25efd5e8a32edab31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c990 : CS (state 17 0xf26b3e9feca8334200c45c2b1e9198a2d128bd) :=
chk 6 5 3 2 6 13 0xb692b5352f44eaafd4d444d4e69b54b710a8ba6a6d46c1d5464741a63b0b4ed0346d0f458754d4d58ba564ad4ecf26245d034aca2a56cf888a706720d2b1b50253a5c9f0a234cc5aa33e367d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c991 : CS (state 17 0xf26b3e9feca8334200c45c2b1e9198a2d128bc) :=
chk 7 5 3 2 6 14 0x15512e549a663a2e0c2c350962850c381890b0c40d12a34fa5627d4e262d314703263138b90f19e20442cea970ee4ba4ecf61c0ca71213e89746d316194e9f08740d2b44e9ec70cf22e06988a39dab61124ba3e5622627175082862e7d26c9729d62d506d3a98e14f112266a0a76aa2c7d25c9f040d2b2ca6a9f6aa253a24c7b097b8a3681a7d42cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c992 : CS (state 13 0xf26b3e9feca8334200c45c2b1e918) :=
chk 7 5 3 2 6 14 0x11d15590d6cd512b6aa3af93f41f2d5414fd9ea5a95081a2e7bad4f98e93d475aa7e91731e0a96a8434daa2858e5a97a90c5404cbe52b8da5e81b0d174556a2543dcd39ea3687be4bb13653abe5dcac0fa8ea654623a995090ec70d345a565dc5daa1534cc54488a74aa1ed510e4592b1b2dd7a3550309d2eb0c1a6894c956c72f5fb31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c993 : CS (state 9 0xf26b3e9fccf65c0d7311) :=
chk 6 3 3 3 5 11 0x9a93349d2b0d12ba79452869d86c944cd2b071ee50c8749cf79282a5164e90f774d5272561a4360eb5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c994 : CS (state 10 0x1e4d67d3f99ecb81ae62135) :=
chk 6 3 3 3 5 9 0x1570877aa1a275014752f2f1254c53a46c9c909634705dd1b2f4b886c168e8b28e459471068725c9ec9e0a24f1b2749722c872551ab5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c995 : CS (state 11 0x3c9acfa7f33d97035cc42691d) :=
chk 7 3 3 3 5 15 0x266689634bc7c9ea8b27266a5bd47a846b449d4ce0a58d63470d1ac959bba7298cbc6268e93a72b50960d186c14b1a3a7298c6c2d65628f0d8da5e99a72f71eaa89628c9fa98a2d25046531abaad1a4893a43c67187474f8b10d64e9dd1642d19544fd4b842aac9f25d1993c8c06525d3a469cd16415a2b7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c996 : CS (state 11 0x3c9acfa7f33d97035cc42691c) :=
chk 7 3 3 3 5 13 0x2328fce4f5435251eb0b1ea2b291a8f2b4ce8a93846ed2855849393f1f13e54a4f2328e91bf487a3eb79e893a74aaa1e5d93f0d25e9993b1f14f30eb297a46a396193cae422469d49c8d2dcac96e8da4f0d53e722a6673dc8748c4eade4b05 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c997 : CS (state 10 0x1e4d67d3f99ecb81ae1eb35) :=
chk 7 3 3 3 6 13 0x2152a86ac48725ca32cc3dc875997651c48cbd2b48d0f58a2c4293343d2f5f90e5d9475896699166434f7224a310f339eeb323d2f4e842c752b43d62c317e4794f23b212550b5990d58c9c46886a049909138c7440a353a4748d43562a7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c998 : CS (state 11 0x3c9acfa7f33d97035c3d66923) :=
chk 6 3 3 3 6 10 0xbaa724ed9c5593e51c344a51d4e99256453a4b3d4a562fd26297a9f0b08b2750eb729e43c641324ad8c68932a3a75665b84c8ff4f09fb1946a758887a7298a3a9ea756b27 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c999 : CS (state 12 0x79359f4fe67b2e06b87acd2452f) :=
chk 7 3 3 3 6 12 0x1f4952449d4748b23a93a168087f164812361e28d9247494b248745ad4a8a1e4748b5450f4693e27ca323d1d9388727e16b104fa528123ac993a9c47846c75290b29492243a2d3a102369c48723c7721640a523b9cc43a2d3222c45a6562435013248ea454eb7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1000 : CS (state 13 0xf26b3e9fccf65c0d70f59a48a5d0b) :=
chk 6 3 3 3 6 9 0x2d7290a7d5e3a8ca733329e5592f2b058d0e3aab8b195c3c474ab5357e5ad664cd4f58939534f75a90d525311394cb456f27 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1001 : CS (state 13 0xf26b3e9fccf65c0d70f59a48a5d0a) :=
chk 7 3 3 3 6 12 0x28f330f751d4fa194f2b2dc2d4a79e8b11ee4e53ab53449f29e1a274b52c6432712750cb716b4d87c94b994e2c68e29b3d2449716347a187ed9d432862760a539634716223d1a5abde6650d19544f79593d544b120a2d5ee53aa229d5158d1c86b264f1d11a8c91d4868e242c302fc66eef7958b78384696283464c913d68c764f29 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1002 : CS (state 10 0x1e4d67d3f99ecb81ae1e891) :=
chk 6 3 2 2 5 12 0x13d17e7c99c3ea34c9252918aa8dac49ea624a53d2c64a4966a9d26a92a22950fa4c897ac4a12aca9534b74d64a17f014445093a3b91e3ec958626aa1a4e274a15bc945f9765bc063ad5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1003 : CS (state 12 0x79359f4fe67b2e06b87a2418731) :=
chk 5 3 2 2 5 11 0x92c7446a5693932a3cd491a4a2ae92cd50b3dd198ea527cad48e8854d51a4d53afd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1004 : CS (state 13 0xf26b3e9fccf65c0d70f44830e6119) :=
chk 5 3 2 2 5 11 0xa2a564b96286a6a4ec8c4ea7a9aa8a5896b114a427b2313ab1a3a4e11646ad5ef1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1005 : CS (state 13 0xf26b3e9fccf65c0d70f44830e6118) :=
chk 7 3 2 2 5 13 0x22c4bcb9d1c51e5e34673671433d8e85fa754749ca14f89cc9c4f65e99a8f1d0accf65ea6a93238795108ecba361eec6a8a8b2726a58d1e570d10e53854a6b1d7b8a78784fc14afaa71d2664ae9aa7a8b119388ec9dfb2524e48d114a41ad164faa494a35aa2c5118686ac8d297ec1c9e9663e84b912328eb1d1547d5091a4f45666b2342c12ea3a2ca323e5e7b93593c756a28dfb01 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1006 : CS (state 11 0x3c9acfa7f33d97035c3d120c2) :=
chk 0 3 2 2 5 0 0x0 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1007 : CS (state 9 0xf26b3e9fccf65c09ef1d) :=
chk 7 4 3 3 6 15 0x1264f54754d3a5a91e29aa3a764a28eaface9ba8a8b9d826e6e7723e16284b12a48513a4d8dc589521267d4e96aad93756c7b45a3e670d08b2d6369388b414b506e5acce1a22deb2108b2661a24d520b54995ea926d0b46535aea9e0a922d1f0d18986c6666404509565793a4dc351992cac08f86ad52553e36a58994dd1913a8c8af52eaf5d53c93ad2a89624366a94a332595acc1f525266c35aa7af9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1008 : CS (state 10 0x1e4d67d3f99ecb813de3911) :=
chk 5 4 3 3 6 10 0x15f477ca425c96687c94618b926d2a3256b0d139095a3d161b19 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1009 : CS (state 11 0x3c9acfa7f33d97027bc72210d) :=
chk 7 4 3 3 6 15 0x22cb12bd33a1a6b2b04e61f43908af13657d0d352ccab12ea6926b52c656f54942bcca3da669c933a98a2a7ab0a6ab5156147bbda5395cccca3c9657271895351a9a89ba7b594be1e998b5d0d332667b9cb0c15e7ba996616af52b29c962b910568abcb3958b51315a96255cac5aabd9261c2c16a46cac5a9533b57986f9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1010 : CS (state 12 0x79359f4fe67b2e04f78e4421919) :=
chk 2 4 3 3 6 3 0x2ce16f5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1011 : CS (state 13 0xf26b3e9fccf65c09ef1c884323101) :=
chk 5 4 3 3 6 10 0x2854526cb9a1a5611a9b2569aa4eb5688b94849098693a6a57a355223693ad56705 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1012 : CS (state 14 0x1e4d67d3f99ecb813de3910864620125) :=
chk 6 4 3 3 6 10 0xa3be5212cd391294d8a6ca6a293cac9396609d90bd53549e7229f432a4162b92be9b274bd3595c146a8484d1a19662ccfb05535eb0f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1013 : CS (state 14 0x1e4d67d3f99ecb813de3910864620124) :=
chk 7 4 3 3 6 13 0x24e8d11b2d5ca7aa2c144e49ca9ec35152715e25ad14f64e459372b8289148461c3d272632b6ac1cb6a4e9693528c5ba565aca5a20fa4ea5a832ac1ee725356b95c9d664e49cacd4d14d85cc61e17d27333a1c1450d2782cad2f03168b4e91a26a8db6c14994f6870f4ee42f5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1014 : CS (state 10 0x1e4d67d3f99ecb813da170f) :=
chk 6 3 3 3 6 12 0x4ba6e5364f05093a55058fbf51546468a3290c74b59764ca6a5b6662c5314bcc3414103554ea6225f314c92a58cd53e2fca1a6f1d415a226a9da92b125566f5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1015 : CS (state 12 0x79359f4fe67b2e04f685c3a4f2b) :=
chk 6 3 3 3 6 10 0x5ad531227aa5c4450d4a91a5ad5327abc5a9624ca9eb316a6a96b2bd374e42851a4ecd60a59e4258b0c20d3a44572139b1c15eb33 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1016 : CS (state 12 0x79359f4fe67b2e04f685c3a4f2a) :=
chk 7 3 3 3 6 16 0x1d8994fc04b396247bd45896e09f58992a32ad390fab9476661cc4aa74aac6d6a2555e0cb6713a8aa7c8161c34ac9014ca0a86883325014756a52505065adc3586b30b32bdea2548d32a32c3531404b5048afcb37aa2a868fd8096b6712d7aa025acbe6a17e9795e59bd51594895057cd6ae8aa7d01829234dc80d651f16a5fcd5398eb4434555829aa2763e808d113ac3083839a24aabcc9868b3c363b21 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1017 : CS (state 12 0x79359f4fe67b2e04f685c3a4d33) :=
chk 6 3 3 3 6 13 0x167a2c344bbd448c6f5493e2724f96aa31cc8361882aec9f5c894a0aa30f2968bb9193b0d7ac1c27d1928e8a2aabf98ab24e4d17acdc4645cbd52f2b21a4f92d51a371d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1018 : CS (state 13 0xf26b3e9fccf65c09ed0b8749a651b) :=
chk 5 3 3 3 6 8 0x9babd3141483a5e9ba62b51aa5c949345fa9093982d3caba72a7a629793920a9f9bb0c5197f1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1019 : CS (state 14 0x1e4d67d3f99ecb813da170e934ca3537) :=
chk 6 3 3 3 6 11 0x11f4645161b232b2d121a68c74345069f0b9a0c872b4bc7ca56c32cc2cc9fa2a9e8c85793a9693cd11a29f7a95925e3a2a586a3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1020 : CS (state 14 0x1e4d67d3f99ecb813da170e934ca3536) :=
chk 7 3 3 3 6 13 0x1eb3905dd5e4286d154f4c40deacd5da2a7cec20d237a9360b5434d14ed075754cb3153436af2357cac41cd1578af4f897958414fd4344355926a52aaad55f450b52c66a1664fd165668c76af1f0c34b89f0e6d19a27aa46a1883aaf0d0f24362af547d3f6357895354b55d883abe572f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1021 : CS (state 10 0x1e4d67d3f99ecb813da14f9) :=
chk 6 5 2 2 5 12 0x7d276a9c34fd0a952edaa896a0911a2831e50f235fa9514292b54b59dabc98a66879622aaa48a998c6d331530f6a92b43d6ac3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1022 : CS (state 11 0x3c9acfa7f33d97027b429f111) :=
chk 6 5 2 2 5 8 0x4f48fa7b3312512f5aae6760fe4ed4b579555452b2593cac254b5b189da465aabe4e28a5a93a93ae666257272d5870d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1023 : CS (state 12 0x79359f4fe67b2e04f6853e22129) :=
chk 6 5 2 2 5 12 0x16aa2cecf549c91b0c48dea8a8b69f52d82b4426ca9619494cd3d9392724f337ac84b6a7a4f4b523523a2887a36d5454d151525618b5b56622bcb37a868a8a98b0c5dbd6672b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1024 : CS (state 13 0xf26b3e9fccf65c09ed0a7c442512f) :=
chk 6 5 2 2 5 12 0x21f7b49d39544bb354828a1134bb41545165516faf517261cb6422674749c22ebe93c3c92a66c92ee1b234ec30d3b87887b56a22b30f436f64c47ad36972b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1025 : CS (state 14 0x1e4d67d3f99ecb813da14f8884a25d3b) :=
chk 5 5 2 2 5 9 0x15ed529a2e6caa28bb2e56a579655364b0d4acd1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1026 : CS (state 15 0x3c9acfa7f33d97027b429f110944ba752b) :=
chk 6 5 2 2 5 10 0x2c64d8a757aa4117334955f27536f50236375f0b334a2eb2a289ed655ec32c61da362bea9ab2b93f8d11375ae7b4d54d5f271524953627a9c9a5861aa96abcb930ea323 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1027 : CS (state 16 0x79359f4fe67b2e04f6853e22128974ea5523) :=
chk 7 5 2 2 5 14 0x4f94749d45618f5516664aa4b0d1274cdeb2112786ad49095796a7227c22da290ae53da793330c4d93961d5ca7a285dd7cb37a93321a90ac699d5ca743d014e64f051765ba4e5796215e9d514bb1ea4a97692ac61a0bb86d356a9916a27a99bd43c937312632d4961a90b2449c9f57879618f521e45b0c2bd3e3fc9e42d5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1028 : CS (state 16 0x79359f4fe67b2e04f6853e22128974ea5522) :=
chk 6 5 2 2 5 9 0x9ed4cb327c13e3acdd2d4e6b2c309ba7d3954e1b2711fa298630cb790a1a2429b7a820cc9a993f0d564acb464f33 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1029 : CS (state 10 0x1e4d67d3f99eca83ae622b5) :=
chk 5 2 3 2 5 9 0x52e4f2b1619993390a5648e1abb24693a56c312a9391949e4a4ae1a1d6730307523e1b0b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1030 : CS (state 10 0x1e4d67d3f99eca83ae622b4) :=
chk 7 2 3 2 5 13 0x137214349f24a9d92593cac1c5362663c9067b45d2a52aec2c52123d163da4e8697695b4c1f48fbda86145a1af4a59082149d99a46838682ce7a9c88ba1c1515434a8c9e565db0c2ec8b868255164e90b0d99a5610b0d6194a4ae2b0b12a4f97611e9f29e8a2a28b2741ec8545d3d2b30c20d0aa786895a549d91620d76cd9294b03 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1031 : CS (state 11 0x3c9acfa7f33d95075cc420abb) :=
chk 7 3 3 3 5 14 0x15e9523447966a118699aa41337ad0d1a69a4a485527ed1c6991e8b9613f43f48d47c5c4e6570d1a721a2a4c2971785a366191711ac30a9619668592a7b958a92374d3f49526ca6c566614d4351ac39e91743672266299068d336435928aa50b350e2f23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1032 : CS (state 12 0x79359f4fe67b2a0eb988415750b) :=
chk 7 3 3 3 5 12 0x1a32d2661663dcb5332e84b9ba4652a7c2152790a6eacc042bdee295a658c90a2d2d11647b4d865345ad164e4d8aca2c4291e9b1162551ed3998f72b13627d5722d4945d2b2f51e5252349dfa27cb3484952f54b39 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1033 : CS (state 13 0xf26b3e9fccf6541d731082aea14d3) :=
chk 7 3 3 3 5 12 0x9d90a93254e490ccd0d13a54a7a27b23494fa25a3dd2d664551e86a2c5990d23e7280a6c47d174e48f14a4e522b34369e93c6c49a4a49d3a31c8b49d4e0f30d494594d89d5496630c45aa4b12943ea1a2c952a72cc9192652a6d2549d0a069bbccca4a729e93ac351d254bd1f2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1034 : CS (state 13 0xf26b3e9fccf6541d731082aea14d2) :=
chk 7 3 3 3 5 15 0x38a1e5b92233a2d2727c588f6ac93e4d8d22c47b1623dd1c9f4e46fa7891c364f1b07b12357d14e2529625489329aa9ab27b939372b24a26d3e45e72878428f296906c712287a7227abd4293333a2e469392327d014e41fa4da7e5a90a02878bd9e9438688f9cd6427e1a9ec9e361170f27248c9f4e61e27a9ba1e50e666945d654508b58ebe0cf634b552c713a57cbf8d98ea2c9e56c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1035 : CS (state 11 0x3c9acfa7f33d95075cc4208a5) :=
chk 7 4 3 2 5 16 0x4552d349624fc6c1068b99a36c30f5acc0c3f4c34e5063aa3692a56d3083aca5ebb2b25e8f513945a368792afd2f49f5987ec6cbd4b5861d5a624a854da5614549563175dc8c254f7418871e49580a4212d7aa3e561625aa3e2a22e639ccf74ac8b4f9770b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1036 : CS (state 12 0x79359f4fe67b2a0eb98841148bd) :=
chk 7 4 3 2 5 13 0x11b21a4352d95a36d328b0311b34eb21034f9628ba2b0c7ea1a21a7ea754522e9527d2b59886a2d2b6988b0a742c352d61887c34fd2552d4dc8c9995e4789f4ad662152b20d8622c832cc4051696a6d6e13e95d152d91a2b0b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1037 : CS (state 12 0x79359f4fe67b2a0eb98841148bc) :=
chk 7 4 3 2 5 13 0x4790a27d170d4845d93e909153d6b3332729590a90b0c40e8e2de664f8429ea8b53845a152d6194f2b6a4a9a86a2c954ee4a435365da57230bb21afd21646a1a90a5a95a285d95f4511e5bcb5217a84291e6f2dcbb8a895accc334e4b17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1038 : CS (state 11 0x3c9acfa7f33d95075c3454b0b) :=
chk 7 4 3 3 7 11 0x12707d1a5474da5a0c16f2d4048fa685ba0c9523e524e496c052b5989ca8cf761bd451a4e106a324491a4f014ae5a5552b94c141a50620d3ea488f1d4a10be41a5e8504a9910a4c93f21aa9274cd374b4af9592b15 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1039 : CS (state 11 0x3c9acfa7f33d95075c3454b0a) :=
chk 7 4 3 3 7 10 0x22b5348c9f2350524a456369685bbd5254ae4613e90c6d2b8b89391f2b46c4ae4e9f82acc429194588d2bd279584dd2542c142164f158d86f2343e91e8b11a428de929ad46c329a24c9d22c8bacc95b0c48d16b77a97b03 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1040 : CS (state 11 0x3c9acfa7f33d95075c34548f5) :=
chk 7 4 3 3 7 14 0x21681afc8b216b712342d6e404fa95acc52d014c62e42e4695821e5a458f3234ad1abb10b3c8de93abc2d4b7266062645ba45392724cace164e4b3add1a2730b2358625ec32ce5623c859f5211fcb7091a169999d3b4b549518519cc874a8a190a35772925a4b494c8c48e9b334ad255d90b284914b566235294958705 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1041 : CS (state 12 0x79359f4fe67b2a0eb868a91e8c3) :=
chk 7 4 3 3 7 13 0x82aa451a0a21f3325a98c6c5da5e51a0a98c8dfa2ab1b20c82cae4e1d5150ea96a2a918c8f710691a7c97a429c87920e4eaf28e16bd1391168d9ef0d4b57a948a491b49a7c174fa4ad3343cf67e90aa91064790aa10f28d94648a9e0a8d21e0f685c36ca2f46faaa5a23699a56f992a529d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1042 : CS (state 12 0x79359f4fe67b2a0eb868a91e8c2) :=
chk 7 4 3 3 7 12 0x25aaaa9aa2a5242e2a928f942d2382a8c455055eacc28cb37ea7420e8a4164e1298acee3625ea307159a5e51a443f52759a66462cc2968340cee1617a82aec27691af5470b4a87d13f3b4a49da52498949c65624a869c646b31295188aa4294a8d2b4e64f0b5a848d298d8799dacc59c2d3aaf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1043 : CS (state 11 0x3c9acfa7f33d95075c3414f03) :=
chk 7 4 3 3 5 14 0x4a5251314f5254a63646d2545d4b4444f5258d93ea2c8d6627c833e52517f112c48d459115152548e56cd11608b5bb3493a62fd59a944f5234e63635a56c32564ae4661861cad7f0d0fd91aa220d2943c58d2d1693819da6c349e564acf6f5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1044 : CS (state 13 0xf26b3e9fccf6541d70d053c0a3717) :=
chk 5 4 3 3 5 8 0x24b01434495437e96eb30acce52580a1a5657ec31666697e2f4b32fd8731 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1045 : CS (state 13 0xf26b3e9fccf6541d70d053c0a3716) :=
chk 7 4 3 3 5 14 0xcd0c94a96a4293f0d262fd484a6a8f250b598a424c52b51e4abf14f80a1a4e45b9fb4f4ad662f4b327c5288d56d4286d658627c6992b3950d3d2949121aa9afd0115e2eeaf59892cf4a569cae4f050af64a568c8a93f519879394ada630d3326248d4d2b22d7f2910a4a96a52851b0d7a13ed5414c33f56616ecd30e4a0b16493ecd30e1b23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1046 : CS (state 13 0xf26b3e9fccf6541d70d053c0a34d3) :=
chk 6 4 3 3 5 13 0xf522c808a1275ea52c8449c6a93a7ec8d11a5acc45c5cf9044a46d52368a4e85367aa2a7246c164e225239890552a2a26739117054bc202d559987237acac9c847b248d2c6570d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1047 : CS (state 13 0xf26b3e9fccf6541d70d053c0a34d2) :=
chk 7 4 3 3 5 14 0xa32a66aabc294c72c6f20cd34902712dd313d54f2a4fda5a2c48d4d2f50d3355e8795224aaf1531f24b16ad51ed5f051519ba72a5c464e7acac3d9ea7ca2e098b16c780a6e46578938f7632a5333d48aa0a4bccd1e505809ea5461a4850f4550d46894d4666c719a52a2a929054490f868a949e027aabe56c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1048 : CS (state 12 0x79359f4fe67b2a0eb8682997ef5) :=
chk 6 4 3 2 6 12 0x93c2d3b0991169f2b2bb127998fec985c3434d4727c49aee6721116909a661892a869996abb30d3b94c0c255fa4ed314cd214a46a96249aec9f27606122c941529192258febb25ab38588b42d8717 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1049 : CS (state 14 0x1e4d67d3f99eca83ae1a0a65fbd18701) :=
chk 5 4 3 2 6 9 0x4da4e548b52a54534e570551c23d7a7ec5ca4a2e97a570b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1050 : CS (state 15 0x3c9acfa7f33d95075c3414cbf7a30e0103) :=
chk 5 4 3 2 6 7 0x1527ea1a98cbc4f55348a2f1b12fa68a994a2298a1b2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1051 : CS (state 15 0x3c9acfa7f33d95075c3414cbf7a30e0102) :=
chk 7 4 3 2 6 13 0x94a0a8892756531909275149f13f1186ccc25b5949e1a908389aa5496b4d9895351e4a0fa56d4248d649ec9e0a28519494aca6292c3d2194c6c106adccd1613f0d245254c637171334588945c7ca2ea1465221033356d2f1ee51cdd114fc2c34a6297847ab3054a5318d8a926213e1b0b09e976b249c15250715aca5110714a6b298c6ca48e298c3d161164b502d52f447c35a72b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1052 : CS (state 14 0x1e4d67d3f99eca83ae1a0a65fbd1849b) :=
chk 6 4 3 2 6 13 0x7ea1abb25ed343c486aa959925d93e22abd274fd94ccc13e64be63699a5f2509108b5b902649224f9ef0b25e82a224161abb4ae662a6204d594c6c94a5e88cae4acd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1053 : CS (state 15 0x3c9acfa7f33d95075c3414cbf7a30934cd) :=
chk 7 4 3 2 6 12 0xbd494954349f3e45aa86a985bc96527cacc58d294ec9dd4d464fc5c8892927e4a1fe2e13b3b1f31b4cd462024fc5cf9091aa9432944517032861436b27d2924f2545d6699cac2564210e22508b545d2508b5aa2e2652f45d25a8cacfe27c9513e94a65fa0a399c4632bb1335093e2ed0127d0524f0d041c349e2451620d3f335193146498c85292d72b4456620245ac64fa8cbb1fe2f0b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1054 : CS (state 15 0x3c9acfa7f33d95075c3414cbf7a30934cc) :=
chk 4 4 3 2 6 8 0x2c6b334df28191195c941eda64fa0733 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1055 : CS (state 14 0x1e4d67d3f99eca83ae1a0a65f2cd870b) :=
chk 6 3 3 2 5 12 0x1370a89cca193a8645a0c20e868d94993a4621aa48a57ba0e6eab9497ace42432349eae55e362bc9cbde6e9f23614b3946eae4b66e9397b0102b2ae6a932afbd9172b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1056 : CS (state 14 0x1e4d67d3f99eca83ae1a0a65f2cd870a) :=
chk 7 3 3 2 5 16 0xc7466468b09f86a42969314b5fa51e4a4e5274dc92a4493a7e0a1ee414a523a735f14292a330f9489ca63494dc9f4652d434fd233259188921c8b2452526454c16022a49f3f62f1b0c743ec68d890a5a44b5515415254050d5492509babe7a4f5454b6024f4a592c1492c464f2b1224661e888bdc14994450d2950f08b3bc8d8e12329414a50f5a497a92c8dee9b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1057 : CS (state 15 0x3c9acfa7f33d95075c3414cbe59b0a2ef5) :=
chk 5 3 2 2 5 11 0x1294ed3109dcb5254a5fa5bc8c4ec2bec264d2d4d16f49969432ee5298c2c20d23aba972b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1058 : CS (state 16 0x79359f4fe67b2a0eb8682997cb36145de931) :=
chk 6 3 2 2 5 12 0x9588dade95486164fc5545534242a95a93f2524294a9a9da56d50d540d2b3f91b5b93e8c89c9766493e48c6e16cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1059 : CS (state 16 0x79359f4fe67b2a0eb8682997cb36145de930) :=
chk 7 3 2 2 5 12 0x139494994044e49f1bd2a8c95986a030b12d27e9723101297253e8929324fb565a252715e89986cac1470d405195e8fd4e90d405195a9199284f87320d014ad2daa5351129248e3232bf446e93154b45850154a728c9fb2552cec9d89140496a1a6acec4aa5a58922bb0a38c9fa9f91921534fd495294b486ade361769ca5a4fc648da8aabc36165254d2967f42e56cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1060 : CS (state 16 0x79359f4fe67b2a0eb8682997cb3614596af5) :=
chk 5 3 3 3 4 9 0xb59ed4b4ed231299589f2ec854ae467f24e9192349d05a4a2a49e5628a83293237ba970b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1061 : CS (state 16 0x79359f4fe67b2a0eb8682997cb3614596af4) :=
chk 7 3 3 3 4 13 0x4d3ea53271455ae862d7054ec0fb25aac464f2b28a3549a3565292c8d1920a5354248632555454ad3b86a030b21a90a4aa488127e562ed0d4ac6aa9f4349e462427f7c82564695a4a7f9490d49d2525671888d512b82aab011273de8b3115754d2b9ca4288a4698c361648d291034ac4632cd1428ca221f494a434d6aa024ac1a4faa948527928af4ad1b8a94527c93c9485a860aa5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1062 : CS (state 17 0xf26b3e9fccf6541d70d0532f966c28b2d24af9) :=
chk 5 4 2 2 6 7 0x1927e93b1b2569dabc325398d93d959fa2933b4152327 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1063 : CS (state 18 0x1e4d67d3f99eca83ae1a0a65f2cd85165a495f111) :=
chk 5 4 2 2 6 6 0x48c48e7a93c0c4a9164b49bd464ea3cac529369389393ecd81a1b3b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1064 : CS (state 19 0x3c9acfa7f33d95075c3414cbe59b0a2cb492be22105) :=
chk 6 4 2 2 6 10 0x532dd513f430f49434bb3f6c7234ac1ab4b91a424f437d7cd351e56f50a9ce6369093d1ea6692252d35535565727 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1065 : CS (state 19 0x3c9acfa7f33d95075c3414cbe59b0a2cb492be22104) :=
chk 7 4 2 2 6 13 0xf53f52d2542eca566d3457d9a5292a9ea5a294a94ee9ac92622948cabf499d93196a8ad504ed62cd4c6caa6c342bef519b45a6a772b07b84abf5192dd9b1b0c957e373ba487aaec4e5235da3757052a55622727f32519abaaa51567a49aa355533b818d515f48d36355a6f51373b0d54db365729 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1066 : CS (state 18 0x1e4d67d3f99eca83ae1a0a65f2cd85165a4929ef5) :=
chk 5 4 2 2 6 10 0x10d7e96e25ad34a53b3f52a52cb7a4a4f232469393122d3b4e6930b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1067 : CS (state 19 0x3c9acfa7f33d95075c3414cbe59b0a2cb49253de90d) :=
chk 6 4 2 2 6 10 0x8b40c2235522e16af26523091a559a57a4e5490b48d32c90952755e49d311054566f1b1577ec8cfa81a7c2bccd85a2211651532952c646bb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1068 : CS (state 19 0x3c9acfa7f33d95075c3414cbe59b0a2cb49253de90c) :=
chk 7 4 2 2 6 14 0x5144b636fd123969f41770b3ea5b15273050a5c8c91ced113e52a48cb38de5e8f619329444f93ea559a40d1b2372393cf49194a8583ea0daa1070b48c9f0ba9112241a2e0a293274ed2d4f62aa10fa91a7648c90c2c8da5291a167d6684e85d4abe4bd295231495dca5fa11b48d2120d2a4c8fabb27d476a8bd59d0b4862b310bb8d949485398583369290ae2bb27aa2d1e4648e2319 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1069 : CS (state 17 0xf26b3e9fccf6541d70d0532f966c28b2d2494e) :=
chk 6 4 2 2 6 10 0x25b2740452d7a4564295cc42ed5e4b5420bb2b40e632904ab54fd5790648be511434a1a9627b2b2ed4710b95a0e52f5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1070 : CS (state 13 0xf26b3e9fccf6541d70d0532f9649b) :=
chk 6 5 4 2 7 10 0xa6ccc4852b99ca50d48c7baa6a59231ee869772b9995e63c2c92894a472143576d311a2469f4c92f24a8aa1694b1c94a461b479264a39693b215284ad0f459ee51c3562c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1071 : CS (state 13 0xf26b3e9fccf6541d70d0532f9649a) :=
chk 7 5 4 2 7 15 0x49d072929445ac43dadc02ececaf41a356220690a36528294a2568bd0c9f9196ebb2563dca31018ba1e4ae868b1ec8ba1e9988b57e46bb40d1ac31334f894a2a38a72c74ce5609957d548f22e1a020c9e8122eab0d518c30af8b8959596e52a0c9997995c8c96d2d770b094cad0b63a0617c8345899c849ecac4ac8d0b5da1ad3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1072 : CS (state 10 0x1e4d67d3f99eca833dda32b) :=
chk 6 3 2 2 5 13 0x22cbf1ec8320a245319a84d60b274c54a9489911747903050f52d66a4d54a0b4c5d1f2782a7c7b4a5233e64ab31370b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1073 : CS (state 10 0x1e4d67d3f99eca833dda32a) :=
chk 7 3 2 2 5 13 0x50d2741acc8d85bd47ac3445dea8684e69b292732724f2d4650d8581334d29a96a95ea82ace46b71174360621f4346485c35014dcbc24f0580a6a13a9ea5e132b32fcbd9a827d0abd82b0c27e6a4dabcb50a7a6c9f82ae61b1b01229f30e4f0512a5abe5298d856d175196ef5516469d8a50f70527452c0486ce60725 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1074 : CS (state 11 0x3c9acfa7f33d95067bb417311) :=
chk 6 3 3 2 6 14 0x50c81a2e8f0bf458476673769a3627269a2e166190b13a8359892a15560754951661c753642c9b156754a8750ea55a156a16b0b40d3f0d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1075 : CS (state 12 0x79359f4fe67b2a0cf7682e620b7) :=
chk 6 3 3 2 6 11 0x2cf2343d2f09cc752f858b38dd3c166a1c348d4be0a23ab352891acc85d0d2f7ac5c23a87906bf0b3a2e169b86ccc4d90548c9b5890346c275ea86a36b31669b8e887acc9b29a8ec054b25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1076 : CS (state 12 0x79359f4fe67b2a0cf7682e620b6) :=
chk 7 3 3 2 6 15 0x27e0a14b0558c5c14d80a96d252d0d2c6a22a6331d04ee56a58ec0c20aa54363ad3093c142a66293a7a9bc74bd5997e469254d811d55c9c93d8c9b95acd43234bd092cae3b034785e86f4596285afc5e8269fc7721e1e58acc8d11d4ed2f4991a9b08b2c54f81858cad0b55849ccd254d89f42d668f86a331b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1077 : CS (state 12 0x79359f4fe67b2a0cf7682e1eab3) :=
chk 7 5 3 3 6 14 0x2528e9332713526d4b23049e7f4b0934e8488ba6d529629a9014ccae3a1271d27c9a9431a60b2b264a38b8474b1ada52a39185893e48c8e1f2512713149e2e9fd9ca5d0c7b8181349bb3a2c26d2d5893f8ec94a688b58a4e2fc5e464e54f0a7cfd4a48a0c10a832767e86a64a694d98a5a93c5c4ed2616b7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1078 : CS (state 12 0x79359f4fe67b2a0cf7682e1eab2) :=
chk 7 5 3 3 6 13 0x1aac334c419565a95e69cac4ad2f81903589a655a3cb721e8688ecd53348490a7a8ec9cb591d93a764c4a19ac94809274fee6b750e0613b8ec0d054cd0d6990f4b51d081519314751981a1ab727e16bf256529234dd2f2c543828c785943097ac6570b4c91e22c858ae57b1d46047532c358a572f8689948d6e9b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1079 : CS (state 13 0xf26b3e9fccf65419eed05c3d17f01) :=
chk 6 5 3 3 6 9 0x1b4654c9174d57b1d0b32dd198d9254c449daa8dc74b781b34142d546e3a9b24e334bd2a4b58d90346cbd8ba0ac3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1080 : CS (state 13 0xf26b3e9fccf65419eed05c3d17f00) :=
chk 7 5 3 3 6 13 0x4444cd868dd1d0f4aca296a2069aaf4b588829f4b81b364a95c742542555659a869bc2e220b32acab2707b27d2a9bc2c27692b78d91995847c14992568da771d444b79288da4acd13785a4a1174f494998dc750f24b2b4d89bc747b51d43137aca6214dc0933378ea8e1676b17d3f1b14753e3699a862d6a3c6e1f2514388a0d870d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1081 : CS (state 13 0xf26b3e9fccf65419eed05c3d17d01) :=
chk 7 5 3 3 6 14 0x66c9423c8586c6c8d8d312b57e4a4e5438baa71b28e4ea298705093987054b63692c8c989865aa969ba7a4d8519329aa7e47ad495a46ab9361519acad1e4ac8926e362473551a964b1d04963a82a2491a6d4ab7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1082 : CS (state 13 0xf26b3e9fccf65419eed05c3d17d00) :=
chk 7 5 3 3 6 16 0x20e9e1074f5bcfcb596e47c9c8e89f2d428e9e47c7457b26233704cb0ce28c8774491e3e92a4d85eb0c6692b2513d9aa1698a4e8cad66e26eb516b9bcd4a7a55931b12788a4a8dc0c46d9220d9a929864dd0c4d845c5c9b4968630c799bc3c16a434f9274291657936a788e8b4c751ecd2be4b2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1083 : CS (state 11 0x3c9acfa7f33d95067b43e16d1) :=
chk 6 6 2 3 8 11 0x1198ea2a455ea9c88aa0a9b97adc8ec6c2148d26c959a8b326e5bafc4c88146a6f35255ea26cbd166136952eece5fcd50527ea1a765666e9ac74a5a3a9ace63efd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1084 : CS (state 12 0x79359f4fe67b2a0cf687c2da0f5) :=
chk 7 6 2 3 8 17 0x1cc898bd0e6a8a935545398e943a4a6293acc8e91d9aa4e27662bf1671f11663cdc1173b91652aacc39582c4671cd5c870958e58e43a2c4ea0aa5a7e9890ec349c4ae324ad519a8cd98c5d669b91f49c0ba8b5097650d57171179aa7693acd7ed504c49f9aa328ab0d491ed7e256994dcbc4c52f2ac9b5f9792644c5499da4f17598a1c0cc78fa6eb7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1085 : CS (state 12 0x79359f4fe67b2a0cf687c2da0f4) :=
chk 6 6 2 3 8 12 0x26a4bb542d56e6ac74252719aa3a40b0c4296e33498a94991865ba4f051325792a52cd44d62e61a4efd59840b0c61c141664b92250b55865c9373529a18659c9cb922c9b9abf57f01 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1086 : CS (state 11 0x3c9acfa7f33d95067b43e151f) :=
chk 7 6 2 3 8 14 0x496c63d4913dadd5750c24a9aacd432d42c5237e9055ba9dea8089196ea72d5724149d494b5254829324aa95a24cc12b5939b44851279aa9c54e3a829f2b7041c9d438ea52993557eab17e80cac0f543afd016a8977e96ebb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1087 : CS (state 12 0x79359f4fe67b2a0cf687c2a3d2b) :=
chk 4 6 2 3 8 10 0x10d53b0ccd3d5254ed270b37a97e8cb5511 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1088 : CS (state 13 0xf26b3e9fccf65419ed0f8547a54a7) :=
chk 5 6 2 3 8 11 0x17e23a919a3572fdfa0fd5fc65014368688aac3f452d6f194363a2fdea8b11d4457266a027b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1089 : CS (state 13 0xf26b3e9fccf65419ed0f8547a54a6) :=
chk 7 6 2 3 8 15 0x3bbd4bb21d271a291a329399c9da4e474b52a22dc7f55a4e2c6765dc5dea8690521cf968d0cb38b745d01099bd62f4359c10f2526b2146448686b77a9293f4f998a1b6b45a4e26294bf492926d54445462e55c9354e3a9aa624cc8b8b95ba2c997a8f9475a24761b435589512a8b1ea994447aa3a97b55764845bcc5351ea589ab1943676bf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1090 : CS (state 12 0x79359f4fe67b2a0cf68742da32b) :=
chk 2 4 2 3 5 3 0x1234dcf5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1091 : CS (state 13 0xf26b3e9fccf65419ed0e85b46552f) :=
chk 7 4 2 3 5 12 0x478eebb15791adcaf16ea31152ed194c6962025ba3298d2c2de03234dd0c2dd464da3212751bd5194f8245054364ea326c49e6a40b0e025dafc25a82d2cbf518c72ee4628e071f0c79189d294bd17e9f4044a5eb3951896c0486ce58737 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1092 : CS (state 14 0x1e4d67d3f99eca833da1d0b68caa5d37) :=
chk 7 4 2 3 5 15 0x21a98d350114a414794d95e1064d9124595e20e86a510520e9a8d2d54620a5e94a5a841a6e86a3abc7493851a65ea09ea32bc59a7e3e28c8b2be02414b32bc4697a4ea8e3afd20a4b53517e82c3447e0a5f92a23cb351dc53e435598083cd653f09b5b9464ca6b0d8ec6c8687f52dfa3d4a9c74235ea488f55290d4756b595185ea8d2b39 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1093 : CS (state 15 0x3c9acfa7f33d95067b43a16d1954ba6d1f) :=
chk 7 4 2 3 5 17 0x8eca50d4842035d8ecb53b012abb2cca34fece5fbd66aa48b0a92accb45197f3593830ea32be4e9fcd6760c74fd36f9051d8e4e9fcd66220a5da34bd275274ecaf4d456d3a5b97aa38ebf4254b77c94a94a6a90894a6af53f50d2f54656d5752e3b390bdaa96a9694a82aae554a541496ca42e703354e64f1b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1094 : CS (state 16 0x79359f4fe67b2a0cf68742da32a974da3d27) :=
chk 6 4 2 3 5 8 0x23afd4153905ba0c416369fadc3490a0a9a8a34151e2f6cf0117a5a84fc35491819aa9301475fa40529525354c636bf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1095 : CS (state 16 0x79359f4fe67b2a0cf68742da32a974da3d26) :=
chk 7 4 2 3 5 13 0x94c14871015c9214157a22d0152850c8c837aa6c14d8ec151923b0152a1a0caa526d7ab3080a6d7a5aafc3d63a12a5bbd50d91bf430cee59852d1f4348ca7acca7afd5b5bc6c2948ec6531435153d54623335156f54552a829191398ca1a2dd297a93946e62a326a8ca5a8ac84969eb055983f90ab92770124428cbb9a90d99bf4215ea96a665cadd7f17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1096 : CS (state 13 0xf26b3e9fccf65419ed0e85b417311) :=
chk 7 3 3 2 5 13 0x7b9a92e4aaf4b50bba282c4754aaee9e13655d0d2b28b374bc27c7b4b885439394ae5e4fd2f4ce6e474ab2cc835bd3d1609b2fc774b98e13ab19ba4e9790e85618832fc41a1477176419215595e4e9d56b0d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1097 : CS (state 14 0x1e4d67d3f99eca833da1d0b682e620b7) :=
chk 7 3 3 2 5 13 0xbd2742f4cd9f8414b29b90c04a1a468a9566985e91b3f41c34b313b48d669ba5ef520a5e8a6aaf395252d11f23abf69a86334bd59d161a17a549d6328a893957053f54a286ab1598eacd2f7ac5c5ea2a22c4591b5faae9b83aa2d371d26ea1ce61b33 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1098 : CS (state 15 0x3c9acfa7f33d95067b43a16d05cc416cfd) :=
chk 7 3 3 2 5 14 0x1032ce9f1d287234bd2708e9764fac57e528a509158a152d59c5d3717a52a4697a363ea4e618a52344aa5e9b97e8f8bc0424f4f03fcd45d1bd2a254fa46a728f12e3ba46855889987161847a7c8d8bcd5235ec340a51bd664ed56850b1475055da3e2f1f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1099 : CS (state 15 0x3c9acfa7f33d95067b43a16d05cc416cfc) :=
chk 6 3 3 2 5 14 0xbd2fc9b23a8f4b422e8b8e8808ee8b5e48d4d96604fdb4d3aca6b370ef5720a59962b98de5597630c619fd7f17186559672747c345261a08f82c356b1f14b19 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1100 : CS (state 15 0x3c9acfa7f33d95067b43a16d05c2fdeab7) :=
chk 6 5 3 3 6 11 0x23b03041a167e4ec34ae94920d0126d6697a1a34e6e8b1032cd324b8a5a4e915188516691205420be9da4f1d2053b170a1a2e0693a5eb5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1101 : CS (state 15 0x3c9acfa7f33d95067b43a16d05c2fdeab6) :=
chk 7 5 3 3 6 16 0x4c6ba96a969909558cfc649624e92aa48951624ac0c66aec9727d3f9a93f25e5a23ac325667171466992b3704c8faa34f96228c51a649d525662c5294ac9c9a8978e94994919a185da028759887133038f89ac0445c7423ab1d3d3b50e6a94c0c23d16a192e489873f26a25a76bb4ce2e28c51903032ce4e4fd339bb548b851d6c4da55494dd3e40c2662e9693ea32d60212a45c5c45c0c14d2b0d2c5932f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1102 : CS (state 15 0x3c9acfa7f33d95067b43a16d05c2fde919) :=
chk 7 5 3 3 6 13 0x19a98cd4812562860645d565d92e5189fa6e97cad016188b2ec6f20536d546c6aa8a0bb9aa9b4f2d54566c446a888a44b52759a8aadc56c974de6a055a2d8656d2f3f266b28c35acde2209d9fa2c2459b1709b1c53a58942d52d56f1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1103 : CS (state 16 0x79359f4fe67b2a0cf68742da0b85fbd23101) :=
chk 7 5 3 3 6 13 0x13255cd5fa82a5a26ad526abd8ea444de9e4b91d4c4b7116b32628fb0e22cfe9387f46c8b4aa8c978bb3428e6e5b88da42b745a5e4ba6c19c8b0559aa652d5e829e36a64a19ac5c2cd7b27475aa4746aa933717b2d8d89ac5c9aa96a2a93274b5fac324e4354b97a362853120693a96a8a7eaccbc98c6d9a1869f9263ab5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1104 : CS (state 16 0x79359f4fe67b2a0cf68742da0b85fbd23100) :=
chk 7 5 3 3 6 13 0x1925dcfd374ac21c859f96e7ea362228da564e4cc7ea562e28c8b10e3ddfd2b9793327e99bf464c445194f64c6d2b4be6ecd12734e2208522c999bc6c97bf42148f9ba7e97c453e23d2f95946c313f49c5fd9ab74194d13a53e7e5366711054a8c8f619371b2365194247b4e6f1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1105 : CS (state 15 0x3c9acfa7f33d95067b43a16d05c2f9ea9b) :=
chk 6 4 3 3 6 12 0x48c954bc22d1dae94661a67371154768615e52cdd46998404f2475473761b1c132af4cdfa9f15e2ec57956c76acac5798e264c34ad236a85250148eba8b5bacc5782cc95abc35471f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1106 : CS (state 17 0xf26b3e9fccf65419ed0e85b4170be7aa6966b7) :=
chk 6 4 3 3 6 10 0x2bb1d48d01091a4a746688ea14915191e11236c754a1471d50837d6d3b1711751902116a34048717d0a3693a99 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1107 : CS (state 18 0x1e4d67d3f99eca833da1d0b682e17cf54d2cd6d27) :=
chk 6 4 3 3 6 10 0x12a4e94a8ebf48ea56d50a54a8792549da5881669624c5494adab17256808404de41dad4f7ea729920ab5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1108 : CS (state 19 0x3c9acfa7f33d95067b43a16d05c2f9ea9a59ada4d17) :=
chk 7 4 3 3 6 16 0x28cbba89164893257a7e53c91526964ecd44c88552452d22a32659329058d46762a34b9a83f962add2e7f1d0af52ca38f8bb56e932d04a95f4b9aa622a35d332162fda887957cd5294b53111e4ca0a58cfe3a26a5d1bc5894608e834aa9494a5a98a6576d51772b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1109 : CS (state 19 0x3c9acfa7f33d95067b43a16d05c2f9ea9a59ada4d16) :=
chk 6 4 3 3 6 11 0x959c95795e455b1679aa869c8ee14657cd450dfa9cc0d0ea5a64c72d440d2a4399a20c9558883618c363852495ab8d322d0f4f04aca50e9912b2690643b0dab3f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1110 : CS (state 16 0x79359f4fe67b2a0cf68742da0b85f3d534b2) :=
chk 6 4 3 3 6 12 0x2569bb0caf34c25441c5d2723d564bd3f295032ac8f21c82a0d86d516a8b8bb2068ba048eb1e3e2c481274952d448a2d1ea31391a6778698e20a5894643c7e06b7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1111 : CS (state 15 0x3c9acfa7f33d95067b43a16d05c2f9e901) :=
chk 7 4 3 4 5 16 0x13f4da57310a16a97a3566e5b836a5690b548fa6e26c8957a55335d11b4fc9aa42894c44ec8fa5a6e51c75055289114aab9229ba259a4dc4c9dd5e12152b5491255352f42f48f6ac763295c5c44a561223f6ce894ae2f2715e4c59a9b91f4d52348498c6cee4d6322947d4dc4cabd1b8e83db351d938cd116af95ad4a5a7295a6212d594c51d0771e5195093243abe6e257512be4e4c486cdd278d9fac3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1112 : CS (state 15 0x3c9acfa7f33d95067b43a16d05c2f9e900) :=
chk 7 4 3 4 5 13 0x428f6518872ba95cdd1693851b2428d0a9f4acbb8b84ac448890eaba4ea35ab3431ca7a333749c2249f8dc5d4619a952a49d7e810f4f90cfd17243274dc954ad32af0ee43976519312151d4c82f4959fa36c92ed169b00ee8345cdcc79f88f939fa4de36c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1113 : CS (state 12 0x79359f4fe67b2a0cf68742a5711) :=
chk 6 5 2 2 5 13 0x49c94a8aaad54d45464e9793d18e53d1c92c9d6617669a3c9f1ec8325cb388f0852c69e77a3a2cbb91b1c4a9429479aa4eb513e1ed3541a46a75c89d2d427d5691acc97afd870d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1114 : CS (state 13 0xf26b3e9fccf65419ed0e854ae20d5) :=
chk 6 5 2 2 5 14 0xc308ca85865aa3e9f8fa4c94a928a55664f1d0a54852f4fc9761962335212c44725482916404954ca4ad349d66f509aa44c329e9296a4bc9e3a47d3b49e32bf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1115 : CS (state 14 0x1e4d67d3f99eca833da1d0a95c41a91b) :=
chk 7 5 2 2 5 12 0x5fc75054d52514f30eb29a94a929dc2f9514d4d39790d4152933519494a59f91d415194954da7a9c202c32bed18e868ad31d0ab5c94f0d4669f470b95a4bf53a4a564a5809552d4a5688b9494c30c39ea4ad1829f327 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1116 : CS (state 14 0x1e4d67d3f99eca833da1d0a95c41a91a) :=
chk 7 5 2 2 5 14 0x17e29da211e53b454a5ac745fc34cd0a72c5865abd42c551294cd8e85f9dca734e5e29d8e2fc9d2c4cd344a53e64e0cd9394e4bd3bd085494ba89a653cbccd529622e6b4c9e6b1d068a963b293e51f25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1117 : CS (state 13 0xf26b3e9fccf65419ed0e854aa3f1b) :=
chk 4 5 3 3 6 8 0x9f59c3491404a51294f64ed109168976b9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1118 : CS (state 14 0x1e4d67d3f99eca833da1d0a9547e34b9) :=
chk 7 5 3 3 6 13 0x20a2ae3a4ecd4a514a2c49f5991722e47ac442a6a4695268c74a55584a92241ac423c6e8d2b2979eaa50ce875d94b2c4a73d8ab2ee0afd133a1a4a2cc9993d4cd3fa1a4a4baad398e83363a8292eab2c48791a5e1ea92c750525e2eb7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1119 : CS (state 15 0x3c9acfa7f33d95067b43a152a8fc6970d1) :=
chk 6 5 3 3 6 9 0x28cbd2752516e494b713afd5588d11ab73f5762dd2959bd482a522549d4a5eb271465751d28c9d55a5ea5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1120 : CS (state 16 0x79359f4fe67b2a0cf68742a551f8d2e1a0bf) :=
chk 7 5 3 3 6 11 0x27f172d92c4ea8c7a91e97b4c19325434618285ba647349d19948649574cd3ef5405318b899274cd2321e46780a4420c892a4de738e8a186f3992afd2dd4eab0d53f4a32659a11e4b8fd8b9293e89ac5e4a4b7a9294bc990b594bd50ebb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1121 : CS (state 17 0xf26b3e9fccf65419ed0e854aa3f1a5c3417d0d) :=
chk 4 5 3 3 6 6 0xa72ed25167050b366c752f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1122 : CS (state 18 0x1e4d67d3f99eca833da1d0a9547e34b8682fa18f5) :=
chk 7 5 3 3 6 13 0x14658932938deab0771bc995594643adcb508f2746481acce3da3a7358bf482add564d54b51a9c49d256a848a9c58c944fe971d2d6a593f171634fc87a5c8dfa66d2520a92a529194f4b698272a7266d7291624c9471d48c474b1b1c5d6eb303a9c4d39296e26a69c94b72f80fa3699d32264b14a89aa866752922fd0ee47b4d66bb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1123 : CS (state 18 0x1e4d67d3f99eca833da1d0a9547e34b8682fa18f4) :=
chk 5 5 3 3 6 9 0x51b35232f43f4b7234b5559471d13166a6a574a1b34a38e90e93acd2f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1124 : CS (state 14 0x1e4d67d3f99eca833da1d0a954797f01) :=
chk 7 4 3 3 6 12 0x9da4ed50cd92b24bd17b312a6a79253554d23caed9e76a2849c94334b55b9aaa7cee7e29c9fc6c16f3f2a4a392cee4f1d2e6938831258ea9aa14c43d56698a4eabdce2f35125485aa214a31fb4b8e819d9b1b0858ea424c6e686a2d6e3351d64858cd73b4984c63aa7d2e6a1facd4d4b921d772f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1125 : CS (state 15 0x3c9acfa7f33d95067b43a152a8f2fe0119) :=
chk 7 4 3 3 6 13 0x6acfc9da4f554a51709dad6a1d5e228baec99a629d851bf48f2d4bd129544e69dade86a7a6a4ec5d94255b554b3f49dd9c55a9e45c976a91f4329c544bd459330de239dade7e1d4a13369d3542a4b192a22aba866acee4f1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1126 : CS (state 16 0x79359f4fe67b2a0cf68742a551e5fc02310d) :=
chk 7 4 3 3 6 11 0x8d97641a3c4ba8c2659221d7649cb5215722ab6b46d3361c44889768d8bb978cea14479571123650e772520ca39392e2869946ca353c7455a362631d9d91113a538b99d8a78dc764e2228b264f54765eb7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1127 : CS (state 16 0x79359f4fe67b2a0cf68742a551e5fc02310c) :=
chk 7 4 3 3 6 19 0x1fa8ba44bb0b54ec7464976a58bb9aa769982daac8b24e978b758b24bb949290a32dd9a3eb24bb9883ba77253f414d23ce65aca686a794f9aa761ce6698c5ca19a6091a1a9f17a5cbc28c931468332696a725e1255b4b99fddd171cd169e9294c5564fd1734676b72869da6aa7c9e3a127a18a797c741c66a69a7c9aaee42f5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1128 : CS (state 15 0x3c9acfa7f33d95067b43a152a8f2f94f43) :=
chk 6 5 4 2 6 11 0x22e94a5e2949d8ec943268a928cda697a22cab9a846c8b8b87ea2cb5979474b25c484d152a6a92a7a08d45b356aab8ec04445064151127e93b3556404c98da5f0d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1129 : CS (state 15 0x3c9acfa7f33d95067b43a152a8f2f94f42) :=
chk 7 5 4 2 6 15 0x28c4e696a3c5c4598688cfc7e9637a93f80c9c3129784164a8325deb17435211f27bb5822dfa0c352a339747c752308f9295132447c066a4051d9cc5c26b013d58e4594669cbe9611d93bd50d3349d1052962e334b18ea1a8f5583348d8e99209f45a14955e855c9d6a08d459f54b010a38e845c049f2cca391927558b1698cd64c35198d89f20c8d92e55ae6234f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1130 : CS (state 16 0x79359f4fe67b2a0cf68742a551e5f299670d) :=
chk 6 5 4 2 6 11 0x1111234e5053250f1b1119c887abcfc889a60e711265560c31f5194f9ce372708b419475d91949ca8c941f506b9888b728d1b2d499015127aac96a79deef3f24aa7c9e3b43 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1131 : CS (state 17 0xf26b3e9fccf65419ed0e854aa3cbe532ce1901) :=
chk 6 5 4 2 6 10 0x30d190f54656134e77170a355e47274fc2dd51a38cd9f93f2aca393c745e8f514b7a99b5749cbd6a8344855bcec546968da7655c5c2be8b2eec73f24a4ed9ab3a42acc9e3b43 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1132 : CS (state 17 0xf26b3e9fccf65419ed0e854aa3cbe532ce1900) :=
chk 7 5 4 2 6 14 0x295464ea731d4f4b516a8e9214e84ed1b8ea4ea34848ea530552c9450d3b8e89dd5e462328ea2c8c90f435b820e3b3b2af230b991a3aa188ea95a24cade8e13a9493f212869dc75239382a92a4d4fe93d3c4764e8c9761773523aa8c6527a7c949d92323b4b2c6bb09ad2e3a4a93e5dd469e94bf452e3a07358bf4d59497620cbba3d0c64a4e6aa3a988489329d9471d0e6b1a1ade2ef5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1133 : CS (state 15 0x3c9acfa7f33d95067b43a152a8f2f94cb2) :=
chk 7 5 4 2 6 11 0xa32647b23a46aec3c8f6ab1628e8ca488f65292e8b24a3e84e9d48d5a88e9052c4f625d7b47458bb2f65e14b1d21e022c51d2948ea4a4bd6e4754a8b20ab57aae48e93a45c5ac75054bcb77a87527486a4b0511749af57231c951172f0f58ea37055290ed1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1134 : CS (state 10 0x1e4d67d3f99ccb83b0df2b5) :=
chk 5 4 2 3 5 9 0x3ea6cb716f452a43aa564a53982b14a117e57933514af15f2ba6c943de8a8da722d73187a670d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1135 : CS (state 11 0x3c9acfa7f339970761be568c5) :=
chk 7 4 2 3 5 15 0x12137a0a9746c89a790e51b24754ac4b9234ad1b44886cad294f542af26e9192e117051d487999235184091644cad23578851f48910ea18da7c5993e2268299c22e9e9f2a245a22973dd52117315091b48d2929ca14ad5f0f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1136 : CS (state 11 0x3c9acfa7f339970761be568c4) :=
chk 7 4 2 3 5 15 0xdea708b50a5c92a3651a7c50a625892f0f0d6878fa42c8dbf41f6427ea1e99933919233d23646d21aaa7a91cb5422844a6668d9334f236bf1524b9169f046dfa53508fa459330f9881ecde4193ea92649689e9756e4da847d92b5487c3446d234354e144874ad7e2527e8c6a710a9b8793e3a8bf29c5192e9f10d5bc3c8693e87a7aaf4c86f2b30f4cd62cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1137 : CS (state 10 0x1e4d67d3f99ccb83b0df111) :=
chk 7 4 3 3 6 11 0x10b48c6490692abcbf4bc2e4c599862d864eaaa4a9f43c6489197866a9c8b27a97878cd5f8928c697b1462b353f0313e5f89f3166614ec54950b57959545558782be0ac51518797ea995eadc964f2b04589eaaa1d229595551ca993997a8f2b48d5e08193a8e9d116b55f881afc832348b2bd3325d3f0d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1138 : CS (state 11 0x3c9acfa7f339970761be2210b) :=
chk 7 4 3 3 6 13 0x53464cbcbf0c53babd151465093a1dd212655ed11ee4152e51d396484f4dd475f8345324190e4891a7757c3453d472334943480a72a3a84a3a74912655eb30234858dc14af49d152ce921324693b05105aab140858b15908c9234971554ca0a46abe1a9f1053344f9525c89f93afd294bd2e1d490a644f9a3052c5290809f4c5284e620d3e265a228b5948d715355186d8c1faee4fc9d5f2b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1139 : CS (state 13 0xf26b3e9fcce65c1d86f88842a0b2b) :=
chk 6 4 3 3 6 12 0x284274b34989e93a3450d34d7d2353c3c5389d174675146f54926bf050d7ca78da6613a50d7d0f49837ccc34d7d2e91a7c5649346d7e24e1e91893afa2c8994f2f192918de7e98a46a1aaf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1140 : CS (state 13 0xf26b3e9fcce65c1d86f88842a0b2a) :=
chk 7 4 3 3 6 16 0x48cbd862a9cb923493284a34f94f1a56645941a98c94b4aad3c3798164cbc54a9e5ba5e8b13a3ca7e66167014e50f127ab94e9f91c84133aaa659a0a199a8291a15fa4cd2746c918a78da7d1a48c458cd9789f48ecf3387b4457caf27e6e4f6a624ec9151939a245c3c7aa4e4ba7d395166615f8126653c3c9f516470d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1141 : CS (state 12 0x79359f4fe6732e0ec37c4421504) :=
chk 7 4 3 3 6 14 0xa69257ea53034b44b84f90d5e96cac4a48727d8b2113a518831f4a74ba5a27a92bf54957c3420c4ad4262a1ea990850adc974ac45c3c2852295afe061527e99b2b2269089766c3c835985493293a7c2d4a1438ee1637ba66b72fd36143214f52e2dd471ad3e2452527c6b54c0c2fca787a072b978af27c22e0264854a5caf29e1e2334d4fc848789e509290f3474b8d64fc0c13e4322d5e87cae46d5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1142 : CS (state 10 0x1e4d67d3f99ccb83b0992af) :=
chk 7 3 3 2 6 13 0x1232770b2a485a443dad4445131fa96c8cf625b41456160df0b5987913b3c9332342c93c152f4fcac414b591a5685848d8a4ca2aa921d2589c84919fa97a0a5a8b72452f929054b437a5b4116213e7d5689f54923251469293646ad676f907acf54921e462dd2f03da4f115252321d394e95b3b929550f643a47274ed6b0d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1143 : CS (state 11 0x3c9acfa7f3399707613255d13) :=
chk 6 3 3 2 6 14 0x2fe1643a46954942b47d4cc978979bea69d90f31b14fd9e897cf60a0d3a7adc3eafd2f92be48785dc2d7e0bca5ebf3d34e5f2b12e518a3a9c9787acc92a5298a2213a69946a8c965f03 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1144 : CS (state 12 0x79359f4fe6732e0ec264aba24f5) :=
chk 7 3 3 2 6 13 0x24a94a5b0549c5496f2313e96c2c4ec2ecb392a664ba7e0a1575061e791634fcb54b34e462650585858cf494a2a92aa491a7e5f2b1494e54e2363ca7d2f4b66646d694e5495a9371535f8ee1773b4fccd392d61621d3d5243dc3c8dac693a7ca59a6b192e51cbc2ee36b525e2eca33f53f334b6470d12f929314e48dad4a6a734153d330b728ca7a69fb254a64703 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1145 : CS (state 12 0x79359f4fe6732e0ec264aba24f4) :=
chk 7 3 3 2 6 13 0x9097e9792b34d339e92f2ecd328e4a494754ce1a17651cee5a2dd6af9086ad52a5483b92a3fa1d4e4852d4356e14e6718abb1e50d4fc8d292427c8ee12b33868994fc2c95a06088adc9327d8a8a92aa72661a0b1194c58690d4ac464b27 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1146 : CS (state 11 0x3c9acfa7f339970761321f313) :=
chk 7 3 4 2 5 13 0x1295da563edb4989665796e62962cd0c52c4b721eda66c144cd2a5b85d95f2321c93142b76a8b16688724ca5a661fcaf22c9387add8b3d16e3e93248d2f29690a6253addaa21c93131a094eb76292f99ab491a8243a629993946c5454752cbbafcc5335b8a7c8d334e562fd17e2b415e957e95ab1918bf49887315332b65e18b3d1aa910de5f86f48cbf40d0e4d87f57a6697ab56f25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1147 : CS (state 12 0x79359f4fe6732e0ec2643e624af) :=
chk 7 3 4 2 5 13 0xcda3945314de34e4b231294b511494919da1c285064895a2856a2b53296c2c86828b057e93b34e4a859bc4964685a1d2a668a1040de6169190f0d4956ab10c53348d2b64623e96ced0b20c3f67a5698b233e89ca46fd4b545a08506473d2850d4c841a464b47566a5491d15a248c4a98a6a93654cee4a9f04fc8d8a869a24c96a46cd12d4a9a4686a659ab7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1148 : CS (state 14 0x1e4d67d3f99ccb83b0990f9892b99ab1) :=
chk 5 3 4 2 5 9 0x379f41d6ab33091a147d9ea9c99020d3f0b0fafd2de664aca2c8d4e2dd6b0d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1149 : CS (state 15 0x3c9acfa7f339970761321f3125733560b7) :=
chk 7 3 4 2 5 11 0x29e1e4fa349722c999168d9a212332a9d3386a5291091918988919490e6f27e66215a240c9490f33116378ff2327a42a243450a7953ab44b91a40a1e25d068695ab513d448e24f61e41482a8ad14f9064895a99 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1150 : CS (state 15 0x3c9acfa7f339970761321f3125733560b6) :=
chk 7 3 4 2 5 12 0x224819234d9214a44cd332d85ab44c46f3f46391a9c31d0f4b94eb309744a1a16d4f51a894c88f89b9592121d4e8d1e52a20d035f9230de91891a234f4ccf29b1233abf48d90651c2d5a53c91254a75987d4cc185054cd1aa746d8a9f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1151 : CS (state 13 0xf26b3e9fcce65c1d84c87cc495ccc) :=
chk 7 3 4 2 5 14 0x4cd1b3797e4cc2d3b10b5f9254f65e9304cab4bb4ac8c0f2a093292916ad2a46292a6a93286a4abb91891aeca92b66631460dfb23819254bd0b49a7c4cc4491abb27d8a27a92c8c92c0d5a4bd3211256906873dd0f2fd6ab7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1152 : CS (state 12 0x79359f4fe6732e0ec2643e1ab03) :=
chk 7 3 2 2 5 13 0x49428e9bab54989d052710f459533317e90921495514f925485295b826c8b5064292a7c495552c98ab77a824ad3a297b99ade26245332b49716ab724a31a7e4f2f1555f92e125489fd2f4cc59b345ac9d6e092de4fa59b353f11092a3288ab4b198cfd2eca7acd3e24b1f2cd6e0d326d33214952928259addea07ed3cfe99a7cb72d64f23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1153 : CS (state 13 0xf26b3e9fcce65c1d84c87c356052b) :=
chk 7 4 2 3 6 17 0xbf131a096a49d7e2fcec63d3b51cbb2cdea51d3b6693b51d274955e07d49676af4cc2669b49ea69d966cd88a7c1522aaad9084d9537992bd4afc4d272f0b17a9faa6a621be260c559d294053d57a6297d8c8f8f5cb9fb4b15e56dfb0f27751a089b4b4c714e2552d57b14142cdb1d4458b4e4a1bc97514af5ac8c1ec6f1369549d7e54a3e5987a9666f578af2a56a2b466a2293a56670b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1154 : CS (state 15 0x3c9acfa7f339970761321f0d5814aa430b) :=
chk 6 4 2 3 6 10 0x15e69ab6ab4f19b2f09321e8aa4a03270a95a8cd534a92cd33310adaaa632d1494152a2629b3358f33 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1155 : CS (state 16 0x79359f4fe6732e0ec2643e1ab02954861523) :=
chk 7 4 2 3 6 15 0x5dc4e7aacd7caf4154513e5352d4f47b2655e5b9364f52d4442bccd458fb4d03e92a9fafa65765945da5a99899650b729d5a5dacf492c6b7cf6534f1872cd9a26d1951626578b793ad46998aa6856d264f4119a7aa4f33 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1156 : CS (state 16 0x79359f4fe6732e0ec2643e1ab02954861522) :=
chk 6 4 2 3 6 14 0x13d5549baf887a391aad89a66b727c9b94799a82266b754d9a93a8b0508d316269982bca7a6ea0a2cc72cd5a50a1f1317f335bca409949bd49b56817e4ba4d5a1e53ef515a4a98e4fb3496aee672f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1157 : CS (state 15 0x3c9acfa7f339970761321f0d5814aa40c7) :=
chk 7 4 2 3 6 15 0x13357c4ce4a8acec24f25455334fd4c8789da2c6f4cc56ac6999ee8fd4d6f290f5998b7404bb89849e66a5a8a27c93b1c9492c651516f0144ea72f11362a3215a4ab3493928b727eab1113e1bc9f4a54e27caf4a5313f63e4cd27123315051380813e37c944a6a28cccca6a9d9a27ccd5366293d8d01a4c8c3786f4be670b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1158 : CS (state 15 0x3c9acfa7f339970761321f0d5814aa40c6) :=
chk 6 4 2 3 6 11 0x2dd3b47caf1418d94e9f11b5ba4e47d5f2911b22cb725d9a13ba5a5a459ec9527d5e27e4f23056a849d2555e989135aa5b0b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1159 : CS (state 13 0xf26b3e9fcce65c1d84c87c35222b7) :=
chk 7 4 3 3 5 13 0xa24c95249aaa62c95150d348d5e22d72266264959a09d4ba04113969268b29d7694a358b2109b2e457d66cd929334958b032c296aaa2b4c5a2a4e4c88b09f45932cd03ca7c92afd9b3b1332799892a7523314488f25fb348d53c348988d56906aa866b1606302cd2bcbb86952b5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1160 : CS (state 13 0xf26b3e9fcce65c1d84c87c35222b6) :=
chk 6 4 3 3 5 11 0x16b0d3d87d1e53eaf1252be571304f9665622c4da1ca705464a99964f29f8691acd08b908b3a4d1f21d2a5989517e3bcce1a10d4ccfa4ac9d3eb9034d372fe8b3386a2a043d555e5dc356b0b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1161 : CS (state 15 0x3c9acfa7f339970761321f0d4884156f0d) :=
chk 6 5 2 4 7 9 0x12743c668bb43c9f46b442edea48d9aa711b49945106f52be464e64eb50b926caf2ee7669a472509726cb12649d10a4e9169f6694513a9f4e57333 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1162 : CS (state 15 0x3c9acfa7f339970761321f0d4884156f0c) :=
chk 7 5 2 4 7 13 0xb52bd2d106cd080ded3352e264b646939428fa348f99a7aa4657a7c809395ca3e9288d5085352d35bd4a12bccd0eab968853b34a15991f11653c3c9f4ed2413268a34b527420c9f57c9c5d893a7d0659b361612669a350b27c5893eb350636292a5a726b314b30b29c93e62966cd1a24eae49cc9c2bd425c96666d16462ce8f88b629624c93a224d149c9d4fb344be022753e9cae66721 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1163 : CS (state 15 0x3c9acfa7f339970761321f0d4884156c9f) :=
chk 7 5 2 4 7 15 0x2369190b90a5a93861656fd26d2149e4a247254cd4725a4dc2e1acd0f22e323545272be93aa325204fa24a7d434ea1bc754c8319bd231e4a4ccc3cc9c4142bd4116791333f525918de7d2667566ae4318fd49d724d92314750656fd57a5431a467ea665f84b3c9234c88345a7424b273f48b4e849c9531a168da663ca15ea1b53693 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1164 : CS (state 15 0x3c9acfa7f339970761321f0d4884156c9e) :=
chk 7 5 2 4 7 13 0x2a72b4cc54aed2734d13172266cd5154f12b3fc4cde434c74ac9d9ea5aa9e909bd5e1494acdf1311392b350d12f4f61ef549d4f2301a9fa953030d5784aa044ed5e899ea6f5f9332849948d8e59c2c369165545f95e45d1c9b15e91a0cbb86966870bb46d2114f2b4bc5465e46a4e4f4b39dc3dea2763da54468fa9290a7eb1c4a91646c34b35c84594e33cac958ce87b1e2693 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1165 : CS (state 13 0xf26b3e9fcce65c1d84c87c3522104) :=
chk 7 5 2 4 7 14 0x1bc7ab452147c87054a66509bd8e4b4cd68967291a25993e4d98e5159a4e96a2634d4b47345469a367b95f537aa644e9367a95f0d0a4aaac72cc59a8eb1893a7e572d7a85693e4dd3ba4b1e2a2a49f1154fb1d2f99a9e22653573154b64219a599524e92b55052f54c94d12f5c87951523525517acce1a2551908351d2b48d5e5dc356ab1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1166 : CS (state 10 0x1e4d67d3f99ccb833dd670b) :=
chk 7 3 3 4 6 13 0x1865b962474d18c91d898f595849c6495b3994a368ebd44765255c4cff4f1ea8692964858a74954c9561f4875a9a28f086ab4f54c91d1a53951c948d29d2844e8fa990e687245863dabc2c66a23335133317a84cb24ab53e570f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1167 : CS (state 11 0x3c9acfa7f33997067bace14c3) :=
chk 7 3 3 4 6 16 0x105445191922dd198ec4c8313720c4490ac909d4e6370182892a0294d7c4b5414c535ada6e4a69e489271b8ea222629130a7c8f558c745ac46267f17754e0a8ca521230d04ea44c71146482a83018d8893d5294b5012449d1528cc7626af29e7ca6a4766e18a94cf41ea86922449727fa3a331d496261219ec4c3164aaca7290c1519a1a230f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1168 : CS (state 11 0x3c9acfa7f33997067bace14c2) :=
chk 7 3 3 4 6 12 0x4948da57052369591d89b242463a1724ca3b1f05cd047b21c9947d1d0f82886882cacad66a5a8ec7c6695a244ad3f848c6e1f5f7caac2464a28f257c844d1b92be63a0ad8fcf48ec354512245848d7d0f2064b1166886a435f43d3a29c87c94f9629ea0ff5f099478f5a79a32728e3d4cda1c3c4759a5cc7e0ab7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1169 : CS (state 11 0x3c9acfa7f33997067bac9f2c3) :=
chk 7 3 2 2 6 13 0x31498b3451d39509393251210b312bcab668c943cab272a3cc58b3d0b68fab54e6631d1223a90f5a98a4e49b24d334c4a1a6f0f3245b90e918d89a96e9126418e3699ad63a1d65b0d13527a3eb150d9c84c96a50c4c98a8a41c3441942c5a39374ce3b25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1170 : CS (state 12 0x79359f4fe6732e0cf7593e5851d) :=
chk 7 3 2 2 6 11 0x334a104dd36b5335260e2cd126b52855626c4cb34b55bc349a85ba6c895a9423ecc4588ea4c89924c5aa6c8d2455619294d948b2d56ead049cbd3657844d7caf5592f2bd6e2ac9313649a2697adc4c532a92bd5b25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1171 : CS (state 13 0xf26b3e9fcce65c19eeb27cb0a3913) :=
chk 7 3 2 2 6 15 0x2d541b6abb310b72ad5f98b3426e6295b1442828ebf21e86932a4a72bc4c6be439422628b4cd2156addaa2350f244ad23e4695acd55845ab53313147d0e31adc4e4c953a1e99aad2b62cf499a7255abea98b0ad4bf29c344b5a3aa6b71929ca1eab98899cec29753569933d277398f953145649573b16257d1e570d0932be7616a56a2cb124254a4c22d5ab7a3a5725 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1172 : CS (state 13 0xf26b3e9fcce65c19eeb27cb0a3912) :=
chk 7 3 2 2 6 14 0x2570d42c6296ab73544ad5112b97a6c43cd424c6f97c2c2fc8f8da162fc8f95aac978918da6287ade1a15ab12d48796a9ca2296895a7b6354e1a4cd034ad53629114ad314e5294b55aab21e13943d0e1a96a0ab78fb343463626a66a722d61a6895a4350543e7b3b8f886ac468c2c86aae56af09ad7cb7868ab11b9ca22a390d9595b3b2dd5f25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1173 : CS (state 12 0x79359f4fe6732e0cf7593e262d5) :=
chk 6 3 2 2 5 11 0x4bf031d4d44cd2b4be3ac725e3d4c750e6a4be563d56e9089294390e052961c3c516562a65bb1d2109b54d7e3b1312961aba2a4ad9588f2a58e17f3330c50d7f45476270b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1174 : CS (state 12 0x79359f4fe6732e0cf7593e262d4) :=
chk 7 3 2 2 5 13 0xad8692f53e06f50932acb75455f7aa42b54d41b4b554e3607f89d1d37929819784b8a9b9cbd1953e0604ca0713aba9a97ad44bd5fc0bd642137c0c6e6ac331c8c94d1ea99a3a5287a7243d4f8e903068c9deb410ad7aca423c9b8198f0d15346d5263a9f1d5b856a3a5492a36abb0312924d5a4796a55cac2fd3b9996a1bd3b489870d17ea09865ac4d930b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1175 : CS (state 13 0xf26b3e9fcce65c19eeb27c4c12f2b) :=
chk 6 4 3 3 6 11 0x3d51d21a8296a5b457c3529b4a3b0b252869229344c25e87ab454abe1649a028fb542163a8784769a80d3d0f334af828c52bd016a8b94763eab (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1176 : CS (state 14 0x1e4d67d3f99ccb833dd64f89825e5513) :=
chk 5 4 3 3 6 10 0x325530b096f452d44dd6aa2c761a4ac453b0b564a3aa1a670b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1177 : CS (state 15 0x3c9acfa7f33997067bac9f1304bcaa251f) :=
chk 3 4 3 3 6 4 0xa1dacd11564f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1178 : CS (state 16 0x79359f4fe6732e0cf7593e260979544a3cd1) :=
chk 4 4 3 3 6 6 0x4064287a2d0308d90a1ec3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1179 : CS (state 17 0xf26b3e9fcce65c19eeb27c4c12f2a89479a119) :=
chk 5 4 3 3 6 8 0x434c581a9f11206a7952314cd2d50f888979424d8ea52c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1180 : CS (state 17 0xf26b3e9fcce65c19eeb27c4c12f2a89479a118) :=
chk 7 4 3 3 6 13 0x4f4c9868ec2c9ba5251d2f127b591e9aa5f4f8ec0d0f1865bc845795a474af0f55a95b5b85926438445028793c4c8df03097b34872be2287a2c5488b40d1f1d5b91123caf43d0b5591124e85a2296b2488d1c4dd4549c75a68adccd3597c7499c3d870d08b3025c88badcbc3bc9ca982847ccc99a06c09529a90d40d1f2f8e8adc1482cee1f01 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1181 : CS (state 14 0x1e4d67d3f99ccb833dd64f89825a9b0d) :=
chk 7 4 3 3 6 10 0xc34cd2525e5791e5fc9c5796e5392647bd44d9262be5f2b12b4993b2fc9b5596e15ef5274ad16e4595e9dad59215fadcccbf61c7423cbf9395e287279dc444da5e379874bd32578872bd6a15e4dad4d15b821c91478995fdfd570b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1182 : CS (state 14 0x1e4d67d3f99ccb833dd64f89825a9b0c) :=
chk 7 4 3 3 6 14 0x224b52dca94b51b13513b9e8faa995c3c82a6e85847dfd6724e47a5e61d3e0653d2f2bcc90934bcabbc9ee571d08f50d2f85ca42248291255b1c5cc861e24ec34ec87c84c7888898e92f0b9a9ec32dc8f16f2f44c76060a0aa5570543c2c72f2acc582a067b95c9416e3e92b277213daa4c7828b391eab4bc81a42b7242b3b0e3b0118e40c8985911475871903dc05278288dc158694a32d1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1183 : CS (state 13 0xf26b3e9fcce65c19eeb27c4c12d4c) :=
chk 6 4 3 3 6 13 0x172bf0fe47aa48da768fa4e25a4ebd4b99091a117018eadc558a9a571d4b53b63a6ad5068addea8cc2c24f214e60a203218ea320918caa616c3324618b73251d30e4311 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1184 : CS (state 11 0x3c9acfa7f33997067b40e3f31) :=
chk 7 4 2 3 5 14 0xfd059e0d9a15a998ea4a628a9a469994efd47454cb366cd4246ad254a77ec943094e246a766b14b55588eb3499bf4568569524cc6d1da9c948da3a66ad43c99a26c8d94b156ef9055d4d2f1355396f239289b244a32fe3ac9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1185 : CS (state 12 0x79359f4fe6732e0cf681c7e60f9) :=
chk 7 4 2 3 5 11 0x68d0454d56a39513556f3d244fd2be2a6ad5d56e9e8bad565e9cc944a4874c929629fa0ad558d115646b16c72927e7a25533062a555355a9cb12d44a889b1a666acd0c917eb75682dc9faaab5059e88d2b46695ab768a6a09c97e91b193ead9296b1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1186 : CS (state 12 0x79359f4fe6732e0cf681c7e60f8) :=
chk 7 4 2 3 5 14 0x21c0a7959a243b34b982aac9284eb34b9829322449d2663ab70d127cb76685ca8ab7336ef0b099638a0b3458c75295b8b70654ac996394f5389929ea719c87252d121f2555897c95515bb342deae2c4b724b3da8c760a5050125d3d28c51a6c524282994dc95354658e505330b54dc9437a449d5bb35aa2832520a5692e51a6d9323 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1187 : CS (state 12 0x79359f4fe6732e0cf681c797ef9) :=
chk 6 3 2 3 6 12 0xb54c66e97a3a5690f244d5285312d4099aaa44a721d1698ab56e5ad571318615d4f50e64c4c56c765f25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1188 : CS (state 13 0xf26b3e9fcce65c19ed038f2fdf131) :=
chk 6 3 2 3 6 10 0x10d3d493a6f2904ec9dea86a1e25e4bbd652b7037d055a50d372b61ac913329ec3b594d0f55bd0e1619a12f5729e6ac32dd4334e5f1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1189 : CS (state 13 0xf26b3e9fcce65c19ed038f2fdf130) :=
chk 7 3 2 3 6 13 0x93a030f13566a4f0b127b58d514e99c950b4656f1d0619635bb34ab087b0ed65a5415bc764b0523a23ad59295ac90c392c4444d0e3d52f12f8e8fa36b5495a4efd08ea748b8686acbe02475ea4dd278cd342769a97c45861ea86cbd0b0d54150d3f5112766627616c34f890cbc49d3744cff0521a56a4ea6c444069a3d5015a59744cff1d2c697a5299a868c83264f0d4a5199bc2d6e97 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1190 : CS (state 13 0xf26b3e9fcce65c19ed038f2f98ef9) :=
chk 4 3 3 2 5 8 0x474568992441c65e9b21d255b95713 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1191 : CS (state 13 0xf26b3e9fcce65c19ed038f2f98ef8) :=
chk 7 3 3 2 5 16 0x10544c5bcbc51ca742e4e97a26d305065e4bca5ea86a3a8c885a3af52522a2cd28e3a90c95196a8b706d1a2538faa97aa5e0a09992a32b7888ad0de5466643e9e9294ef514f190a77ac35634d24aa39324352b82937475271a305444995b86f08f5bb449985acca7a22515494cd350a7b1c946acad0113f1912b58d51929aa8cd3d9a2664fc351929e4e26697c950d4ad198ec8c345199490d4ca3b31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1192 : CS (state 14 0x1e4d67d3f99ccb833da071e5f31a1ef9) :=
chk 6 3 2 4 6 11 0xc33345a8cd3147ed1d4e4f65e475312644a4f2cd06aab48d45a45510ad334b53165e7ea6d6e2675f13648adc3c96ea1aa2a755c4c9f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1193 : CS (state 15 0x3c9acfa7f33997067b40e3cbe6343df131) :=
chk 7 3 2 4 6 12 0x66d1c13313a38a95465ea78fd99a5c19a89d651e99afeb713a46a4a7aa9ca7a6e9391d3f52e504fd475291e5215bc2c86a9aa0a9eac85396e9ba885dcbd2152c496baa6d3e6a1565bbd6162ed218ea5228ea5db54354626c9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1194 : CS (state 16 0x79359f4fe6732e0cf681c797cc687be26123) :=
chk 7 3 2 4 6 13 0x11d58e4b5749c9e85063a9a92afd2edea5064b4f17642ccf2b1ea8eaa23f5515884e923250c54d9052c69e4abd5921522153d7ec95010faf52a2a3c34a7ac637a52c5619494350193a9c24282d5d4d0c327cab82d252b18a7ecf5ea4d54d14d7a89ab26932f166509233d8084ea8ea8b0c30d2197a6a99a3ac986a5c20af59c99a94886b0cafa6d279e8a4cbd514e64a3d5332930d55efeb7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1195 : CS (state 17 0xf26b3e9fcce65c19ed038f2f98d0f7c4c2450b) :=
chk 5 3 2 4 6 9 0x9d3f52e16f054d64e13a54a5d43286b18ebd45364266c042cd21619375b92f19 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1196 : CS (state 18 0x1e4d67d3f99ccb833da071e5f31a1ef89848a14b3) :=
chk 7 3 2 4 6 11 0x414b924495a6e2271da3a22c3139274996190d3d60a27622a724a1773fb0c86d1c93a9d2b8288ca1b478ea7c57d3750cfe5392744e8e226ae9a261d1d25226a78e8d511dabc4cafa6f25948669634749622b7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1197 : CS (state 18 0x1e4d67d3f99ccb833da071e5f31a1ef89848a14b2) :=
chk 7 3 2 4 6 15 0x4f6a2958546af1394c142ac8b27cb77a9474ce271d0b70b72e6268b27e0a6acbd110b72a4bb9292e243590f64b8998ff2b6195650d6ea3bd49289f2acb72d5eb2724e2dc4cd6e539768992b360a25e524cd27047adcbb2ae0a58cf428eb72ee0a58d0cbfa66a19365393e1ea8b274a1a669b4b95b0d12f49d4f50d4e4bca8d0d335bc94668b161c663a2c45685ab0d1d44c96234d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1198 : CS (state 15 0x3c9acfa7f33997067b40e3cbe6343a5ef9) :=
chk 5 5 2 2 5 8 0x50ca1c748e91d5a922285aa4dcd16698a0c545b544b9531d21c4cd0e4dc955b13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1199 : CS (state 15 0x3c9acfa7f33997067b40e3cbe6343a5ef8) :=
chk 7 5 2 2 5 15 0x10d242244ad46d017aa4a3d61a43525938a3d0d5d554ab922699432b49b3dc34b3a862a3433d9a72519a53c063b4d27a1e493a8b471eac926cbb29a30d0526e7b1d86864c34f54e53d2a31d506025151d053d35634f63a43d9cf5929052b2a2c35259bc8c8ea529e98a474c52e60b1321a3d40a1a469ad1574a97a8ad3d4b586a64c91532985a4a4a466aa25a88d53b0e3b31 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1200 : CS (state 14 0x1e4d67d3f99ccb833da071e5f31a1d2e) :=
chk 7 5 2 2 5 12 0x2fe92a6e7ad35232462ce26bfd1c2cc7b85a0a92a222f2a2aa29e9330d21b0191885b45076f14d4948329e0a29d2529a92932cd2c63a266914748ca274788882dfd0185a628f1867a89ba1ac329d2521a92c44996688ea829bb0d259e8b30b68f285621dca0a6ef54960a9f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1201 : CS (state 10 0x1e4d67d3f99ccb833da051f) :=
chk 6 5 2 3 5 14 0x9dacd232fd310c9628fb4104ecaeb325448d2f57a7689b1c892fc31e273153daa2be0a991235ba62d1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1202 : CS (state 10 0x1e4d67d3f99ccb833da051e) :=
chk 7 5 2 3 5 13 0x344994cc579ea9f18e5ba6a4fa1a435627cafc5b89aa652b5797e09f2553263c14bf2ddea2cc6ac842ad5e5fcae2626a5fac4c92de1a20a869054695ab768c9c7a9a21ea869a2b721ece2a4a11ead51f448a268ca82b1094c54f55ba2225daaad20a996387d344af5153110d5ba6af54653e162c724c9f3d6572f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1203 : CS (state 11 0x3c9acfa7f33994f761c1e169f) :=
chk 7 3 3 3 4 11 0x93be5192f43457a508518e3212db3f26d3762cb4388793e94a5996348d334bd376894950921344b6cfd3762c1438a5e5c8974dc88ae4b1afc992ce7e26241a5af9235056884fe8a5f1a29ca8f3725c715ec344cc6f27aae988d191a7ef5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1204 : CS (state 11 0x3c9acfa7f33994f761c1e169e) :=
chk 7 3 3 3 4 13 0x18a5c8c55161a6f086b44eeaf25298a1a43632bf20a18b619098ea49a27a89986893c14bd3445b97a52b14a0a9a4bbd67e28a629ea52abd67392625b5375249fcc65a4847ca5ac52e68a345317a891344a69333f8682461a969ea971324852d41afcaf5984b8972fceb0d0bf389722fcea62cb57b4721a7a9314367e25c9cc153f6298e3149fc3566c9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1205 : CS (state 12 0x79359f4fe67329eec383c2a3729) :=
chk 5 4 3 4 5 7 0x14940ca48c959bd443e0ad14649ecc451df29ca0725 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1206 : CS (state 12 0x79359f4fe67329eec383c2a3728) :=
chk 7 4 3 4 5 14 0x5fcc41430f27c6f429534e58a2624d5ac346893659cb41669d2624dd353e9c8a7b14b327cbfa3c944384f61e4f28ef610e6f3b826cd250a1d164f537598abc3c459676b50d5e15f3d93649acc9babe8b5f93d56c2735b4966e56e82a4d7d3e4f464b2e1bca152ce6a70514d9883169a50c85aa5e8ac9f25ece60a415212f49b20a5ea42af1aa9f40e7a565313e4829aaafd265a40cb33e64b23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1207 : CS (state 12 0x79359f4fe67329eec383c2a349b) :=
chk 7 4 3 4 5 13 0x43c9993392a5a86a8687d34b58a2ccd7e87c441af5fd069f2fc80dad0f516670510f99a06a1a727aca48684e52f21c5a7e6393e5250d878908bd8092288a537b4e60631d21a1cbc40c8b809218289097a82c04416433913e5e7c98e598f53543aa0aa52f53e63c5271e92a637b55e1f23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1208 : CS (state 13 0xf26b3e9fcce653dd870785469355b) :=
chk 7 4 3 4 5 14 0x18b5929e1bd7f0158c629124fb253990a4a13e27ea6bbb1464afe221374fb15f214e509a25e9ac8b08b4e6422f4b9889aa9797ccc629724c97a9289ec85257cc4c3b9322c72f6884cabdf2244d10ee9729cb95e88097b2f2b2d12dc2450162942af20d16414a715e8b638828d552b14892848314e4054a7c899a8b05505a234452b15195e9ad3f23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1209 : CS (state 13 0xf26b3e9fcce653dd870785469355a) :=
chk 7 4 3 4 5 15 0x4050f17e3b97141c4441a1ef917e688bd344a187ca44453e6b0d72f26ea38c5302aca7b05809724c4f58787cb44b9465062a33d3d5454c5374b5672307ca533d4961f13064a1a92afc97a9c5f4050f99843df294dee264cd8e284c529c9781966415432863e62686c3c889a25cae69f07d284c54368a28af94650d3a87cc4d434661e4453e80afc446662672f80a86899ac80acd176b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1210 : CS (state 12 0x79359f4fe67329eec3832ce230d) :=
chk 7 4 3 3 5 15 0x4950a5b93a3ea445ba0cb596e26592314a94197c2d34f18b135cd3756d2244d73a3ac6096531ecb78e8892dc9964cfc9b91341a4a5ad3f1ed272dd1b8e992bf226297133dabc46ca63e9124d8b5c2ca5851eff6b18e6f1b495174290b46d6e9f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1211 : CS (state 12 0x79359f4fe67329eec3832ce230c) :=
chk 7 4 3 3 5 14 0x3888ed157a850fa40912418f6b5494b89022724097a48cfcbf1259fa6a85a368b8fa5ea7d0a244833d94f87b1423a858c93f2dd2d5c8b588726ee253cbf5597b3d13d9f9925ecb58a22d2921c992444e94a48aac55c764b13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1212 : CS (state 13 0xf26b3e9fcce653dd870659c416ea5) :=
chk 7 4 4 2 5 16 0x21681bd51307f89894bd61682a0c344fe911313f848d0b12d0a4091245cfc2da167f10a3fa0deb1d0117712a67e40bd63a489071913142c832625350592a43437aa321731d89c3c3464a56e329f10348c9f242793f9064da1f01 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1213 : CS (state 14 0x1e4d67d3f99cca7bb0e0cb3882dd48c5) :=
chk 6 4 4 2 5 9 0x44e829702da9a3f9171786a445f8fe9293e4ebe42e8e245a023d8f2195411ed2526ca0a7d124b4631452305 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1214 : CS (state 15 0x3c9acfa7f33994f761c1967105ba918905) :=
chk 6 4 4 2 5 14 0x85b38f71d42e7ead93d4953956c7b9184293a9cc8d21a1a9e272b914fa4cf49f8dbd49093993a06928a7a44c949c9f56e370d03fd0c489213d9324dc8d3b01 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1215 : CS (state 15 0x3c9acfa7f33994f761c1967105ba918904) :=
chk 7 4 4 2 5 15 0x89ce63a4b27c27df217e93d2d4f2c49b8ec944c5038ba169ca3294a7a09b94933671ed171324a67313129265039cc2c4fc9f4cc8c53e428ba624fc6e3a2631d45e1a216b14e49ca3646d318b8851b4892049f4cc74204998eca53af524a7ca527a842b452d47414e41be50b0d49519405223250f4949ca3696a4a7ac3562cd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1216 : CS (state 14 0x1e4d67d3f99cca7bb0e0cb3882da3685) :=
chk 7 4 4 2 5 15 0xf962c5c2459b0543c09d8ba7a5f21682afc8ba0a8727285d3e1e42c4a5524e53185d3d358e849d2592525314f53ef522e7ca8e3469e9b92624c9b156629fc92a3a85a0abf488689027729c2e98c9b17c18cb668936274b52f63a82a17374fc342a70f869472829889d9baa41febe9b8ec4c5894a5ea5319 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1217 : CS (state 14 0x1e4d67d3f99cca7bb0e0cb3882da3684) :=
chk 6 4 4 2 5 14 0x10f0a74e96a49936439052747d1943ba4abf21ca7489930d16a64a525e94b1315224b17475055797e4dc0429d524da161953d474a74a50b4d592f50732261a4057a21d6a4d5ea9f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1218 : CS (state 13 0xf26b3e9fcce653dd870659c416d1a) :=
chk 5 4 4 2 5 11 0x26a8694f1d45d274dc8bc049ba7c29506488f526ca58e8a557a1f131ea475138795e26d3f23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1219 : CS (state 12 0x79359f4fe67329eec3832c97f11) :=
chk 7 4 3 2 5 13 0xa1a7e55c948b95648b14bd13d4b58ac92e51d0814e952488691f48150c5ea454623b1327d1b4d4914c89fcd5054945b8a6a8cab6493e13eb721522c523ab54488e9924185aa6626428b594d439fc2c328c69b4b91320c4fe661574754c8989c744c8fac93dc340bd3ec751742a6a20c8b26d438688149d135158a4d428d57244aba3a1ec5102b54493f4748e91350e8a9a98abd434f719 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1220 : CS (state 13 0xf26b3e9fcce653dd8706592fe20d5) :=
chk 6 4 3 2 5 14 0x8bccd1b43c40c2c26d2f031314a43249926cab98887a86533d15d3a9434ca53257c9254cd294c4ab25a94b251d8b82863b3f8197b1308bd6c4d62ea1449332852e26d174d66301 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1221 : CS (state 14 0x1e4d67d3f99cca7bb0e0cb25fc41a925) :=
chk 7 4 3 2 5 10 0x44c2844dade7e98c0c2866681a373513a3d87b13ab79f8a32dd4798c341acb78188b898b7ada8610fa1ab7318dc5c56e6a4994d475465b8ab13fb5c760629eada263646d0fa1c1446c9f14726d224fadc4593ea38683d9168d85b5163b1327d6a22c9f20d8af9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1222 : CS (state 14 0x1e4d67d3f99cca7bb0e0cb25fc41a924) :=
chk 7 4 3 2 5 16 0x13f8ea5a629297aa4e4c49152d2786c2c94a6293c0c68ccc4151799c0496a428ca520f52d4c5516173150527465214a62e13d5166290a53137c90d4a52782d0c316024355b8e88296a62a4f0d4d51944d1294887bd4c90c956d01a68a756e6a96c5d4109d7aa1b1d2d490aa71311d8ba6b29988b5262265354b6861374d13e98a666e1333723b3189c35f31b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1223 : CS (state 12 0x79359f4fe67329eec3832c97cb9) :=
chk 7 3 3 2 5 15 0x1eaa52f48711d4151a5897a3d54aa70bd8d8f52440fe9192e44c86030510190a071d09737c35364fa8c8da1a1234fa1ef54050d8290d2c4a553e3a4354f1256898e81897214758693f050a5a7c7536b70adc7517a783fa471d9289c9ac1d54f9cc2c868c68b81fcd71792c756e87853a14b72f637131064f92512e44a4442d2f8ea6ca196e8326e9f868a396e8bd6c9e91d92a1a4f6864756f3f89a1f11 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1224 : CS (state 14 0x1e4d67d3f99cca7bb0e0cb25f2e1a313) :=
chk 6 5 3 2 6 12 0x8bcb50d3d47a827f414a6173996a7a15e48ce61ab712951e961164d946c57cc949ec3c2a7394c61b1b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1225 : CS (state 14 0x1e4d67d3f99cca7bb0e0cb25f2e1a312) :=
chk 7 5 3 2 6 13 0x10d414869ea43e0a435051ad6f4b045cfe5b28c77a78f948d312984fa6e2969f8bc34224b786c16b645c7f10d98a0a1fdf291c3e871b091c3e0aad9ec2370d14a5bc2e7215f4dd4f1b242a7a3294add2326691c961e1524360a7c97b3726482add3e05bd3d3790a1f331251f54b1b48d4380a6c8294b8b92320b5b14382a6d6e53e1683 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1226 : CS (state 14 0x1e4d67d3f99cca7bb0e0cb25f2e1a101) :=
chk 7 4 3 4 5 14 0x62b5450c8ea632f14f99b546aa4b23a5828e1a6a97a1e69e8b94c43ea62f5614362f438d8d555a9c6a8a2c85394c50d8b8b74c63a29e371312153e065e89b9fd2f13744d0daf9214353797a9e3a14f4dd43908998698f330a752c6e0a14f1d14a62af4519217aa2c7a92e5ec0c3fb1e4622cc740d6e535232de1e13148cb52f5aa52cdd3e9b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1227 : CS (state 16 0x79359f4fe67329eec3832c97cb86840226c5) :=
chk 7 4 3 4 5 17 0x19221e7255cf466855ce543505479ecc421d435bc3444a8f2514f1b24a9b1339f81fdf34f2a6a3cfc9b4387f25c9b5587d23489296832455f111564d8cd1573d495f21aa8327a7ab2553232722f845add112ae7e21a96a2d5f0b0c927ea5a9f395b852cab2be732d6a90d4645b992549572d88852daa5796e51d1e4b17051c35192949fa924da44a79caf48d8b79e9362dc9b91a4b0f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1228 : CS (state 16 0x79359f4fe67329eec3832c97cb86840226c4) :=
chk 7 4 3 4 5 13 0x94a669ea7ed51174a5ab2514a91a7e0f663cfd239292f1d0b4daee22dd32558872ad0d858a59489f9ee47391236a96f0f13f40cc72ae3a4fe4609f9ae4b1d2ae2e86a9c21b0b9f89faa4b727e4bc0cc74363a24ab787a6c9089b29d4b1b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1229 : CS (state 16 0x79359f4fe67329eec3832c97cb868402250d) :=
chk 7 4 3 4 5 13 0x9f21ea6cbd3950c4cc32666a34fcb78e81624ed6d4f25c741b51a82b248ea7e360476be9acc6369fd6e2ea720c4e4f925d2f1f31b2627cadc46922a30818a69d2048d649ed4e14e17cea41ce44dd0a9f43d36c5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1230 : CS (state 16 0x79359f4fe67329eec3832c97cb868402250c) :=
chk 7 4 3 4 5 13 0x4fe728793e9b09f43d5227d4f8189bd3c9f26aa2a9d7b1117a9a94717054c148ec2daa27f0b41482c851b15263a171d048dab3f82a165a829b5742c6d4a9f0994fd529098f0f13f63862aa4c787d0d36137918ad94f97ccd238eaa4226b69196e52a7c91842a953f1b29e0a6cbd3e90cde368ba470f11b4960a28d1ba7c0d4ef5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1231 : CS (state 11 0x3c9acfa7f33994f7612fd5711) :=
chk 6 3 3 2 6 13 0x4756657a2d1729c8907b2449b2be168b87c966cd2bc9b4a848c0d4f0d233251671f152244c521a4d95228a9eccd41489ee7e21a45b14ad49492c75f222d2513222d2a92a449b59c4cb9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1232 : CS (state 12 0x79359f4fe67329eec25faae210b) :=
chk 6 3 3 2 6 12 0x4c54924f291734895e9d85bcc69e99c6c15a83489724d9314ed4d2624d9f259d3e370d0f52e69e4da3699c641ee62d54ac51662449f313 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1233 : CS (state 13 0xf26b3e9fcce653dd84bf55c4214f9) :=
chk 6 3 3 2 6 9 0x43e629b3341229a9369523a56a5725098ab6a649a9e370d0919e9368da3a4742776598a929eab64b13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1234 : CS (state 13 0xf26b3e9fcce653dd84bf55c4214f8) :=
chk 7 3 3 2 6 13 0x11f1d6ac051943422e4da3cc56ac4cb90f521b354b4c510a9ac76368984d92a9398b136acc4215358d894c4daa7b0c58d844d16b74d45093a9b6aa24434b99f90d314091b5a761aad972898dc1464a0a0957ad3c49dea990733361a4c5294d5eb1708b9cd2780a6a38c749b8d899898152952749f7a8a16694745e3b1b19b2b26e4ab3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1235 : CS (state 12 0x79359f4fe67329eec25faaa16d5) :=
chk 6 4 3 2 5 10 0x1214a5310a4ccccd26e7e50d2b98cb51d10324d5a4d8811334de528ec0d2e12ea324c9b988f6f509b0a149936c715abd4866624d6b07 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1236 : CS (state 14 0x1e4d67d3f99cca7bb097eaa85b522319) :=
chk 6 4 3 2 5 11 0xb51d52918a17289ccd5da29335755b8e89326e6a0e2af44c9b5aaf48ea7c11b4da27334a5164a56ab7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1237 : CS (state 14 0x1e4d67d3f99cca7bb097eaa85b522318) :=
chk 7 4 3 2 5 14 0x1290aed855b2d4742155a4a96a1d4b526cf612289a8cb92cc44e8a4a972ad2762cc99a2a6b1d0b38e88ed16264aad57a11249d37a793f99d1420e8a4ad746695f356482b526972749925a9116a9b10a3aae56e04bc9e6f332541ed2659b3466906998f69b2e53f0d0c519b332665a0ad27d724d99b332d61b07 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1238 : CS (state 14 0x1e4d67d3f99cca7bb097eaa85b522107) :=
chk 7 4 3 2 5 12 0x52c9323690a6ca312d335214c82e5634fc9d21828cd948f92cd5ab720a133054a92d21a4dccd414a5ea4cd5a3d51313e9b4a5195aac4938914eccd44e8e20ad15343db140eab52668a96c3423d26b995871254389275193645ae5193353e1194857289ccd5abd0b351d1350d5196a523d4ad1277aa2690a8ccd998265ea62cb682c9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1239 : CS (state 15 0x3c9acfa7f33994f7612fd550b6a4420d1b) :=
chk 6 4 3 2 5 12 0x12dad9292c52da1a9eb34dca493b56d4353d3364cc40b7a4a8cf69b92d4dd4f50df252d434dd4f0b553e6f1d59840d2a9bb24b7989720b9a7a6e59c7499a7d370d17aa7a6319 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1240 : CS (state 16 0x79359f4fe67329eec25faaa16d48841a34b7) :=
chk 7 4 3 2 5 15 0x4b4b1ca50f0a38e8b1cfd49516534f08354c9bbfab6a4cc4599462f829ad11eca32a6c645a4420d491ed66ad94a5b43106314832ce4e49c47cc5ea1a327485334c4bd5c85c9065ac7536173314849ba1c344b562097a695a59bd65229af59894f2635b2cc51531a7a2c9b04d9c4ad94ad63b190a3848c5d93314ed2126e1a7a864d965b13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1241 : CS (state 16 0x79359f4fe67329eec25faaa16d48841a34b6) :=
chk 6 4 3 2 5 11 0x95a4d9a57c342bc7d86a672d4a422e3da9f3f4ce529893396bd40f6f549ac457a665c8aea67132e5474ee5abd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1242 : CS (state 13 0xf26b3e9fcce653dd84bf5542a2ed3) :=
chk 5 4 4 3 6 8 0x92acf3b4ac25daa5b84eadcad86a331d16b28c9898daa8888b5bc4c2768ec15315b89758a56b9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1243 : CS (state 13 0xf26b3e9fcce653dd84bf5542a2ed2) :=
chk 7 4 4 3 6 16 0x11d5ba6a7a8d64b10635925a1a4c19329485197aa029aa3a92a9e8b4c47ca62262f5a1a9f3b1927c94121a7aa2d6e21b4508b59cb6228e891116b311d45ade4a474628915b9313e676a36ac4c20b25589925ecaca7a863d5261924fc34bd3550121a9ac7444abcb913e6abd5464950117a49495868bd80c9c86a023153e5ba4acd16e4b53124d292553526a9f64bd4809ea92abd671b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1244 : CS (state 13 0xf26b3e9fcce653dd84bf5542a2c9f) :=
chk 7 4 4 3 6 13 0x147505532e64e41deb0510d44c753112aa3a3af92369888b8391b5b86692f4d3e488c1d3147676435079593f4cc7ca228eced370312782893be64a16ecd11e314b766c15114c43896f1d3d6362235f4753623a93a629981acc8f89fa6250a449b25e021217a93b8fb549d93b7aa8e5989fcee3b254ac9b8285196f0d7c8a751d1d26e22d3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1245 : CS (state 15 0x3c9acfa7f33994f7612fd550a8b2796ef9) :=
chk 5 4 4 3 6 10 0x9b92acc8d9164dc0d1d08b1ed5aa29296a9455e894a2c7b6685a97b1d4dc4c8ea1ad3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1246 : CS (state 15 0x3c9acfa7f33994f7612fd550a8b2796ef8) :=
chk 7 4 4 3 6 13 0x2636712142a071b041cf556a2c9b8197a50a6224a89a3f0309746e02bd4c63ad50f693892c7d0d9d95b1fc8ea822464e66ace3626d2747ca0c6c3d63a6494da1cee07051729d847a2c22d414967e9121aa32429b8982e519a6a8e360d532676a5ab5194944353d9dc751b12e9b81889a0725081a764aa0b3445a6d6711 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1247 : CS (state 14 0x1e4d67d3f99cca7bb097eaa854593cb6) :=
chk 7 4 4 3 6 12 0x4950713d464b588a0e92c4c46501939254453d898b58e9eb1b08ea4af989a6283a8c4ce0a466227cb4c15b433f87c9fd074584769a88a5c9591f3f0c988c1d313e60628692892ac507355434dbe440d3f3f9371132626262d5445a73b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1248 : CS (state 12 0x79359f4fe67329eec25f2cda707) :=
chk 6 4 3 3 6 12 0x24b4b07b47be4a3c145b9625697a6494b8fc8d2b023c8b9fc4d273457a2e61a0fb278288325a4ece4ad325ea13f7aa6295a3d330b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1249 : CS (state 13 0xf26b3e9fcce653dd84be59b4e0d11) :=
chk 5 4 3 3 6 7 0x47c56d37a5a168bc3422ead15a858693f29d176291d2b64b13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1250 : CS (state 13 0xf26b3e9fcce653dd84be59b4e0d10) :=
chk 7 4 3 3 6 16 0x8ed3d22bd3252786821d4f47af6327ac2d2324e8e9ea9f47c2331d03fa3e4fc5e1a29f0da6d157a2750147e0a14ea9c7482c342649f85a068c8d129d1d91d344f8f6a78995245f85a3e9d7a91308f19c5f9c93ef54151f52adc918324bd2c47a94a94d3e728b1395eb449f09f7aa661614ab714aab27e2ead12b86a468e80f5afc753927e96b70b7a5c5d4709e8fe4fa7e43addeb234ae0b25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1251 : CS (state 11 0x3c9acfa7f33994f7612f966d2) :=
chk 7 4 3 3 6 16 0x20e3eb753c569ac1a31f5b9ec9b08b8896b1073d65243a2c8fa6d6e19a21d5a8ebe45161a7aa3ac98bc4c41d9a898139bec7caf56c952d4d5f22dcb120f45828cd649018ec8c49a2f2b08f1eb4145d62147222ad4a5319fd2d234756e29717296f5445076482be8aad4151d4c887098bd6b6b72651187c2c7ca0a918f956a56415321fd17266162949525b130c52562685c3622ab (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1252 : CS (state 11 0x3c9acfa7f33994f7612f964af) :=
chk 7 4 2 2 5 11 0x15b8ba228ea944953762be49dc1c8e86acb52547517231a2444f92467c9aa713d56e9b1f24764625ac5254d18391e1aa44d6e4fa2c9916ed14d8d1136b949c2c5163e8586aa0c9b4ae2607752a4b1326deaab (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1253 : CS (state 13 0xf26b3e9fcce653dd84be592b956c7) :=
chk 7 4 3 2 5 13 0x91a26d523a989a60e6cd0a76ac764648d0e3562644d36ad026c4dade46cd056a6cc2a58f8f91aaa53354e356560ad4052b52a46d524a4699a869255694687be4225068c9362991648d4f1142e26c50d595a3e40d4e8b848a824d86f29c7726d4ad589a16f5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1254 : CS (state 13 0xf26b3e9fcce653dd84be592b956c6) :=
chk 7 4 3 2 5 13 0x5e92aad6aa0a912724459280a2e4588f45c3565a3e64a8888b2f55b134654ac50e647a1a3551f27291c4d8a20a89a3ad523d4e28481a1aa75ba4af50a298a9729411e975e94a95c2d059c91f4764a2dd4e08f315169294a22d4f1347e22b903794ed52b489c458a415729b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1255 : CS (state 15 0x3c9acfa7f33994f7612f964ae552dda6a7) :=
chk 6 4 3 4 6 11 0xd5415520439733fa5c161a52a2e7c9ac21a80a470545d728e883d2d237a848d1d9f9ea7f23e268b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1256 : CS (state 15 0x3c9acfa7f33994f7612f964ae552dda6a6) :=
chk 7 4 3 4 6 13 0xd6419294c52d85bd4bd4343d8831216acc54a42c9948deaad0d1859327ca84a7a4223e2291a6208b58c3448e8e8691f0510da79263fa8abd85ae42624461a912168b90798a955a10752ab4689aaf55090d4751123aa2c5ca3a3b252235f53d721292f5aa22e1688ab44588ecfc88c34a3af616b947c4c4ed29299072941858e54a5e81c94c94451756897a0f054457211e35c15a31f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1257 : CS (state 14 0x1e4d67d3f99cca7bb097cb2572a96ed2) :=
chk 6 4 3 4 6 11 0x3da0e9347c33622a09ea4c84351f2fa18f94c63e8ea6c2948341c20cd71f48d4611d88cecf924a6a97a80a3a27c8d3687c4c4987aa1a8f0bf3f48d0f4d86f24c919329b2b4f583826e9691cfe270b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1258 : CS (state 14 0x1e4d67d3f99cca7bb097cb2572a96cb9) :=
chk 7 4 3 3 6 14 0x8b83b4c20a42c1d2641d13435461454292b0d20f0569c2c9b11f48d462168b4d926246a0c2d051be0e25e21d2791c1c147278389fa5f3386a3228e9e14a43cb62644e3b0b0a30fe47a2e0e22c87899368fc440ef39898a38fa5f176992b44d4ebd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1259 : CS (state 16 0x79359f4fe67329eec25f2c95caa5b2e1a6b1) :=
chk 2 4 3 3 6 3 0x11943525 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1260 : CS (state 17 0xf26b3e9fcce653dd84be592b954b65c34d60bd) :=
chk 6 4 3 3 6 12 0x9b82c7cad14a0bead11ea312328e5aa5838d52950795a3f270f96284b53da0b14d19191e14625c4f10e8f96b14d1858a31460fe35a8c42e729762cb62e3e4ad26d1186c4c4da2647a3f1d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1261 : CS (state 18 0x1e4d67d3f99cca7bb097cb2572a96cb869ac178ad) :=
chk 7 4 3 3 6 16 0xa999a4a8994e28c0e29b8f9ed8f231214b9131079fa5f331ec9963c2c11f52b14df17097b1dea475274ee0288a2e9f24c9ea229d8f686a3a91849a771d047cec999c881a7c934ee3b2b4a52f045cbe3aa70fb1f09985c1c3e9331326653a27237a91308fd763a9488f8592b48e26f51ea6382661649a46f54ac1d4ac9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1262 : CS (state 18 0x1e4d67d3f99cca7bb097cb2572a96cb869ac178ac) :=
chk 7 4 3 3 6 15 0x14ac51364094a13f7ac153e43a228b895c5e260de4153e43cbd474ed1342c25627d4e4590ef582829cdf2383a2222e168b86f23d4789b1552d52021168ba26d523e89c441cd133d8de43947071016aa0e8891789a9d8ac9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1263 : CS (state 15 0x3c9acfa7f33994f7612f964ae552d970d2) :=
chk 7 4 3 3 6 15 0x39a9cd1020e6ef514b0734676a30875693e8e87aa3a3d89f9188ea76a2c8c874cab5aa4757a9b04e63ef9344f501bd8aad1eaa96a8ad649624057b1748c935183e51156a1d0f475234dc4c13e86a6e6628c3552651ac426e8f44d46ad26dea2830721e83b54bd0ad4394713629a30b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1264 : CS (state 12 0x79359f4fe67329ecd383bd6170d) :=
chk 4 4 3 3 6 8 0xaf9597641946c32546195a4a966c9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1265 : CS (state 13 0xf26b3e9fcce653d9a7077ac2e192b) :=
chk 5 4 3 3 6 8 0x27f332bc5992a25a49a552fa0a66c91424ca5225a94cfcaf2760a0afa6b442369aa92e65ec3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1266 : CS (state 13 0xf26b3e9fcce653d9a7077ac2e192a) :=
chk 7 4 3 3 6 11 0xc33247d264ad12943a2682d3c82a2444d5a4bc9791e89ca47d648528f6ad24ca90fac99993f61b1c94a463e99229243922a52529d2b449e929fb26825854f13a56adcc94cacc10b3f4c92f2fca39492d4cca348d2f8287520d055284890680d3420eaa2eca50513147c8f20d3251889ca5428d10e8295228e3fc1487969294e46b3a91a20b4d07f9fa8f2d41a956ed1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1267 : CS (state 12 0x79359f4fe67329ecd383bd61523) :=
chk 6 4 3 3 6 10 0x23e5db44b343429d452bc8b959769cb0c1be429595e539764ad012ec5da9c95abd8608b569432124aa094e8facd6ed50fa4955e0fe874bc958182b56ea74cc21d3353936c386a56c9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1268 : CS (state 13 0xf26b3e9fcce653d9a7077ac2a452f) :=
chk 6 4 3 3 6 11 0x242a528e9c8914850d4e4a7a5adc44ef663a1a4ab242a44994a97126af23cb929d872b0c326e4a0c32a5364ab2435ab58e10e6196f25818a097e5bab6424953d26428b792864a90b0e56d5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1269 : CS (state 14 0x1e4d67d3f99cca7b34e0ef58548a5cc3) :=
chk 7 4 3 3 6 11 0x2bc8dcfc4d95250a7f0325ac70af4fd3d5093f4d94f212fc9f97e4785db453f4e626404bb4e642869334fc4cc995daa6d11924293b0d0a35c977398d8a7274a515986af615268d6c92a9c26ca5adb1ebf3f08b378a7434a5af9324ea3ca29a24798e86abe5705 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1270 : CS (state 14 0x1e4d67d3f99cca7b34e0ef58548a5cc2) :=
chk 6 4 3 3 6 16 0x5397e478af23d3322ca72fe52d52b6166bf44e4a909212cd4e44d3f4596b22cbb05ca96826a93a549474e6272528f2949c4ea4f2107ba3a7b1f0b33794e468912148d689331b4360ab7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1271 : CS (state 12 0x79359f4fe67329ecd383bd17311) :=
chk 7 3 3 2 5 12 0xa521a639667b2150b2c2b6a0a8aa7a21a9cc2d2b056c353923e8a91a2e668baf40e69cc34b323c8295a2b64b13458a0d1616b717624f4d21656514be2450b51caca1b2b14e3daee5e1230d40c81aed2b4788aaf43ea1a47cad7ec3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1272 : CS (state 14 0x1e4d67d3f99cca7b34e0ef45cc420ab7) :=
chk 7 3 2 2 5 12 0x2a49d17e3f9268b17a639a22a49d2f61614a3ac4d169281351d494e6368f04693b2d4894128299a7f4f516022949d49e4a9e9071f0975e91f49c9fc05214e9254e54ab32ce9095f4be9e4ce4e22ea5e16b30d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1273 : CS (state 15 0x3c9acfa7f33994f669c1de8b9884156ca5) :=
chk 5 3 2 2 5 10 0x56cb346c8f0853e91e59a668fcac5ea56539662f51e42e3e830c3639d4bb (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1274 : CS (state 16 0x79359f4fe67329ecd383bd1731082ad948b1) :=
chk 6 3 2 2 5 12 0x63a1a45a4a8b9672324e9294e18e7d2cc45c5d252363dabe4739125918b31672347d0d42cac57aec3e84b9bc7b4963e116855994f470fa1ed2b868912172b19e4e93 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1275 : CS (state 16 0x79359f4fe67329ecd383bd1731082ad948b0) :=
chk 7 3 2 2 5 14 0xa3a452b10d2cc3fa1d168dc5c2448323c7ba3c2c42cbe42d2e4390151d2f5153d4e55e59c9759848d3d2f19c7f458a2ccd3695c8c48a724347d9591e4d868c2e4e93086a8d2b5e91a41897c353607b37c049120c99a6c20c4ea167f2b256489372f4b8959f495c357e4347508549a6c46d2b5ea751e152c510a9d25680a348da3d4e2a576c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1276 : CS (state 15 0x3c9acfa7f33994f669c1de8b98841216a5) :=
chk 6 3 2 2 5 12 0x7f23c6f2490a3aa565697715083a6a82988ca97c8f56a5620c8bce53f4ac17d8ead47e5abd15a45cb321e925e92afd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1277 : CS (state 16 0x79359f4fe67329ecd383bd173108242d48b1) :=
chk 6 3 2 2 5 11 0x488fe459464a9f51f2cca783aa14a6a46348eabda288b90e3dd652b0d045e1a5e90e85a28a2a5b594abf42ec75a6a820de49c5c468ea3e8db4d5055b15 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1278 : CS (state 16 0x79359f4fe67329ecd383bd173108242d48b0) :=
chk 7 3 2 2 5 13 0x4cc30e8b238683fc8e5a2630d4843452a3acb4a790e5f9274521a4b50d51b0eca07923d5a5792b4e4a34b4ea59d144e5234ae1aa7a5e8512e4795ec5a68174b33d9269523e3faca59a474513949a46c5a0846d94a79f49514f2a6ce75131258a09ec8d5b8a691e3e8e526ad4ae2abd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1279 : CS (state 14 0x1e4d67d3f99cca7b34e0ef45cc42090a) :=
chk 6 3 2 2 5 11 0x4cd472ec53a7f1b22a7ea1b2b13abf1662974724d3396856d153153e2a48d3386915086afcb3a2a625165f4d5065616e43d3c52cc636bd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1280 : CS (state 14 0x1e4d67d3f99cca7b34e0ef45c30d7f01) :=
chk 5 4 2 3 6 10 0xa995916bd048cb58a24ea94ea7a484b2c9d7aa2c150318a4953a265fa5648acc57b17 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1281 : CS (state 15 0x3c9acfa7f33994f669c1de8b861afe0147) :=
chk 6 4 2 3 6 12 0x46d114a4ce8ba5a445223ab14bb81d4d29d7c8853162efd092cad4e969174b5021d4a126516d508e8d8fd4548ccb4ea08fbdb1656515293453d4192b20e62bd (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1282 : CS (state 15 0x3c9acfa7f33994f669c1de8b861afe0146) :=
chk 7 4 2 3 6 15 0x891cc4fd334de170d17b82d4c2860658d274b5f211b689f25ed560a868548bb3f22c4cd1729464554599f9170d859033e4bd2070d888284c5a2a630b4962e91094b15a2071214de9d2654e17493265424a4f9265162156210ac526552355291ab15409294545791e4d926c52b3315e8f941442ca7588a782a161a15253b1445a4f252f6bd11e99c36232b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1283 : CS (state 14 0x1e4d67d3f99cca7b34e0ef45c30d7ca7) :=
chk 7 4 4 2 5 15 0x3248f4ea9af909b21d2128c443262228c9b2148f21cbb7ccf4a52d68d064942c57c91a978994cc979632b46e2e45d2f23d4afd0909b69a9e88124c8f2268521df248d2b46e2e12157c5e02d525e1631b4bd2b8ba23151324698e23c4953964a74710fa9592249aa48d62912121469ac8f14d46b1446a95a30509090e47946429231127a5190af917697a57170c93891e2567123d3948c158b0d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1284 : CS (state 16 0x79359f4fe67329ecd383bd170c35f2998a8f) :=
chk 6 4 4 2 5 10 0x294bb13957cac50946428de528a382b448d9250a537d1cea64882a94bbabe5626d76f909790249cad4f578a15dc344bd115297703 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1285 : CS (state 16 0x79359f4fe67329ecd383bd170c35f2998a8e) :=
chk 7 4 4 2 5 14 0xbe488770de3bc2c3ba2ce21dcf621c7b4daa47ca2e97aec3f4be37827e573dc4c3dc152f4da942f4778592120a88c34f94da8c978714383ba5e431ac484713baeeb6123bd9ed2f4fd470b24690ebb45e264bc6b24286a6e519dc28c779b859a3c5c2ecbe35cfe161dd534fc90ca4f9415172169bd652744c938d88d1bc22501499ac4852e48a0a359127744e56af (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1286 : CS (state 15 0x3c9acfa7f33994f669c1de8b861af94cc4) :=
chk 7 4 4 2 5 13 0x11e41a628d454a32bc22c854551e24c97041be60a3aa4482a2a415453ba6449d2b85a368f57af4358fa86aa4a1246aaa32988aa946bd86a52968adbe50d92a7420cfa4b8de478c724caf23d1728e2a1ac5f2aa9590a8326628d27236168da3e0aa5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1287 : CS (state 13 0xf26b3e9fcce653d9a7077a2e1849b) :=
chk 7 5 2 3 5 13 0x13f40d925697f134c44bcfa2b44ab5462be58e8989950525243135784965680b544acc50b0d14fd4055ed5a0a66bd37c8c326622c4a55393113f2ed670fe26c597a1c07d264e6d543486c16562f4bf17e5d97a48656d598a6693 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1288 : CS (state 16 0x79359f4fe67329ecd383bd170c24d4c54abd) :=
chk 6 3 3 3 6 15 0x10b3e5174ac48a56c706f8b81fc7b2eca32b9265f85ab491a2e858de872168334485a2e0bf0b56adc47d0656acc2ef2d8588fa9f0b22d468f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1289 : CS (state 16 0x79359f4fe67329ecd383bd170c24d4c54abc) :=
chk 7 3 3 3 6 14 0x12a90a9c0d64ac2d231ed5a1235694e6f24e56c7085a2ec756906b321c598fd4948762906f906f1f52e2064aa5d2524c8f5686f45c399fc8f21d6604aab62a92c5c46e4b233e54ec91174aa265699507e4ca1d4ebb12d3f485a456645517484368c7978a190b555a40d76b7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1290 : CS (state 15 0x3c9acfa7f33994f669c1de8b86126a62a4) :=
chk 7 3 3 3 6 13 0x25f0d25ed54ac5e862c87b596ebd3261a4c856e754d4b5ab0b10b1ad7a2ddaa6496723048d7cd109d48afdf2176fd31539324bd976d54ae5e234ad4545f843dad325bb541a3654bc6a9a2915b915645395968ebd12295ca42665ac9858d150525326462fc5f94e9121cbb11a56adc5d4acb155f5157a5b95f6acb46a8ad5dc962f13 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1291 : CS (state 16 0x79359f4fe67329ecd383bd170c24d4c24f2b) :=
chk 5 4 3 2 6 7 0x20b413451f282344bd9fa9a8f0a0e1f1e264d137abcbb8debf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1292 : CS (state 17 0xf26b3e9fcce653d9a7077a2e1849a9849e5523) :=
chk 6 4 3 2 6 12 0x1454b53d4b9675055ed54345e9194f52d14b335052e4394b0ee639f55ec509cbe4b75e880cb5335360aa2a1a56b443555a808345f2a79ab0b52cc957acc2deb631456c3636a7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1293 : CS (state 18 0x1e4d67d3f99cca7b34e0ef45c309353093caa450b) :=
chk 7 4 3 2 6 14 0xfab309959a842f6724cd152cd9296b1429e994ceaa4fc99d269a31cbd2cc9906396699aaa924aabc5e9521bd667d8a8a4d065aad13f485458285167f4196c0415f3f2cd672dc9fa957a0b3a965a80aaab70b724eca9694abd828bd2fc5784191ea524d6ead8ab44438a4a72b1324b79982dce256a7248af5a30d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1294 : CS (state 18 0x1e4d67d3f99cca7b34e0ef45c309353093caa450a) :=
chk 6 4 3 2 6 11 0x14f1b4cd5b059c6e7264be4538d12fd1f2cc7b4895e3454b0515b2664a538bfa9c44414a9b54f9a58c53e4a13d886af4579525e8bd2552681b555a1ec82a7b339c94b54d032b5932f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1295 : CS (state 17 0xf26b3e9fcce653d9a7077a2e1849a9849a2723) :=
chk 7 3 3 3 6 12 0xad5252b12b1f35b1617cd94c99cbf4254d5a48326828b88b1bdab495692b35495b25016284ad5e8baf5a32d10159852497aed2b5e94b2d6892922f3962c14599625b8a0d2e8e2c4d529cb75d941292d5568ad524c70d2b3648314ad529626f95c9453cd5325661f45eabc6f2965da72c57c857b54a2992c5908d52c6573d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1296 : CS (state 19 0x3c9acfa7f33994f669c1de8b86126a612689c8a2f25) :=
chk 6 3 3 3 6 9 0x505395396e57b24a895f4fd6ba38b7d1d7b9ca2c315925884b5296ebb063588c531cbb528c52b4954bd932b (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1297 : CS (state 19 0x3c9acfa7f33994f669c1de8b86126a612689c8a2f24) :=
chk 7 3 3 3 6 13 0x51d118ccdc5857f334bc51e32a4943294ac28e99a2cbb4bdaa4ad2f9cbf45e9925b89c9622c567495682af0b9c97695af5a2256bd2dd7e50857d245697695accbf02b51371a4ac2a16a885ce4bb4ac57b549fa9e28d5ec962cb4294a34ad4721d664e5332fe02113334acb34b5a24cc9fa82a7cb4bcce58b05 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1298 : CS (state 19 0x3c9acfa7f33994f669c1de8b86126a612689c8a2d0b) :=
chk 7 3 3 3 6 13 0x465624856e1f57b332643f666a125a8082dcc99fa5701a0a9e8c94f50652b30c93e96e528a2a32aa94a8b17e47a5e2b9f57a354a4a56a52be5235490a56354bd3e85bc54bd52a8288923554cab45e83e91e45af682a7822d7b55117297c85eafd4f25aaf90894b24bd27e5fcce56c50915190e28c7b4a52b579154b44895e94c156e17b2d4154ad1 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1299 : CS (state 19 0x3c9acfa7f33994f669c1de8b86126a612689c8a2d0a) :=
chk 7 3 3 3 6 14 0xa79474594ead285254cc5e892a457e68be44943da45664cc99a7e59a457e5794a0bbc5a64a949459a4a99a44af295a30517e24aa5569414cd052669fc968f1117a6285fa2c494d13dd6e8e0f6bd346721033daf440d16d55693f5acad40cb721ca7648d51ec177bdace87295f29fb1438ab438adcd15da572f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1300 : CS (state 17 0xf26b3e9fcce653d9a7077a2e1849a9849a24b7) :=
chk 5 4 2 2 5 10 0x22e9ba5e2449991af43550d8b899436220d71791835926418ef172f454a029943616ad (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1301 : CS (state 18 0x1e4d67d3f99cca7b34e0ef45c3093530934496cb1) :=
chk 4 4 2 2 5 7 0x22e951ec991ab2510e3da850d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1302 : CS (state 19 0x3c9acfa7f33994f669c1de8b86126a6126892d9610b) :=
chk 6 4 2 2 5 11 0x3149fa5e294ad2448d20cbf17e628d680a1e2ed521a28cbf17e831ac5fa5e7b2728ba4cfabd0a7d55016a97a99 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1303 : CS (state 19 0x3c9acfa7f33994f669c1de8b86126a6126892d9610a) :=
chk 7 4 2 2 5 12 0x2b49904596932bb235aa4b51547d390389076f9692656aed7b1705fd2537176ad4457a22e49aedab2f14a86894c943e87d2665e736a9214360a264314c60de73b594aa3b5462a1a4693943526a4af62f2b05398e6f6a97a12b5e94a4c8a5a828baf55a489bcd62922664ad55d90515b5eb45410adada647ca9268a1b253d9494942ded11a23e9329eacd7abb29d0f23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1304 : CS (state 12 0x79359f4fe67329ecd38345e171f) :=
chk 6 3 2 2 5 15 0x2ceaf3f28c14b2ba8ea9a8c64ca337ddd661acd12cc839fabc23aa35780ad41966afab94afd9fa7c344b32967eb71aa3f56ebf0c72dca54e5359fae4475459c97f312632f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1305 : CS (state 13 0xf26b3e9fcce653d9a7068bc2e3d13) :=
chk 7 3 2 2 5 16 0x262d515a6a8c50befd21c99202d5abcfca3122415a2528558ff692d2fd5c95a4743463aa516705284244875994252bf4d59fadc2e4a1254abab8ce4694a34415d4f5eacc96a3a7ea954617951b44a14c8992f41ad933f5684bae4ad2956e21cf94fc3bc05aaaf28a96a62263474dd2d1f34b5254fb582b67f2d51d2b28eacccdfabf096af4fdbaa0a2b228d3f579ad8a4acad4c5722eca3262ad2dd7f2f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1306 : CS (state 14 0x1e4d67d3f99cca7b34e0d1785c7a252b) :=
chk 4 3 2 2 5 7 0x2bcb382bf457b54bf1195693e4c9ab2f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1307 : CS (state 15 0x3c9acfa7f33994f669c1a2f0b8f44a5519) :=
chk 6 3 2 2 5 9 0x52adcd50a2c369e2c5354f92126e80b555eb30b9172ada284051d4c69ac32bdaabf0ad2dcd5b19772f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1308 : CS (state 15 0x3c9acfa7f33994f669c1a2f0b8f44a5518) :=
chk 7 3 2 2 5 12 0x13935451adc1734d90a6e2e53f9a829aa350a5e3a09949d2261b553598afc28a9ac75054885ecdd7223aa29ab3757acc4f96211d5cd156e2028ec6c7ea024f9068ea8c5ea62415458eadc48a8a22ab95891b8e95e4fab57e039ade9e51858a8c5156ebd8e9fa9104769ebd2756eb9156ad135474c917a37d3d46146c956abd670d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1309 : CS (state 11 0x3c9acfa7f33994f669c1a2f0a) :=
chk 7 3 2 2 5 14 0x16e7f1055454e29e321fac380a5f4f0c32f60249d4f8c8ad98afc295315ba5e2024fc96373709d9063599e9e4b84e5377e95b4f53a629f87f4dd252ec474d5599769894192cfd6e0995d95aa72de5e23a2628b2856e7f29c2c5aa56aed7f1306755856b144d5fb05538a54f8ab2f5721136aaed7e23a82a62d120ab92fd6e4c65f1f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1310 : CS (state 13 0xf26b3e9fcce653d9a7068b47e16d1) :=
chk 6 4 3 2 6 11 0x957e94a4351d4d44164e9dc6c44c929bbf52f5eabc2f5291471daa8c0946a0a5e94a35ea2f48d3f52f82896a52f52925c89f97c14a0ab51d52adc4ed274c49f1663d93efd4bd7abf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1311 : CS (state 13 0xf26b3e9fcce653d9a7068b47e16d0) :=
chk 7 4 3 2 6 13 0x4757b394ec9d9626f23a829fa7aa7c4fcbc8da5e7ea628eafc28e5a7a8de17ea348d313d65e105579f636206f52071d5ba234115d7e8b18896e9789107727489256baaf2dc4868a369524f97a4aab42dd137ea36a095ebf8094a0eaad28453d66bf11e41a8a548bf4154181addea99 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1312 : CS (state 12 0x79359f4fe67329ecd38345a3f0a) :=
chk 6 4 3 2 6 11 0x5fc51e0aa717e528a57a8a9a9cbf8ea7c12989bd50127f256a84f696b30fd6893f5cd1e0ab70bb5ba563d9372f05ba665e80cc42560252c674bd4e1a2315faa7829aa2cc4960aab2ed6f23 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1313 : CS (state 14 0x1e4d67d3f99cca7b34e0d168f42e5f2b) :=
chk 6 3 2 2 7 11 0xfa6aab28b2bc2f53ea095e5c85ca8586689328f126889626aa8a2f4bb0ad22daa869bc978993e29289a0a7ea5c5757b8aa8b3726f0d6186f30d72bf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1314 : CS (state 15 0x3c9acfa7f33994f669c1a2d1e85cbe5513) :=
chk 7 3 2 2 7 12 0x18e45b55292645791e08b5ba3e7694932ad05eccc8b0dead63b1411ea33a95a2b4fd133506922ab2d54cfc4453b56c3445af56e5055eb909f8d6ad0f55097a56a6286ce5475b98ed11335067e6393f8685ea2d3f265f21f28aab75d5245896ecd8bd5d6b73f4c68e13258a92c72825885d5ecfc88c355a21a7cac576bf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1315 : CS (state 15 0x3c9acfa7f33994f669c1a2d1e85cbe5512) :=
chk 7 3 2 2 7 14 0x1155b89ab0e1ad11925695d40d0d1a246a1c6b5bbd488a6a3d68eb92665782b572bd4a535a7a6230daa41511232172bda6a7e7e93f889f29109f51d8ca687d5ea6e57a22ad2ee1a22a99415292524c89127cfd6883b81a1ab712e25d8e98b55eabf (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1316 : CS (state 15 0x3c9acfa7f33994f669c1a2d1e85cb97f11) :=
chk 6 4 2 4 5 8 0x15b07b5e9625bab44cd7a4dd3f22586c52664754523ac39bc6411321d2ebd2de660fb3708993d551d09347cad870d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1317 : CS (state 16 0x79359f4fe67329ecd38345a3d0b972fe211b) :=
chk 6 4 2 4 5 13 0x9fc752d30d494c42b6999fa06a48b36aa6af5131a7c348c8b315a4fc55315ea8230d557c9336a9194c66a1625b97a56c363a4fd321159fa6410a8a9d63a1fc9acc52d45532c3355eb37 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1318 : CS (state 16 0x79359f4fe67329ecd38345a3d0b972fe211a) :=
chk 7 4 2 4 5 15 0x2272d4a53127d2b080d76b695a325853389b5480a3268825e3a4362a8b3457261929474a5c34ad7a8990a7a630d5c93128aa0add2b2634789af49f1a22dd3524c9f5ec7489ab2a0a6a8eac5297e813abd61a7698c642cb3f9696598861d54997c9618aa53132524cd8e4cbd42ce9f1d6acdc4a50568a069889956a9223a4fb0cbd3d4ad86889a0244e9e44a6489a3a7aa9b3317a81b0dab27 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1319 : CS (state 16 0x79359f4fe67329ecd38345a3d0b972f98f2b) :=
chk 6 4 2 4 5 13 0xabc9c458de3551d3f511559863444b51135626c324eae55c992bed73f1fa12a82cfc998f5264a9244a59fb54b9378b961a228f20a9f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1320 : CS (state 17 0xf26b3e9fcce653d9a7068b47a172e5f31e54b3) :=
chk 6 4 2 4 5 13 0xad56c7b434bfa2686a3c3444654d48a94ad5b894d04954050d6496244d0121daa44e2206aa1e2648856b555f014ccfca094a2b5a24c8c52446ac0458c350f37 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1321 : CS (state 17 0xf26b3e9fcce653d9a7068b47a172e5f31e54b2) :=
chk 7 4 2 4 5 13 0x1720a6a33eccc8b264529115cb0c7c8a3a1d6e4c92a7e95ad106a9f4ea23c8b4c939558d52953b2dcab4a44e6829982dd1e8b4de7694956ad7a89fa5c8927e82a3a90a949f8a561c44fd5c8ab97c1bdaa5ea3c3a97aaf13322e7eab6288ea9486a3aa314a86ab499099254ad9fbf5a313 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1322 : CS (state 15 0x3c9acfa7f33994f669c1a2d1e85cb97cc6) :=
chk 7 4 2 4 5 11 0x1a3014344e61a4cd3c4d6b21a34b324c3869ea58cdc404c36a96288cac90a2a869212b6828884ae5ab32f4952853261886a8da3130c35c8a5af4a56895a5889cc14ad3544754927d462b73f14d5167f4f82bd428d7a56c35662e4b33d486b4626b7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1323 : CS (state 13 0xf26b3e9fcce653d9a7068b47a14bf) :=
chk 7 5 3 3 6 12 0x25e4faf44ee4e9b93f97a26d521a2ee27110999391e8ea526a827d3a47c4499355120eb2f3546a8fe4b2226aa6c21b2b97a2d2e12ef544cbd98b0c9b97a2765ed5495b0d1d8993ef90972ce22989f27a88ddcc27e98cecf93f94e8dc4e5e26ea724cb3a1b3b44e4eb7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1324 : CS (state 13 0xf26b3e9fcce653d9a7068b47a14be) :=
chk 7 5 3 3 6 14 0x9f53c476568f1ecb7892cecc38893e7c83f94f5791cdc2e63a889f243424d5127e56f54d89592b14d95bd50d8eb0cc92b5113e54e5a5312632b136873e6272f15f27d879d8ab5bca727a9dcdc94a223d40dc168e2ad4f13938f5344689861fcf54789119c8b324ad53882a44875dc4e5eb7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1325 : CS (state 10 0x1e4d67d3f99cca7b34a0f17) :=
chk 6 4 2 2 5 9 0xa7a8c930a364bd43f4d53d6a292cec58ca8ced9a5c892a4e264ec99a865994ec97a86ba7aec344d6c3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1326 : CS (state 11 0x3c9acfa7f33994f66941e2cc3) :=
chk 4 4 2 2 5 9 0x25e5e9b21eb33e429b252cd926a97b2343511 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1327 : CS (state 12 0x79359f4fe67329ecd283c598511) :=
chk 5 4 2 2 5 9 0x9198a4f8b1ab4b35b8b349c94a88cd29489a6d5a59a644bc9348e4a5e85eb361aa721ab9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1328 : CS (state 12 0x79359f4fe67329ecd283c598510) :=
chk 7 4 2 2 5 14 0xa34d8a693294946ad16eb36685bacd339dc9419b252dd670d11e5f93250a1e5b8de485132569dc9427c9392a42bb0bb2664a2f4994996e9b979191362569d9372559b352791b541552965ea6aa69dcc42b683297e8bb4a539a28d52b64214f7514ea493f45918649267e93215a995ba6c3cc4c49cf65da464993e29f2324c8f5b49f9da964af9 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1329 : CS (state 11 0x3c9acfa7f33994f66941a46d1) :=
chk 6 4 3 2 5 11 0x4c42967b87c95867cd3c4ee9f370f69bcac98a3aa282c74b98be541928f99cc7c9ba3e26ec35391d416572f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1330 : CS (state 11 0x3c9acfa7f33994f66941a46d0) :=
chk 7 4 3 2 5 13 0xb74946484ccc47d4ae4a47c9b6aa4e1f49949c9097b2f8eab425f1d49d4a2b59a3f4cd6197a24a93b24fd4a946a71395292a3264a9a8a0ab2cd6aa4e335278e85f51acc0f255c949528d921273cb24a353851af52530cb75c83d8f2c92c4a324ab730d670d0f92e451a0e3e20a7cc946a9467d4d8f935426d6e3d9e5661ec5ecbca353882a9d2535656c5 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1331 : CS (state 11 0x3c9acfa7f33994f66941a44f9) :=
chk 7 4 2 2 4 13 0x98bf4a50ad52c7494a6a2f4ab2dd3598a7293b142f65e5091d5688ea763e942fd1768ecbd3916e97a942963aad688fd20cad18c4494e68a4c8791e9b1fa9ca224e55aab20a87a5e478d14dadd8b1309b24e867e8c9ba81e4870f3135ba4ead30c5588ec152fb1a95a247d2f29c5691f4dd364991ea51f493a7d8b25 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1332 : CS (state 12 0x79359f4fe67329ecd283489f131) :=
chk 7 4 2 2 7 14 0xad47c0973da6d5a2a2a1ab5ea5fa272f1667aa3eb708f899360794baed4b24a9b068a654e5ccac4dc4e5e59b0c9796e5e850d5a37d44bf99826d7e51af51d13659a6f0d4c8f54351d68868972fd2324797b3729a52d277eacd870b25e5e96e2dd660ad2cc8f6160268a963a62897a3ead29c97a3eb77a9013d66a2cca7202bf44c51a265baed3b9292528cb31673744d8717 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1333 : CS (state 14 0x1e4d67d3f99cca7b34a0d227c4c29b37) :=
chk 7 4 2 3 5 11 0xb12dc5e96ec513b7a912bf29688a4ea73448ca22112f53c94aa307aca50d4661688a6c689174152b4a51125292a23516689dc650d93acc22e21f0b4153653d45ea0cd85d45662028ca4a95d45a24461ac3 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1334 : CS (state 15 0x3c9acfa7f33994f66941a44f8985366cbf) :=
chk 6 4 2 3 5 8 0x10d4044ccfaf529d2509f8e90b44cbc0e6f52f686a7c5c59d260fd5653a568585e99253d0d2b42ea327 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1335 : CS (state 15 0x3c9acfa7f33994f66941a44f8985366cbe) :=
chk 7 4 2 3 5 15 0x20a7e96256c2e56286838e9434ae4a4754ef54344ad8666a67012768587a98a619a35195888b14b3bd4d1a19435bc1eaa7b5d1e9f270ab20d2724cbb21e1e33443e16f51aa5ea3a51c051e4054e6884e54f01166f503d501b5aacce47d8e9f1711d80a4a0f685ab41f4b74dbd480a170d3468626c4d8c3495055496256bd492b142654a7e952d1958568ad7a83ca5d4b61caca592743414a1c5d4f2f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1336 : CS (state 15 0x3c9acfa7f33994f66941a44f89853166c3) :=
chk 5 4 3 2 5 10 0x2bf054750b51d1129e47c5c25701b1c9c19b05929176aa6a88cdc42d1da8a230d (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1337 : CS (state 16 0x79359f4fe67329ecd283489f130a62cd850b) :=
chk 6 4 3 2 5 9 0x1194ec232bfa1c5c9dcad0d1514a59a9dcdc4e602a4a6e869a3271358b9a25059a2b49ac063a4ca4f1f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1338 : CS (state 16 0x79359f4fe67329ecd283489f130a62cd850a) :=
chk 7 4 3 2 5 13 0x80932d513247c4cb546a953478ea224450d82aac53d3950e1e8ca4a9ba233b0933568626a89b5519a78992b5392963e23c64a4c3c9ae961514d5faa1bd45fc65259d81bdaa0ff254746f56bd43264a93a525463a9cc4c5a6870146435686a0c7d571728e51d11a19631ecb3cee4e4ee6e10f55d0c4eed3378b849499b1c74495a3051412649155c5e3eb7 (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1339 : CS (state 15 0x3c9acfa7f33994f66941a44f89853164a5) :=
chk 7 4 3 2 5 14 0x7e9aa4ca4c87aac25ea17ab0c3140de6758bd52612595a32b961a3c3e83e9330b15b1d80895a6f0b475051052dc99c2e6e4be87777aa6c558938791d11792bd52910156b24c541511a885d5aa672dd2f0772dd2f7aab428e0a88ae44948955976c509ca4a4ca52a150cc597a6eef1311e8597726c12f94a6ecd33aa32582892c163ad121e97aee156ad1a2991868f8b88f3f60a17ac588a9d1f (by decide +kernel)
set_option maxHeartbeats 0 in
private theorem c1340 : CS (state 15 0x3c9acfa7f33994f66941a44f89853164a4) :=
chk 5 4 3 2 5 8 0x2dc80a325f8a95163ad513662c448994580cbcfd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem main_closed : ClosedState 218 (rootR,rootB) :=
(br 121 (br 137 (br 139 (br 142 (br 107 c0 (br 104 c1 c2)) (br 146 (br 106 c3 (br 148 c4 (br 160 c5 c6))) (br 150 (br 107 c7 (br 104 c8 (br 98 (br 91 c9 c10) c11))) (br 126 c12 c13)))) (br 149 (br 99 (br 151 c14 (br 127 c15 (br 167 c16 (br 159 c17 c18)))) (br 123 c19 (br 147 c20 (br 141 c21 c22)))) (br 104 (br 94 (br 123 c23 (br 83 c24 c25)) (br 142 (br 99 c26 (br 107 c27 c28)) (br 150 (br 151 c29 c30) (br 130 (br 141 c31 c32) (br 126 c33 (br 146 c34 c35)))))) (br 144 (br 146 (br 157 c36 c37) (br 142 c38 (br 150 c39 (br 106 c40 (br 102 c41 (br 159 c42 c43)))))) (br 159 (br 107 (br 89 c44 (br 90 c45 (br 97 c46 c47))) (br 99 (br 142 c48 (br 146 c49 (br 151 c50 (br 145 c51 (br 147 c52 c53))))) (br 91 (br 92 c54 (br 89 c55 c56)) (br 93 c57 c58)))) (br 124 (br 107 c59 (br 131 c60 (br 99 c61 (br 123 c62 (br 147 c63 (br 151 c64 (br 135 c65 c66))))))) (br 99 (br 174 (br 151 c67 (br 155 c68 (br 152 c69 c70))) (br 146 c71 (br 130 c72 c73))) (br 89 (br 106 c74 (br 123 c75 (br 107 c76 c77))) c78)))))))) (br 131 (br 138 (br 139 (br 152 c79 (br 92 c80 (br 107 c81 c82))) (br 149 (br 157 c83 (br 152 c84 (br 147 c85 c86))) (br 159 (br 97 c87 (br 107 c88 (br 89 c89 (br 99 c90 (br 91 c91 c92))))) (br 144 (br 152 c93 (br 158 c94 (br 94 c95 (br 182 c96 (br 86 c97 c98))))) (br 94 c99 c100))))) (br 146 (br 102 (br 98 c101 (br 91 c102 (br 147 c103 (br 77 c104 c105)))) (br 152 (br 106 c106 (br 86 c107 c108)) (br 92 (br 130 c109 c110) (br 147 (br 149 c111 (br 157 c112 (br 125 c113 c114))) (br 157 c115 (br 162 c116 (br 107 (br 182 c117 (br 177 c118 c119)) c120))))))) (br 130 (br 158 c121 (br 92 (br 164 c122 (br 156 c123 (br 160 c124 c125))) (br 98 c126 (br 104 (br 150 c127 (br 94 c128 c129)) (br 80 c130 c131))))) (br 150 (br 98 (br 149 c132 c133) (br 106 (br 139 c134 (br 140 c135 (br 97 c136 (br 89 c137 c138)))) (br 94 (br 104 c139 (br 86 c140 c141)) (br 139 c142 (br 104 c143 (br 74 c144 c145)))))) (br 158 (br 98 c146 (br 106 c147 c148)) (br 106 (br 140 c149 (br 144 (br 162 c150 c151) c152)) (br 136 c153 c154))))))) (br 125 (br 107 (br 140 c155 (br 138 (br 158 c156 (br 144 c157 (br 88 c158 (br 81 c159 (br 67 c160 c161))))) (br 139 (br 126 c162 c163) c164))) (br 99 (br 102 (br 136 c165 (br 135 c166 (br 139 c167 c168))) (br 144 (br 94 c169 c170) (br 88 c171 (br 81 (br 127 c172 c173) (br 172 (br 136 c174 (br 135 c175 c176)) (br 165 (br 87 c177 (br 127 c178 (br 92 c179 c180))) c181)))))) (br 103 (br 102 c182 (br 92 c183 (br 127 c184 (br 87 c185 c186)))) (br 83 (br 127 c187 (br 135 c188 (br 147 c189 c190))) (br 87 (br 139 (br 92 c191 (br 86 c192 (br 89 c193 c194))) (br 147 c195 c196)) (br 127 (br 101 c197 (br 97 c198 (br 93 c199 c200))) (br 135 (br 75 c201 c202) (br 97 c203 c204)))))))) (br 140 (br 107 (br 88 c205 (br 136 c206 (br 142 (br 158 c207 (br 123 c208 (br 151 c209 c210))) (br 154 c211 c212)))) (br 88 c213 (br 101 (br 144 c214 (br 123 c215 c216)) (br 104 (br 142 c217 (br 126 c218 c219)) (br 98 (br 91 c220 (br 99 (br 89 c221 c222) (br 123 c223 (br 89 c224 c225)))) (br 89 c226 (br 86 c227 (br 83 c228 c229)))))))) (br 107 (br 152 (br 138 c230 (br 139 c231 (br 142 (br 86 c232 (br 102 c233 (br 82 c234 c235))) c236))) (br 128 (br 139 (br 142 c237 (br 102 c238 c239)) (br 138 c240 (br 144 (br 102 c241 c242) (br 141 c243 (br 143 (br 129 c244 c245) (br 142 (br 129 c246 c247) c248)))))) (br 146 (br 138 (br 126 c249 c250) (br 139 (br 145 c251 (br 124 c252 c253)) (br 136 (br 147 c254 (br 143 c255 (br 149 c256 c257))) (br 141 (br 126 c258 (br 129 c259 c260)) (br 126 c261 (br 142 (br 129 (br 161 c262 c263) c264) (br 143 c265 (br 144 c266 c267)))))))) (br 138 (br 149 (br 158 c268 (br 98 c269 c270)) c271) (br 139 c272 (br 142 (br 158 c273 (br 149 c274 c275)) (br 136 (br 149 (br 98 c276 c277) c278) (br 126 c279 (br 150 c280 (br 143 (br 130 (br 158 c281 c282) c283) c284)))))))))) (br 104 (br 146 (br 142 (br 103 c285 (br 99 c286 c287)) (br 135 c288 (br 139 c289 c290))) (br 149 (br 103 c291 (br 99 c292 c293)) (br 152 c294 (br 143 (br 142 (br 158 c295 (br 151 c296 (br 102 c297 c298))) (br 150 c299 (br 126 c300 (br 158 c301 (br 154 c302 c303))))) (br 139 c304 (br 141 c305 (br 142 (br 89 c306 c307) c308))))))) (br 101 (br 143 (br 124 c309 (br 89 (br 92 c310 (br 87 c311 c312)) (br 129 c313 (br 149 c314 (br 144 c315 c316))))) (br 146 (br 138 c317 (br 135 (br 144 c318 (br 99 c319 c320)) (br 147 c321 c322))) (br 138 c323 (br 133 c324 (br 144 c325 c326))))) (br 128 (br 89 (br 77 c327 (br 97 c328 (br 91 c329 (br 99 c330 (br 103 c331 c332))))) (br 83 (br 143 c333 (br 149 (br 103 c334 c335) (br 155 c336 (br 144 c337 (br 141 c338 (br 139 c339 c340)))))) (br 77 c341 (br 143 c342 (br 149 (br 103 c343 (br 97 c344 c345)) (br 155 (br 103 c346 c347) c348)))))) (br 91 c349 (br 105 c350 c351)))))))))) (br 107 (br 91 (br 124 (br 129 (br 146 (br 82 c352 c353) c354) (br 137 (br 78 c355 (br 98 c356 (br 82 c357 (br 102 c358 c359)))) (br 127 c360 (br 135 c361 c362)))) (br 127 (br 129 (br 143 c363 (br 153 c364 (br 155 c365 (br 145 c366 c367)))) (br 104 (br 105 c368 (br 137 c369 c370)) (br 139 (br 137 c371 c372) (br 144 (br 69 c373 c374) c375)))) (br 136 (br 129 (br 82 c376 (br 98 c377 (br 90 c378 c379))) (br 135 c380 (br 137 c381 c382))) (br 139 (br 137 c383 (br 129 (br 130 c384 (br 142 c385 c386)) (br 135 c387 c388))) (br 130 (br 129 (br 145 c389 (br 103 c390 (br 143 c391 (br 82 c392 (br 89 c393 (br 159 c394 c395)))))) (br 137 (br 89 c396 c397) (br 135 c398 (br 145 c399 c400)))) (br 103 (br 129 (br 145 c401 c402) c403) (br 142 (br 97 c404 c405) c406))))))) (br 103 (br 126 (br 125 c407 (br 129 (br 95 c408 (br 93 c409 (br 92 c410 c411))) (br 101 c412 (br 97 c413 c414)))) (br 136 (br 82 c415 (br 140 c416 (br 102 (br 77 c417 c418) (br 90 (br 142 c419 c420) c421)))) (br 101 (br 130 (br 129 c422 (br 147 c423 c424)) (br 142 (br 127 c425 c426) (br 124 c427 (br 134 c428 c429)))) (br 131 (br 130 c430 (br 124 c431 (br 127 c432 (br 148 (br 138 c433 c434) (br 145 c435 c436))))) (br 81 (br 151 c437 (br 127 c438 (br 129 (br 141 c439 c440) c441))) (br 151 c442 (br 141 (br 76 c443 (br 66 (br 77 c444 (br 142 c445 (br 70 c446 c447))) c448)) (br 71 c449 c450)))))))) (br 97 (br 136 (br 82 (br 140 c451 (br 146 c452 c453)) (br 90 (br 142 c454 (br 134 c455 c456)) (br 98 (br 70 c457 (br 85 c458 (br 92 c459 (br 83 c460 (br 81 c461 c462))))) c463))) (br 124 (br 82 c464 (br 98 (br 131 c465 c466) (br 78 c467 c468))) (br 139 (br 131 c469 (br 126 (br 89 c470 (br 82 c471 c472)) (br 151 c473 (br 141 (br 71 c474 (br 81 c475 (br 66 c476 c477))) c478)))) (br 142 (br 126 (br 137 c479 c480) (br 101 (br 138 c481 (br 89 c482 c483)) (br 146 (br 81 c484 (br 71 c485 (br 76 c486 c487))) (br 141 (br 154 c488 (br 134 c489 (br 149 c490 c491))) c492)))) (br 127 (br 126 c493 (br 138 c494 (br 150 c495 (br 130 c496 (br 154 c497 c498))))) (br 130 (br 129 (br 145 c499 (br 126 c500 c501)) (br 137 c502 (br 131 c503 (br 135 c504 c505)))) c506)))))) (br 124 (br 85 (br 125 c507 (br 146 c508 (br 101 (br 127 c509 c510) (br 136 c511 (br 126 (br 137 c512 c513) c514))))) (br 79 (br 125 (br 138 c515 c516) (br 101 c517 c518)) (br 88 (br 127 c519 (br 139 c520 (br 86 c521 c522))) (br 76 c523 (br 82 (br 89 c524 (br 93 (br 81 c525 c526) (br 87 c527 c528))) (br 89 c529 (br 87 c530 (br 95 c531 (br 86 c532 c533))))))))) (br 127 (br 88 (br 84 c534 (br 129 c535 (br 139 c536 c537))) (br 100 (br 129 c538 (br 139 c539 (br 99 c540 (br 149 c541 c542)))) (br 85 (br 136 (br 140 c543 c544) (br 101 c545 (br 126 c546 (br 86 c547 (br 141 (br 142 c548 c549) c550))))) (br 90 c551 (br 93 (br 81 c552 (br 86 c553 c554)) (br 92 (br 125 c555 c556) (br 102 c557 c558))))))) (br 88 (br 130 (br 139 c559 (br 79 c560 (br 85 c561 (br 73 c562 (br 151 c563 (br 145 (br 81 c564 (br 76 c565 c566)) c567)))))) (br 139 c568 (br 142 c569 (br 136 c570 c571)))) (br 100 (br 139 (br 85 (br 79 c572 (br 142 c573 c574)) (br 89 (br 79 c575 (br 142 c576 c577)) (br 105 c578 (br 129 c579 (br 137 c580 (br 125 (br 73 c581 c582) c583)))))) (br 145 (br 85 c584 (br 79 (br 125 c585 c586) (br 61 (br 89 c587 c588) c589))) (br 151 c590 (br 142 (br 79 c591 c592) (br 130 (br 79 c593 c594) (br 85 c595 (br 79 c596 c597))))))) (br 137 (br 139 c598 c599) (br 139 c600 (br 135 c601 c602)))))))))) (br 125 (br 127 (br 101 (br 99 (br 88 c603 (br 85 c604 c605)) (br 104 c606 (br 124 c607 (br 144 c608 c609)))) (br 103 (br 136 c610 (br 106 c611 (br 131 c612 c613))) (br 99 (br 136 (br 92 c614 (br 140 c615 c616)) (br 131 (br 102 c617 (br 106 c618 (br 98 c619 (br 94 c620 c621)))) (br 156 c622 (br 106 (br 150 c623 (br 138 c624 c625)) c626)))) (br 105 (br 122 c627 (br 106 (br 86 c628 (br 80 c629 c630)) (br 86 c631 (br 98 c632 c633)))) (br 95 (br 106 (br 139 c634 (br 149 c635 (br 124 c636 c637))) (br 136 c638 (br 131 c639 (br 141 c640 c641)))) (br 106 c642 (br 136 c643 (br 131 c644 c645)))))))) (br 103 (br 101 (br 92 c646 (br 122 c647 c648)) (br 136 (br 92 (br 146 c649 (br 138 c650 (br 134 c651 (br 90 c652 (br 102 c653 c654))))) (br 83 c655 (br 95 c656 (br 134 c657 c658)))) (br 106 (br 122 (br 139 c659 c660) (br 83 c661 (br 77 c662 (br 95 c663 (br 89 (br 97 c664 c665) c666))))) (br 141 (br 148 c667 (br 124 c668 (br 139 c669 c670))) (br 146 (br 124 c671 (br 148 c672 c673)) (br 126 (br 148 c674 (br 145 (br 151 c675 c676) (br 139 (br 151 c677 c678) c679))) (br 131 (br 138 c680 (br 150 c681 (br 134 c682 c683))) c684))))))) (br 124 (br 101 (br 97 c685 (br 79 c686 c687)) (br 97 (br 146 (br 99 c688 (br 95 c689 c690)) (br 131 (br 150 c691 c692) (br 136 c693 (br 141 c694 c695)))) (br 105 (br 137 c696 c697) (br 95 (br 137 c698 (br 87 c699 (br 77 c700 (br 102 c701 c702)))) (br 146 c703 (br 137 c704 (br 87 c705 c706))))))) (br 136 (br 97 (br 99 c707 (br 135 c708 (br 95 c709 (br 131 (br 146 c710 (br 92 c711 (br 71 c712 (br 79 c713 c714)))) (br 123 (br 79 c715 c716) (br 92 c717 c718)))))) (br 137 (br 99 c719 c720) (br 92 (br 94 (br 89 c721 (br 105 c722 (br 95 c723 c724))) c725) (br 82 (br 105 c726 c727) (br 102 (br 94 c728 (br 88 c729 (br 100 c730 c731))) (br 88 c732 (br 85 c733 (br 94 c734 c735)))))))) (br 145 (br 101 c736 (br 99 (br 106 (br 137 c737 (br 147 c738 c739)) (br 146 c740 c741)) (br 97 (br 87 (br 81 c742 c743) (br 131 c744 c745)) c746))) (br 139 (br 106 (br 137 (br 150 c747 (br 152 c748 c749)) (br 97 (br 89 c750 (br 95 c751 (br 80 c752 c753))) (br 105 c754 (br 93 c755 (br 89 (br 95 c756 c757) (br 65 c758 (br 81 c759 c760))))))) (br 94 (br 131 c761 (br 141 c762 (br 151 c763 (br 126 (br 82 c764 (br 138 c765 c766)) c767)))) (br 97 (br 131 (br 88 c768 (br 99 c769 (br 82 c770 c771))) (br 81 (br 82 c772 c773) (br 71 (br 82 c774 c775) (br 141 (br 126 c776 (br 66 c777 c778)) (br 151 c779 c780))))) (br 100 (br 105 c781 (br 93 c782 (br 95 (br 131 c783 (br 138 c784 c785)) (br 131 c786 c787)))) c788)))) (br 151 (br 106 (br 94 c789 (br 149 c790 c791)) (br 101 c792 (br 93 c793 (br 97 c794 c795)))) (br 133 (br 106 (br 123 c796 (br 135 c797 (br 131 c798 (br 143 c799 (br 99 (br 155 c800 (br 159 (br 97 c801 c802) c803)) c804))))) (br 101 (br 100 c805 c806) (br 131 (br 100 c807 (br 97 (br 163 c808 (br 149 c809 c810)) (br 94 c811 c812))) (br 161 c813 (br 126 (br 97 c814 (br 95 c815 c816)) c817))))) (br 97 c818 c819))))))))) (br 127 (br 101 (br 124 (br 131 c820 (br 143 (br 150 c821 (br 142 c822 (br 138 c823 c824))) (br 137 (br 142 c825 (br 138 c826 (br 126 c827 c828))) c829))) (br 104 (br 138 c830 (br 130 (br 131 c831 (br 103 c832 c833)) (br 142 (br 103 c834 c835) (br 126 c836 (br 86 c837 (br 154 c838 c839)))))) (br 99 (br 76 c840 (br 83 c841 (br 85 c842 (br 91 c843 (br 69 c844 c845))))) (br 129 (br 137 c846 (br 152 (br 98 c847 (br 126 c848 (br 154 c849 c850))) (br 143 c851 (br 103 c852 (br 145 c853 c854))))) (br 154 (br 79 c855 (br 74 c856 (br 84 c857 c858))) (br 149 (br 79 c859 (br 74 c860 (br 84 (br 103 c861 c862) c863))) (br 152 (br 142 c864 c865) (br 143 c866 (br 140 c867 (br 137 c868 (br 128 c869 (br 131 c870 c871)))))))))))) (br 131 (br 105 (br 139 (br 141 c872 (br 69 c873 c874)) (br 104 c875 (br 124 c876 (br 94 (br 98 c877 (br 92 c878 c879)) (br 99 (br 98 c880 (br 95 c881 c882)) (br 144 c883 c884)))))) (br 97 (br 141 (br 145 c885 (br 95 c886 c887)) (br 93 (br 145 c888 (br 153 c889 c890)) (br 77 (br 81 c891 c892) (br 69 (br 95 c893 (br 92 c894 c895)) (br 81 c896 (br 99 c897 (br 87 c898 c899))))))) (br 99 (br 133 (br 104 c900 c901) (br 93 (br 145 c902 (br 137 c903 c904)) c905)) c906))) (br 104 (br 86 (br 123 c907 (br 105 c908 c909)) (br 126 (br 103 c910 (br 97 (br 140 c911 (br 137 c912 c913)) (br 105 c914 c915))) (br 141 (br 137 c916 (br 143 c917 (br 149 c918 (br 161 c919 c920)))) (br 91 (br 156 c921 (br 166 c922 (br 161 c923 c924))) c925)))) (br 128 (br 105 (br 141 c926 (br 156 c927 (br 106 (br 139 c928 (br 137 c929 c930)) c931))) (br 103 c932 (br 97 (br 91 c933 (br 141 c934 (br 71 c935 (br 76 c936 (br 106 c937 c938))))) (br 99 (br 91 c939 (br 85 c940 (br 133 c941 (br 137 c942 c943)))) c944)))) (br 98 (br 105 (br 143 c945 (br 137 (br 139 c946 c947) c948)) (br 99 (br 137 c949 c950) (br 97 (br 137 (br 139 c951 (br 94 c952 c953)) (br 140 (br 149 c954 c955) c956)) c957))) (br 92 (br 137 (br 136 c958 (br 94 (br 138 c959 c960) (br 130 c961 (br 138 c962 c963)))) (br 122 (br 88 c964 c965) c966)) (br 86 (br 122 (br 105 c967 (br 99 (br 83 c968 c969) c970)) c971) (br 122 (br 95 (br 99 c972 (br 144 c973 (br 138 c974 (br 103 c975 c976)))) (br 83 (br 99 c977 (br 93 c978 (br 97 (br 79 c979 c980) c981))) (br 74 c982 (br 99 (br 77 c983 c984) (br 77 c985 c986))))) (br 140 (br 138 c987 (br 90 c988 (br 74 c989 (br 94 c990 c991)))) c992))))))))) (br 103 (br 101 (br 129 (br 92 (br 136 c993 (br 154 c994 (br 142 c995 c996))) (br 122 (br 154 c997 (br 145 c998 (br 151 c999 (br 133 c1000 c1001)))) (br 72 c1002 (br 97 (br 152 c1003 (br 140 c1004 c1005)) c1006)))) (br 123 (br 142 c1007 (br 136 c1008 (br 134 c1009 (br 140 c1010 (br 128 c1011 (br 146 c1012 c1013)))))) (br 133 (br 135 c1014 (br 147 (br 149 c1015 c1016) (br 153 c1017 (br 141 c1018 (br 155 c1019 c1020))))) (br 124 c1021 (br 136 c1022 (br 148 c1023 (br 151 c1024 (br 157 c1025 (br 149 c1026 (br 145 c1027 c1028)))))))))) (br 131 (br 92 (br 136 (br 90 c1029 c1030) (br 130 (br 93 c1031 (br 133 c1032 (br 105 c1033 c1034))) (br 82 c1035 (br 94 c1036 c1037)))) (br 104 (br 82 (br 133 c1038 c1039) (br 122 c1040 (br 97 c1041 c1042))) (br 83 (br 129 c1043 (br 141 (br 139 c1044 c1045) (br 105 c1046 c1047))) (br 95 (br 122 c1048 (br 97 (br 128 c1049 (br 129 c1050 c1051)) (br 77 c1052 (br 102 c1053 c1054)))) (br 89 (br 97 (br 133 c1055 c1056) (br 139 (br 122 c1057 (br 152 c1058 c1059)) (br 90 (br 122 c1060 c1061) (br 146 (br 124 c1062 (br 136 c1063 (br 130 c1064 c1065))) (br 167 (br 122 c1066 (br 134 c1067 c1068)) c1069))))) (br 77 c1070 c1071)))))) (br 123 (br 104 (br 149 c1072 c1073) (br 92 (br 136 c1074 (br 91 c1075 c1076)) (br 122 (br 89 c1077 c1078) (br 95 (br 128 c1079 c1080) (br 128 c1081 c1082))))) (br 135 (br 133 (br 104 c1083 (br 122 c1084 c1085)) (br 143 c1086 (br 149 c1087 (br 83 c1088 c1089)))) (br 133 (br 104 (br 149 c1090 (br 151 c1091 (br 155 c1092 (br 143 c1093 (br 147 c1094 c1095))))) (br 92 (br 136 c1096 (br 91 c1097 (br 126 c1098 c1099))) (br 95 (br 122 (br 91 c1100 c1101) (br 140 c1102 (br 128 c1103 c1104))) (br 122 (br 77 c1105 (br 89 (br 91 c1106 (br 147 c1107 (br 139 c1108 c1109))) c1110)) (br 128 c1111 c1112))))) (br 149 (br 136 c1113 (br 106 c1114 (br 141 c1115 c1116))) (br 143 (br 141 c1117 (br 92 c1118 (br 104 c1119 (br 95 c1120 (br 134 c1121 (br 122 c1122 c1123)))))) (br 95 (br 128 c1124 (br 140 c1125 (br 134 c1126 c1127))) (br 83 (br 161 c1128 c1129) (br 89 (br 134 c1130 (br 128 c1131 c1132)) c1133)))))))))) (br 101 (br 131 (br 97 (br 124 (br 90 c1134 (br 98 c1135 c1136)) (br 136 c1137 (br 133 c1138 (br 130 (br 149 c1139 c1140) c1141)))) (br 100 (br 87 c1142 (br 137 c1143 (br 122 c1144 c1145))) (br 124 (br 137 c1146 (br 87 c1147 (br 102 (br 88 c1148 (br 91 c1149 c1150)) c1151))) (br 106 (br 129 c1152 (br 149 c1153 (br 144 (br 133 c1154 (br 145 c1155 c1156)) (br 99 c1157 c1158)))) (br 136 (br 91 c1159 c1160) (br 130 (br 91 (br 134 c1161 c1162) (br 79 c1163 c1164)) c1165)))))) (br 123 (br 89 (br 133 c1166 (br 97 c1167 c1168)) (br 124 (br 97 c1169 (br 142 c1170 (br 137 c1171 c1172))) (br 152 (br 106 c1173 c1174) (br 75 (br 149 c1175 (br 137 c1176 (br 143 c1177 (br 104 c1178 (br 140 c1179 c1180))))) (br 166 (br 134 c1181 c1182) c1183))))) (br 129 (br 143 (br 152 c1184 (br 124 c1185 c1186)) (br 95 (br 124 c1187 (br 152 c1188 c1189)) (br 99 (br 124 c1190 c1191) (br 135 (br 124 c1192 (br 152 c1193 (br 145 c1194 (br 133 c1195 (br 89 c1196 c1197))))) (br 151 (br 124 c1198 c1199) c1200))))) (br 143 c1201 c1202)))) (br 123 (br 97 (br 131 (br 133 (br 79 c1203 c1204) (br 141 (br 148 c1205 c1206) (br 77 c1207 (br 173 c1208 c1209)))) (br 89 (br 136 (br 134 c1210 c1211) (br 91 (br 82 c1212 (br 98 c1213 (br 130 c1214 c1215))) (br 141 (br 66 c1216 c1217) c1218))) (br 95 (br 136 c1219 (br 106 c1220 (br 146 c1221 c1222))) (br 92 c1223 (br 104 (br 137 c1224 c1225) (br 128 c1226 (br 137 (br 98 c1227 c1228) (br 134 c1229 c1230)))))))) (br 95 (br 85 (br 136 c1231 (br 133 c1232 (br 124 c1233 c1234))) (br 133 (br 106 c1235 (br 136 (br 140 c1236 c1237) (br 131 c1238 (br 141 c1239 (br 91 c1240 c1241))))) (br 139 (br 105 c1242 c1243) (br 79 c1244 (br 91 (br 124 c1245 c1246) c1247))))) (br 89 (br 105 (br 131 c1248 (br 136 c1249 c1250)) c1251) (br 87 c1252 (br 85 (br 99 c1253 c1254) (br 91 (br 105 (br 83 c1255 c1256) c1257) (br 92 c1258 (br 105 (br 88 c1259 (br 94 c1260 (br 86 c1261 c1262))) c1263)))))))) (br 105 (br 131 (br 122 (br 133 (br 134 c1264 (br 149 c1265 c1266)) (br 145 c1267 (br 151 c1268 (br 97 c1269 c1270)))) (br 92 (br 136 c1271 (br 130 (br 91 c1272 (br 82 c1273 (br 88 c1274 c1275))) (br 133 (br 82 c1276 (br 88 c1277 c1278)) c1279))) (br 97 (br 95 (br 128 c1280 (br 163 c1281 c1282)) (br 83 c1283 (br 98 (br 71 c1284 c1285) c1286))) (br 77 c1287 (br 152 (br 82 (br 94 c1288 c1289) c1290) (br 147 (br 149 c1291 (br 145 c1292 (br 133 c1293 c1294))) (br 137 (br 145 c1295 (br 139 (br 146 c1296 c1297) (br 133 c1298 c1299))) (br 91 c1300 (br 88 c1301 (br 133 c1302 c1303)))))))))) (br 139 (br 133 (br 143 c1304 (br 137 c1305 (br 149 c1306 (br 140 c1307 c1308)))) c1309) (br 143 (br 133 (br 104 c1310 c1311) c1312) (br 133 (br 151 (br 149 c1313 (br 137 c1314 c1315)) (br 95 (br 136 c1316 (br 141 c1317 c1318)) (br 99 (br 149 c1319 (br 89 c1320 c1321)) c1322))) (br 95 c1323 c1324))))) (br 131 (br 139 c1325 (br 97 c1326 (br 136 c1327 c1328))) (br 145 (br 104 c1329 c1330) (br 124 c1331 (br 152 c1332 (br 166 (br 155 c1333 (br 95 c1334 c1335)) (br 89 (br 97 c1336 (br 133 c1337 c1338)) (br 82 c1339 c1340)))))))))))))))

private theorem forces (c : Nat → Bool)
    (h108 : c 108 = true) (h120 : c 120 = true) (h217 : c 217 = true)
    (hgap : ∀ i : Nat, 108 < i → i < 120 → c i = false) : Goal 218 c := by
  by_contra hn
  apply main_closed c hn
  · intro x hx hb
    rcases init_r_bits ⟨x, hx⟩ (by simpa [AtBit] using hb) with h | h | h
    · change x = 108 at h
      subst x
      exact h108
    · change x = 120 at h
      subst x
      exact h120
    · change x = 217 at h
      subst x
      exact h217
  · intro x hx hb
    obtain ⟨hlo, hhi⟩ := init_b_bits ⟨x, hx⟩ (by simpa [AtBit] using hb)
    exact hgap x hlo hhi

end OMA.W315RestrictedCertificates

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro c h108 h120 h217 hgap _
  exact OMA.W315RestrictedCertificates.forces c h108 h120 h217 hgap
