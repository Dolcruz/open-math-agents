import Unitary625Factors

/-! A search state retains the prime-product and the list of unused factors. -/

namespace Unitary625Search

def downward (X : List ℕ) : Prop :=
  ∀ x ∈ X, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ x + 1 → c ∈ X

theorem down_cons {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {p : ℕ}
    (hx : downward X) (hp : p ∈ P) (hmin : ∀ q ∈ P, q < p → q ∈ X) : downward (p :: X) := by
  intro x hxm c hc hc2 hc5 hd
  rw [List.mem_cons] at hxm
  apply List.mem_cons_of_mem
  rcases hxm with rfl | hg
  · have hcP := C.s1 c hc hc2 hc5 x hp hd
    have hcp := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hc hc2
      (C.hP x hp).1 (C.hP x hp).2 hd
    exact hmin c hcP (by have := hc.two_le; omega)
  · exact hx x hg c hc hc2 hc5 hd

theorem opens_cons {X : List ℕ} {p : ℕ}
    (hdown : downward X) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hpin : p ∉ X) (h313 : 313 ∈ X) :
    opens (p :: X) = p :: (opens X).filter (fun c => (p + 1) % c != 0) := by
  have hp313 : p ≠ 313 := fun e => hpin (e.symm ▸ h313)
  have hself : (p + 1) % p ≠ 0 := by
    rw [Nat.add_mod_left]
    have := hp.two_le
    simpa [Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hrest : X.all (fun x => (x + 1) % p != 0) = true := by
    rw [List.all_eq_true]
    intro x hx
    exact bne_iff_ne.mpr fun he => hpin (hdown x hx p hp hp2 hp5 (Nat.dvd_of_mod_eq_zero he))
  simp [opens, List.filter_filter, hp313, hself, hrest, hp.ne_one,
    Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

structure Totals where
  num : ℕ
  den : ℕ
  free : List ℕ

def totals (X : List ℕ) : Totals := ⟨succProd X, X.prod, opens X⟩

def Totals.add (r : Totals) (p : ℕ) : Totals :=
  ⟨(p + 1) * r.num, p * r.den, p :: r.free.filter (fun c => (p + 1) % c != 0)⟩

def Totals.ledger (r : Totals) : ℕ :=
  if (5 * r.num) % 625 == 0 then 0 else
  if (25 * r.num) % 625 == 0 then 1 else
  if (125 * r.num) % 625 == 0 then 2 else 3

def tooLarge (r : Totals) : Bool := 1250 * r.den ≤ 626 * r.num

def smallTail (r : Totals) (t n : ℕ) : Bool :=
  5 ≤ n && ((2^128+1) * 626 * r.num) * (n+1)^(t+1)
    < (2^128 * 1250 * r.den) * (n-1)^t * (n-3)

def nextThreshold (r : Totals) (N : ℕ) : ℕ :=
  max N (626 * r.num / (1250 * r.den - 626 * r.num) + 1)

def lastThreshold (r : Totals) (t N : ℕ) : ℕ :=
  let a := 2^128 * 1250 * r.den
  max 5 (max N ((2*t+4) * a / (a - (2^128+1)*626*r.num) + 1))

theorem smallTail_eq (X : List ℕ) (n : ℕ) :
    smallTail (totals X) ((totals X).free.length + (totals X).ledger) n = lowOk X n := by
  simp only [lowOk, smallTail, totals, Totals.ledger, ledgerLeft]
  rfl

theorem tooLarge_eq (X : List ℕ) : tooLarge (totals X) = upOk X := rfl
theorem nextThreshold_eq (X : List ℕ) (N : ℕ) : nextThreshold (totals X) N = jump X N := rfl

theorem lastThreshold_eq (X : List ℕ) (N : ℕ) :
    lastThreshold (totals X) ((totals X).free.length + (totals X).ledger) N = cutoff X N := rfl

theorem totals_cons {X : List ℕ} {p : ℕ} (hdown : downward X)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpin : p ∉ X) (h313 : 313 ∈ X) :
    totals (p :: X) = (totals X).add p := by
  simp [totals, Totals.add, List.prod_cons, succProd, opens_cons hdown hp hp2 hp5 hpin h313]

def possibilities (r : Totals) (N B : ℕ) : List ℕ :=
  (subProds r.free).flatMap fun d =>
    if 2 * d > B then [] else
    (List.range (r.ledger + 1)).flatMap fun j =>
      (powerCandidates (5 ^ j * d) N B).filter fun p =>
        decide (N ≤ p ∧ p < B ∧ p ≠ 5 ∧ p ≠ 79 ∧ p ≠ 157 ∧ p ≠ 313) &&
          !composite suggestedDivisor p

theorem least_mem_possibilities {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N B p : ℕ}
    (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup) (hp : p ∈ P) (hpX : p ∉ X)
    (hmin : ∀ c ∈ P, c < p → c ∈ X) (hN : N ≤ p) (hB : p < B) (hp5 : p ≠ 5)
    (hc : 79 ∈ X ∧ 157 ∈ X ∧ 313 ∈ X) :
    p ∈ possibilities (totals X) N B := by
  obtain ⟨d, hd, j, hj, hledger, i, hi, h⟩ := least_shape C hXP hXn hp hpX hmin
  have hj' : j ≤ (totals X).ledger := by
    change j ≤ ledgerLeft X
    unfold ledgerLeft
    split_ifs with h1 h2 h3
    · by_contra! hbad
      exact hledger (pow_mul_dvd (by omega : 1 ≤ j) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)))
    · by_contra! hbad
      exact hledger (pow_mul_dvd (by omega : 2 ≤ j) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)))
    · by_contra! hbad
      exact hledger (pow_mul_dvd (by omega : 3 ≤ j) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3)))
    · omega
  have hdB : ¬ 2 * d > B := by
    have hi2 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    have hj1 : 1 ≤ 5 ^ j := Nat.one_le_pow _ _ (by decide)
    have := Nat.mul_le_mul hi2 (Nat.le_mul_of_pos_left d (by omega : 0 < 5 ^ j))
    omega
  have hn79 : p ≠ 79 := fun e => hpX (e.symm ▸ hc.1)
  have hn157 : p ≠ 157 := fun e => hpX (e.symm ▸ hc.2.1)
  have hn313 : p ≠ 313 := fun e => hpX (e.symm ▸ hc.2.2)
  apply List.mem_flatMap.mpr
  refine ⟨d, hd, ?_⟩
  simp only [hdB, if_false]
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    prime_passes (C.hP p hp).1, and_true]
  exact ⟨mem_powerCandidates (by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h; omega)
    hi hN hB h, hN, hB, hp5, hn79, hn157, hn313⟩

def fastAudit : ℕ → Totals → ℕ → Bool
  | 0, r, N => tooLarge r || smallTail r (r.free.length + r.ledger) N
  | k + 1, r, N =>
    let t := r.free.length + r.ledger
    let J := nextThreshold r N
    let B := lastThreshold r t J
    tooLarge r || smallTail r t J ||
      (smallTail r t B && (possibilities r J B).all
        (fun p => smallTail r t p || fastAudit k (r.add p) (p + 1)))

theorem fast_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (h5 : 5 ∉ P) :
    ∀ k X N, fastAudit k (totals X) N = true → St P X [] N → downward X →
      (79 ∈ X ∧ 157 ∈ X ∧ 313 ∈ X) → False
  | 0, X, N, hg, h, _, _ => by
    simp only [fastAudit, tooLarge_eq, smallTail_eq, nextThreshold_eq, lastThreshold_eq, Bool.or_eq_true] at hg
    rcases hg with hu | hl
    · exact up_kill C h hu
    · exact low_kill C h hl
  | k + 1, X, N, hg, h, hw, hbase => by
    simp only [fastAudit, tooLarge_eq, smallTail_eq, nextThreshold_eq, lastThreshold_eq, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at hg
    have hj := jump_sound C h
    rcases hg with (hu | hl) | ⟨hcut, hall⟩
    · exact up_kill C h hu
    · exact low_kill C hj hl
    let B := cutoff X (jump X N)
    by_cases hb : ∀ p ∈ P, p < B → p ∈ X
    · exact low_kill C ⟨h.1, h.2.1, h.2.2.1, hb⟩ hcut
    push Not at hb
    obtain ⟨q, hqP, hqB, hqX⟩ := hb
    let Q := P.filter (fun p => p ∉ X)
    have hq : q ∈ Q := Finset.mem_filter.mpr ⟨hqP, hqX⟩
    have hne : Q.Nonempty := ⟨q, hq⟩
    let p := Q.min' hne
    have hpQ : p ∈ Q := Finset.min'_mem Q hne
    obtain ⟨hpP, hpX⟩ := Finset.mem_filter.mp hpQ
    have hmin : ∀ c ∈ P, c < p → c ∈ X := by
      intro c hc hcp
      by_contra hcX
      exact (not_le_of_gt hcp) (Finset.min'_le Q c (Finset.mem_filter.mpr ⟨hc, hcX⟩))
    have hpB : p < B := (Finset.min'_le Q q hq).trans_lt hqB
    have hJ : jump X N ≤ p := by by_contra! hh; exact hpX (hj.2.2.2 p hpP hh)
    have hp5 : p ≠ 5 := fun he => h5 (he ▸ hpP)
    have hpIn := least_mem_possibilities C h.1 h.2.1 hpP hpX hmin hJ hpB hp5 hbase
    have hsp : St P X [] p := ⟨h.1, h.2.1, h.2.2.1, hmin⟩
    rcases hall p hpIn with hl | ht
    · exact low_kill C hsp hl
    · rw [← totals_cons hw (C.hP p hpP).1 (C.hP p hpP).2 hp5 hpX hbase.2.2] at ht
      refine fast_sound C h5 k (p :: X) (p + 1) ht ?_ (down_cons C hw hpP hmin) ?_
      swap
      · exact ⟨List.mem_cons_of_mem _ hbase.1, List.mem_cons_of_mem _ hbase.2.1,
          List.mem_cons_of_mem _ hbase.2.2⟩
      have hin := incl hsp hpP hpX
      refine ⟨hin.1, hin.2.1, hin.2.2.1, fun x hx hxp => ?_⟩
      by_cases hxp' : x = p
      · simp [hxp']
      · exact List.mem_cons_of_mem _ (hmin x hx (by omega))

def heavyCases (k : ℕ) (r : Totals) : List ℕ → Prop
  | [] => True
  | p :: ps => fastAudit k (r.add p) (p + 1) = true ∧ heavyCases k r ps

theorem heavy_mem {k : ℕ} {r : Totals} : ∀ {ps : List ℕ}, heavyCases k r ps →
    ∀ p ∈ ps, fastAudit k (r.add p) (p + 1) = true
  | [], _, _, h => (List.not_mem_nil h).elim
  | _ :: _, hs, p, hp => by
    rcases List.mem_cons.mp hp with rfl | h
    · exact hs.1
    · exact heavy_mem hs.2 p h

def cutAudit (k : ℕ) (r : Totals) (N : ℕ) (heavy : List ℕ) : Bool :=
  let t := r.free.length + r.ledger
  let J := nextThreshold r N
  let B := lastThreshold r t J
  tooLarge r || smallTail r t J ||
    (smallTail r t B && (possibilities r J B).all (fun p =>
      smallTail r t p || heavy.contains p || fastAudit k (r.add p) (p + 1)))

theorem combine {k N : ℕ} {r : Totals} {heavy : List ℕ}
    (h : cutAudit k r N heavy = true) (hh : heavyCases k r heavy) :
    fastAudit (k + 1) r N = true := by
  simp only [cutAudit, fastAudit, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
  rcases h with h | ⟨hc, ha⟩
  · exact Or.inl h
  · refine Or.inr ⟨hc, fun p hp => ?_⟩
    rcases ha p hp with (hl | hmem) | hn
    · exact Or.inl hl
    · exact Or.inr (heavy_mem hh p (List.contains_iff_mem.mp hmem))
    · exact Or.inr hn

end Unitary625Search
