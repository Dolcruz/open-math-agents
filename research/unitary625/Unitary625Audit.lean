import Unitary625Least

/-! Soundness of a bounded-height certificate with unbounded prime tails. -/

namespace Unitary625Search

def jump (X : List ℕ) (N : ℕ) : ℕ :=
  let a := 626 * succProd X
  max N (a / (1250 * X.prod - a) + 1)

theorem jump_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N : ℕ}
    (h : St P X [] N) : St P X [] (jump X N) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hlt => ?_⟩
  by_contra hpX
  have hn : N ≤ p := by by_contra! he; exact hpX (h.2.2.2 p hp he)
  have hu : ¬ upOk (p :: X) = true := fun he => up_kill C (incl h hp hpX) he
  simp only [upOk, decide_eq_true_eq, not_le, succProd, List.map_cons, List.prod_cons] at hu
  let a := 626 * succProd X
  let b := 1250 * X.prod
  have hb : a * (p + 1) < b * p := by
    dsimp [a, b, succProd]
    nlinarith only [hu]
  have hab : a ≤ b := by
    by_contra! he
    have := Nat.mul_le_mul_right p he.le
    nlinarith
  have he := Nat.sub_add_cancel hab
  have hprod := congrArg (· * p) he
  have hq : a < p * (b - a) := by nlinarith only [hb, hprod]
  have hb0 : 0 < b - a := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hq
  have hltp := (Nat.div_lt_iff_lt_mul hb0).mpr hq
  change p < max N (a / (b - a) + 1) at hlt
  omega

def cutoff (X : List ℕ) (N : ℕ) : ℕ :=
  let target := 2 ^ 128 * 1250 * X.prod
  let current := (2 ^ 128 + 1) * 626 * succProd X
  let t := (opens X).length + ledgerLeft X
  max 5 (max N ((2 * t + 4) * target / (target - current) + 1))

def audit (f : ℕ → ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, X, N => upOk X || lowOk X N
  | k + 1, X, N =>
    let J := jump X N
    let B := cutoff X J
    upOk X || lowOk X J ||
      (lowOk X B && (pool f X J B).all (fun p => lowOk X p || audit f k (p :: X) (p + 1)))

theorem audit_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (h5 : 5 ∉ P) (f : ℕ → ℕ) :
    ∀ k X N, audit f k X N = true → St P X [] N → False
  | 0, X, N, hg, h => by
    simp only [audit, Bool.or_eq_true] at hg
    rcases hg with hu | hl
    · exact up_kill C h hu
    · exact low_kill C h hl
  | k + 1, X, N, hg, h => by
    simp only [audit, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at hg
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
    have hpIn := least_mem_pool C f h.1 h.2.1 hpP hpX hmin hJ hpB hp5
    have hsp : St P X [] p := ⟨h.1, h.2.1, h.2.2.1, hmin⟩
    rcases hall p hpIn with hl | ht
    · exact low_kill C hsp hl
    · apply audit_sound C h5 f k (p :: X) (p + 1) ht
      have hin := incl hsp hpP hpX
      refine ⟨hin.1, hin.2.1, hin.2.2.1, fun x hx hxp => ?_⟩
      by_cases hxp' : x = p
      · simp [hxp']
      · exact List.mem_cons_of_mem _ (hmin x hx (by omega))

end Unitary625Search
