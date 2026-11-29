import LatticeGadget
import Mathlib.Tactic.Positivity

namespace OMA.LatticeGadget

def tableValue (table : ℕ → ℕ) (n : ℕ) : ℕ := table n

/-- A finite square-root test for a positive lattice squared norm. -/
def normCheck (n : ℕ) : Bool :=
  decide (0 < n) && (List.range (Nat.sqrt n + 1)).any (fun x =>
    x ^ 2 + Nat.sqrt (n - x ^ 2) ^ 2 == n)

def sameBinBefore (table : ℕ → ℕ) (n b : ℕ) : List ℕ :=
  (List.range n).filter (fun p => decide (0 < p) && (tableValue table p == b))

/-- The coordinates exhibit an actual triangle, not merely a Heron square. -/
def witnessCheck (table : ℕ → ℕ) (n b : ℕ) (w : Point × Point) : Bool :=
  let p := (normSq w.1).toNat
  let q := (normSq w.2).toNat
  decide (0 < p) && decide (p < q) && decide (q < n) &&
    (tableValue table p == b) && (tableValue table q == b) &&
    (distSq w.1 w.2 == (n : ℤ)) && decide (det w.1 w.2 ≠ 0)

def rowCheck (table : ℕ → ℕ) (witnesses : ℕ → ℕ → Point × Point)
    (n : ℕ) : Bool :=
  let b := tableValue table n
  if b = 0 then !(normCheck n)
  else
    normCheck n &&
    ((sameBinBefore table n b).all (fun p =>
      (sameBinBefore table n b).all (fun q =>
        !(decide (p < q)) || !(heronPossible p q n)))) &&
    ((List.range b).all (fun j =>
      (j == 0) || witnessCheck table n j (witnesses n j)))

def certificateCheck (table : ℕ → ℕ) (witnesses : ℕ → ℕ → Point × Point)
    (bound : ℕ) : Bool :=
  (List.range bound).all (rowCheck table witnesses)

theorem normCheck_iff {n : ℕ} : normCheck n = true ↔ isNorm n := by
  simp only [normCheck, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    beq_iff_eq, List.mem_range]
  constructor
  · rintro ⟨hn, x, hx, heq⟩
    exact ⟨hn, x, Nat.sqrt (n - x ^ 2), heq⟩
  · rintro ⟨hn, x, y, hxy⟩
    have hx2 : x ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by nlinarith)
    have hy : n - x ^ 2 = y ^ 2 := by omega
    exact ⟨hn, x, by omega, by simpa [hy, Nat.sqrt_eq'] using hxy⟩

theorem witnessCheck_sound {table : ℕ → ℕ} {n b : ℕ} {w : Point × Point}
    (h : witnessCheck table n b w = true) : blocked (tableValue table) n b := by
  simp only [witnessCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hp, hpq⟩, hqn⟩, hpb⟩, hqb⟩, hd⟩, hdet⟩
  refine ⟨(normSq w.1).toNat, (normSq w.2).toNat, hp, hpq, hqn, hpb, hqb,
    w.1, w.2, ?_, ?_, hd, hdet⟩
  · have hn : 0 ≤ normSq w.1 := by
      unfold normSq
      positivity
    exact (Int.toNat_of_nonneg hn).symm
  · have hn : 0 ≤ normSq w.2 := by
      unfold normSq
      positivity
    exact (Int.toNat_of_nonneg hn).symm

theorem rowCheck_sound {table : ℕ → ℕ} {witnesses : ℕ → ℕ → Point × Point}
    {n : ℕ} (h : rowCheck table witnesses n = true) :
    (isNorm n →
      0 < tableValue table n ∧ ¬ blocked (tableValue table) n (tableValue table n) ∧
      ∀ b, 0 < b → b < tableValue table n → blocked (tableValue table) n b) ∧
    (¬ isNorm n → tableValue table n = 0) := by
  by_cases hb : tableValue table n = 0
  · have hn : ¬ isNorm n := by
      intro hn
      have ht := normCheck_iff.mpr hn
      simp [rowCheck, hb, ht] at h
    exact ⟨fun hn' => False.elim (hn hn'), fun _ => hb⟩
  · simp only [rowCheck, hb, ↓reduceIte, Bool.and_eq_true] at h
    rcases h with ⟨⟨hn, ha⟩, hr⟩
    have hn' : isNorm n := normCheck_iff.mp hn
    refine ⟨fun _ => ⟨by omega, ?_, ?_⟩, fun hf => False.elim (hf hn')⟩
    · rintro ⟨p, q, hp, hpq, hqn, hpb, hqb, ht⟩
      have hpm : p ∈ sameBinBefore table n (tableValue table n) := by
        simp [sameBinBefore, hp, hpb, hpq.trans hqn]
      have hqm : q ∈ sameBinBefore table n (tableValue table n) := by
        have hq : 0 < q := hp.trans hpq
        simp [sameBinBefore, hq, hqb, hqn]
      have haa := List.all_eq_true.mp (List.all_eq_true.mp ha p hpm) q hqm
      have hh := triangle_heron ht
      simp [hpq, hh] at haa
    · intro b hpos hlt
      have hbmem : b ∈ List.range (tableValue table n) := List.mem_range.mpr hlt
      have hrb := List.all_eq_true.mp hr b hbmem
      have hb0 : b ≠ 0 := by omega
      simp only [Bool.or_eq_true, beq_iff_eq] at hrb
      exact witnessCheck_sound (hrb.resolve_left hb0)

theorem certificateCheck_sound {table : ℕ → ℕ} {witnesses : ℕ → ℕ → Point × Point}
    {bound : ℕ} (h : certificateCheck table witnesses bound = true)
    {n : ℕ} (hn : n < bound) :
    (isNorm n →
      0 < tableValue table n ∧ ¬ blocked (tableValue table) n (tableValue table n) ∧
      ∀ b, 0 < b → b < tableValue table n → blocked (tableValue table) n b) ∧
    (¬ isNorm n → tableValue table n = 0) := by
  apply rowCheck_sound
  exact List.all_eq_true.mp h n (List.mem_range.mpr hn)

#print axioms certificateCheck_sound

end OMA.LatticeGadget
