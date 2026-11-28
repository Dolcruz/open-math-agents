import Unitary625Prune

namespace Unitary625Search

def withNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (Nat.succ k)

theorem withNat_eq {α : Type} (n : Nat) (f : Nat → α) : withNat n f = f n := by
  cases n <;> rfl

def withList {α : Type} : List Nat → (List Nat → α) → α
  | [], f => f []
  | x :: xs, f => withNat x fun y => withList xs fun ys => f (y :: ys)

theorem withList_eq {α : Type} (xs : List Nat) (f : List Nat → α) : withList xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [withList, withNat_eq, ih]

def withTotals {α : Type} (r : Totals) (f : Totals → α) : α :=
  withNat r.num fun a => withNat r.den fun b => withList r.free fun xs => f ⟨a,b,xs⟩

theorem withTotals_eq {α : Type} (r : Totals) (f : Totals → α) : withTotals r f = f r := by
  simp only [withTotals, withNat_eq, withList_eq]

def valuePossibilities (r : Totals) (N B : Nat) : List Nat :=
  (cappedSubProds r.free (B / 2)).flatMap fun d =>
    (List.range (r.ledger + 1)).flatMap fun j =>
      (powerCandidates (5 ^ j * d) N B).filter fun p =>
        decide (N ≤ p ∧ p < B ∧ p ≠ 5 ∧ p ≠ 79 ∧ p ≠ 157 ∧ p ≠ 313) &&
          !composite suggestedDivisor p

theorem valuePossibilities_eq (r : Totals) (N B : Nat) :
    valuePossibilities r N B = possibilities r N B := by
  unfold valuePossibilities possibilities
  rw [cappedSubProds_flatMap]

def valueFast : Nat → Totals → Nat → Bool
  | 0, r, N => withTotals r fun r => tooLarge r || smallTail r (r.free.length + r.ledger) N
  | k+1, r, N => withTotals r fun r =>
    withNat (r.free.length + r.ledger) fun t => withNat (nextThreshold r N) fun J =>
    tooLarge r || smallTail r t J || (withNat (lastThreshold r t J) fun B =>
      smallTail r t B && (valuePossibilities r J B).all (fun p => withNat p fun p =>
        smallTail r t p || valueFast k (r.add p) (p+1)))

theorem valueFast_eq (k : Nat) (r : Totals) (N : Nat) : valueFast k r N = fastAudit k r N := by
  induction k generalizing r N with
  | zero => simp only [valueFast, withTotals_eq, fastAudit]
  | succ k ih => simp only [valueFast, withTotals_eq, withNat_eq, valuePossibilities_eq, ih, fastAudit]

def valueCut (k : Nat) (r : Totals) (N : Nat) (heavy : List Nat) : Bool :=
  withTotals r fun r => withNat (r.free.length + r.ledger) fun t =>
    withNat (nextThreshold r N) fun J => tooLarge r || smallTail r t J ||
      (withNat (lastThreshold r t J) fun B => smallTail r t B &&
        (valuePossibilities r J B).all fun p => withNat p fun p =>
          smallTail r t p || heavy.contains p || valueFast k (r.add p) (p+1))

theorem valueCut_eq (k : Nat) (r : Totals) (N : Nat) (heavy : List Nat) :
    valueCut k r N heavy = cutAudit k r N heavy := by
  simp only [valueCut, withTotals_eq, withNat_eq, valuePossibilities_eq, valueFast_eq, cutAudit]

def valueBlock (rows : Nat → Row) (size i : Nat) : Bool :=
  let v := rows i
  let s := snapshot rows v.depth i
  let ids := childIds v
  decide (v.depth < 42) &&
    (ids.all fun j => decide (j < size ∧ (rows j).parent = i ∧ (rows j).depth = v.depth + 1)) &&
    withNat (42 - v.depth - 1) fun k => withTotals s.1 fun r => withNat s.2 fun n =>
      withList (ids.map fun j => (rows j).prime) (valueCut k r n)

theorem valueBlock_eq (rows : Nat → Row) (size i : Nat) :
    valueBlock rows size i = blockOk rows size i := by
  simp only [valueBlock, blockOk, withNat_eq, withTotals_eq, withList_eq, valueCut_eq]

def valueRange (lo width : Nat) : Bool :=
  (List.range width).all (fun j => valueBlock table 7054 (lo+j))

theorem valueRange_eq (lo width : Nat) : valueRange lo width = rangeOk lo width := by
  simp only [valueRange, rangeOk, valueBlock_eq]

end Unitary625Search
