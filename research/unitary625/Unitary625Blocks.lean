import Unitary625Fast

/-! A table names the roots of independently checkable subtrees. -/
namespace Unitary625Search

structure Row where
  parent : ℕ
  prime : ℕ
  firstChild : ℕ
  childCount : ℕ
  depth : ℕ

def snapshot (rows : ℕ → Row) : ℕ → ℕ → Totals × ℕ
  | 0, _ => (totals [79,157,313], 3)
  | k+1, i =>
    let v := rows i
    ((snapshot rows k v.parent).1.add v.prime, v.prime + 1)

def childIds (r : Row) : List ℕ := (List.range r.childCount).map (fun n => r.firstChild + n)

def blockOk (rows : ℕ → Row) (size i : ℕ) : Bool :=
  let v := rows i
  let s := snapshot rows v.depth i
  let ids := childIds v
  decide (v.depth < 42) &&
    (ids.all fun j => decide (j < size ∧ (rows j).parent = i ∧ (rows j).depth = v.depth + 1)) &&
    cutAudit (42 - v.depth - 1) s.1 s.2 (ids.map fun j => (rows j).prime)

theorem heavy_of_children {k : ℕ} {r : Totals} (primeAt : ℕ → ℕ) :
    ∀ (ids : List ℕ),
    (∀ j ∈ ids, fastAudit k (r.add (primeAt j)) (primeAt j + 1) = true) →
    heavyCases k r (ids.map primeAt)
  | [], _ => trivial
  | j :: js, h => ⟨h j List.mem_cons_self,
    heavy_of_children primeAt js (fun a ha => h a (List.mem_cons_of_mem j ha))⟩

theorem blocks_sound (rows : ℕ → Row) (size : ℕ) (allRows : ∀ i < size, blockOk rows size i = true)
    (hsize : 0 < size) (hroot : (rows 0).depth = 0) :
    fastAudit 42 (totals [79,157,313]) 3 = true := by
  have proof : ∀ k i, i < size → 42 - (rows i).depth = k →
      fastAudit k (snapshot rows (rows i).depth i).1 (snapshot rows (rows i).depth i).2 = true := by
    intro k
    induction k with
    | zero =>
      intro i hi he
      have h := allRows i hi
      have hd : (rows i).depth < 42 := of_decide_eq_true
        ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1)
      omega
    | succ k ih =>
      intro i hi he
      have h := allRows i hi
      simp only [blockOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨hd, hedges⟩, hcomp⟩ := h
      apply combine (heavy := (childIds (rows i)).map (fun j => (rows j).prime))
      · have hk : 42 - (rows i).depth - 1 = k := by omega
        rwa [hk] at hcomp
      · apply heavy_of_children
        intro j hj
        obtain ⟨hsizej, hparent, hdep⟩ := hedges j hj
        have hres := ih j hsizej (by omega)
        rw [hdep, snapshot, hparent] at hres
        exact hres
  have h := proof 42 0 hsize (by simp only [hroot, Nat.sub_zero])
  simpa only [hroot, snapshot] using h

end Unitary625Search
