import Unitary625Core
namespace Unitary625Search

def rangeOk (lo width : Nat) : Bool :=
  (List.range width).all (fun j => blockOk table 7054 (lo + j))

theorem rangeOk_get {lo width : Nat} (h : rangeOk lo width = true) (i : Nat)
    (hlo : lo ≤ i) (hhi : i < lo + width) : blockOk table 7054 i = true := by
  have hj : i - lo ∈ List.range width := List.mem_range.mpr (by omega)
  have hval := (List.all_eq_true.mp h) (i-lo) hj
  simpa only [Nat.add_sub_of_le hlo] using hval

end Unitary625Search