import Unitary625Range

namespace Unitary625Search

theorem range_join {lo a b : Nat} (left : rangeOk lo a = true)
    (right : rangeOk (lo + a) b = true) : rangeOk lo (a + b) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  by_cases ha : j < a
  · exact rangeOk_get left (lo + j) (by omega) (by omega)
  · exact rangeOk_get right (lo + j) (by omega) (by omega)

end Unitary625Search
