import Verified396R16

namespace Erdos396EightOffsets

open Finset

theorem eight_offsets :
    ∃ t : ℕ, ∀ i ∈ ({0,1,2,3,5,6,10,16} : Finset ℕ),
      let n := 2431*Nat.factorial 18*(t+1)-1
      let q := 2431*Nat.factorial 18/(i+1)*(t+1)-1
      ∀ p ∈ q.primeFactors, q.factorization p ≤ carryCount n p := by
  refine ⟨21091906038406322441406123805118420392527322984, ?_⟩
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun p _ => row_0 p
  · exact fun p _ => row_1 p
  · exact fun p _ => row_2 p
  · exact fun p _ => row_3 p
  · exact fun p _ => row_5 p
  · exact fun p _ => row_6 p
  · exact fun p _ => row_10 p
  · exact fun p _ => row_16 p

#print axioms eight_offsets

end Erdos396EightOffsets
