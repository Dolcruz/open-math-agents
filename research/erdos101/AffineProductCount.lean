import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped Pointwise

namespace AffineProductCount

/-- Product triples in three sets are bounded by the quotient energy of one union. -/
theorem quotient_energy_bound {G : Type*} [Group G] [DecidableEq G]
    (A B C : Finset G) :
    let D := A⁻¹ ∪ B
    ((A ×ˢ B).filter (fun x => x.1 * x.2 ∈ C)).card ^ 2 ≤
      C.card * (D⁻¹).mulEnergy D := by
  dsimp only
  have incl : A ⊆ (A⁻¹ ∪ B)⁻¹ := by
    intro x hx
    exact Finset.mem_inv'.mpr (Finset.mem_union_left _ (Finset.inv_mem_inv hx))
  exact (Finset.card_sq_le_card_mul_mulEnergy A B C).trans
    (Nat.mul_le_mul_left _ (Finset.mulEnergy_mono incl Finset.subset_union_right))

/-- The inverse affine transformation has coordinates `(1/x,-y/x)`.
The preimage of a line is given by another linear equation. -/
theorem inverse_line_preimage {x y u v w : ℝ} (hx : x ≠ 0) :
    u * (1/x) + v * (-y/x) = w ↔ w*x + v*y = u := by
  field_simp [hx]
  constructor <;> intro h <;> linarith

end AffineProductCount
