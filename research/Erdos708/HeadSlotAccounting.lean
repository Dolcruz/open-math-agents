import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Finset
namespace DenseIntervalCover.HeadSlots

/-- Retaining one slot per new physical host releases exactly one unit
of the budget for each discarded slot, including slots on an old host. -/
theorem saved_slots {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (slots kept : Finset ι) (old : Finset β) (host : ι → β)
    (sub : kept ⊆ slots) (uniqueHost : Set.InjOn host kept)
    (newHosts : kept.image host = slots.image host \ old) :
    (old ∪ slots.image host).card + (slots \ kept).card = old.card + slots.card := by
  have hcard := Finset.card_image_of_injOn uniqueHost
  rw [newHosts] at hcard
  have hdis : Disjoint old (slots.image host \ old) :=
    Finset.disjoint_left.mpr (fun x hx hx' => (Finset.mem_sdiff.mp hx').2 hx)
  have sets : old ∪ slots.image host = old ∪ (slots.image host \ old) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [sets, Finset.card_union_of_disjoint hdis, Finset.card_sdiff_of_subset sub]
  have := Finset.card_le_card sub
  omega

/-- A discarded auxiliary slot was assigned to at most one prime-power layer. -/
theorem lost_labels {ι : Type*} (lost : Finset ι) (layers : Finset ℕ)
    (label : ι → Option ℕ) :
    ∑ d ∈ layers, (lost.filter (fun i => label i = some d)).card ≤ lost.card := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ ∈ lost, 1 := by
      apply Finset.sum_le_sum
      intro i _
      cases h : label i with
      | none => simp
      | some v =>
        simp only [Option.some.injEq]
        rw [Finset.sum_ite_eq]
        split <;> omega
    _ = _ := by simp

theorem head_cut_constants :
    (4.2:ℚ)*0.16*0.70 < 0.49 ∧ (3.7:ℚ)*0.16*0.70 < 0.49 ∧
      (3.7:ℚ)*0.16 < 1 ∧ (2.1:ℚ)*0.16 < 1 := by norm_num

#print axioms saved_slots
#print axioms lost_labels
#print axioms head_cut_constants

end DenseIntervalCover.HeadSlots
