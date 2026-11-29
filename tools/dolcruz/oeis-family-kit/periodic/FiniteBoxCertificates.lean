import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Card

/-!
Reusable finite-box certificates for periodic graph proofs.

An injective map preserves cardinality. Rewriting image/filter cardinalities
through that map avoids computational duplicate removal in large finite boxes.
This transformation was used in the exact A320493 small-shell certificate.
-/
namespace DolcruzFiniteBox

def latticeBoxEmbedding (width height classes : ℕ) (offsetX offsetY : ℤ) :
    (Fin width × Fin height × Fin classes) ↪ (ℤ × ℤ × Fin classes) where
  toFun x := ((x.1.val : ℤ) - offsetX, (x.2.1.val : ℤ) - offsetY, x.2.2)
  inj' := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), h.2.2⟩

theorem card_filter_image_embedding {α β : Type*} [DecidableEq β]
    (e : α ↪ β) (s : Finset α) (p : β → Prop) [DecidablePred p] :
    ((s.image e).filter p).card = (s.filter (fun x => p (e x))).card := by
  rw [← Finset.map_eq_image, Finset.filter_map, Finset.card_map]
  rfl

theorem box_filtered_card (width height classes : ℕ) (offsetX offsetY : ℤ)
    (s : Finset (Fin width × Fin height × Fin classes))
    (p : (ℤ × ℤ × Fin classes) → Prop) [DecidablePred p] :
    ((s.image (latticeBoxEmbedding width height classes offsetX offsetY)).filter p).card =
      (s.filter (fun x => p (latticeBoxEmbedding width height classes offsetX offsetY x))).card :=
  card_filter_image_embedding _ _ _

end DolcruzFiniteBox
