import Mathlib

/-!
# Continuous complex representations of totally disconnected groups

Source: https://mathoverflow.net/questions/5077 (asked by the MathOverflow user in the
question "Continuous representations G_F → GL_n(C) are actually continuous for the
discrete topology").

For the absolute Galois group `G_F` of a finite extension `F` of `ℚ_p`, every continuous
representation `ρ : G_F → GL_n(ℂ)` is continuous for the discrete topology on `GL_n(ℂ)`.
The question asks whether there is a proof using only that `G_F` is totally disconnected,
and explicitly: "Does this statement hold for any totally disconnected group?"

`main` states exactly that claim for every totally disconnected topological group `G`
and every `n`: each continuous homomorphism `G →* GL_n(ℂ)` (with the usual topology on
`GL_n(ℂ) = (Matrix (Fin n) (Fin n) ℂ)ˣ`) is continuous for the discrete topology `⊥`
on `GL_n(ℂ)`.
-/

namespace OMA.S_mo_5077

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G] (n : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ),
    Continuous ρ → @Continuous G (Matrix.GeneralLinearGroup (Fin n) ℂ) _ ⊥ ρ := by
  sorry

end OMA.S_mo_5077
