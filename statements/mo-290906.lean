import Mathlib

/-!
# Abundance of "full" couples

Source: https://mathoverflow.net/questions/290906

Let `G` be a finite set and `𝒜 ⊆ 𝒫(G)`. For `Y ∈ 𝒜` let `𝒜_Y = {X ∈ 𝒜 : X ⊊ Y}` and let
`max(𝒜_Y)` be the set of inclusion-maximal members of `𝒜_Y`. An element `a ∈ G` is *full* in
`Y ∈ 𝒜`, written `F_𝒜(a, Y)`, if `a ∈ ⋂ max(𝒜_Y)`, and `F_𝒜(a, ·) = {Y ∈ 𝒜 : F_𝒜(a, Y)}`.

The question asks: does there exist a constant `C < 1` such that for every finite set `G` and
every `𝒜 ⊆ 𝒫(G)` there is `a ∈ G` with `|F_𝒜(a, ·)| / |𝒜| ≤ C`?

Conventions of this formalization.
* `G` is a finite type (`Fintype G`, with decidable equality) and `𝒜` is a `Finset (Finset G)`.
* The ratio `|F_𝒜(a, ·)| / |𝒜|` only makes sense for `𝒜 ≠ ∅`, and "there exists `a ∈ G`"
  needs `G ≠ ∅`, so both are assumed (`Nonempty G`, `A.Nonempty`). The ratio is taken in `ℝ`.
* The intersection of the empty family is `∅`: when `𝒜_Y = ∅` (equivalently, as everything is
  finite, `max(𝒜_Y) = ∅`), no `a` is full in `Y`. This is the convention of the question's own
  example, which says that for a down-set `𝒜` every `F_𝒜(x, ·)` is empty (with the other
  convention `⋂ ∅ = G`, every `x` would be full in `∅ ∈ 𝒜`). It is also the only non-degenerate
  reading: with `⋂ ∅ = G` the one-member family `𝒜 = {G}` gives `F_𝒜(a, ·) = 𝒜` for every `a`,
  so the answer would trivially be no. Finally it gives the smallest sets `F_𝒜(a, ·)`, so the
  existence claim below is the weakest reading: refuting it refutes the claim under the
  convention `⋂ ∅ = G` as well.
* `F_𝒜(a, Y)` follows the displayed definition `a ∈ ⋂ max(𝒜_Y)`; the question's first example
  ("`x` is full in `Y` iff `Y △ {x} ∉ 𝒜₁`") is consistent with it for `x ∈ Y`, but not for all
  `x ∉ Y` (for `x = d`, `Y = {a, b}` it would make `d` full although `d ∉ {a} = ⋂ max(𝒜₁_Y)`).
* The question is motivated by Frankl's union-closed sets conjecture through intersection-closed
  families, but it is asked for every `𝒜 ⊆ 𝒫(G)`, and so is `main`.

`main` states the existence of such a constant `C`, as asked.
-/

namespace OMA.S_mo_290906

/-- `𝒜_Y = {X ∈ 𝒜 : X ⊊ Y}`. -/
def below {G : Type} [DecidableEq G] (A : Finset (Finset G)) (Y : Finset G) :
    Finset (Finset G) :=
  A.filter (fun X => X ⊂ Y)

/-- `max(𝒜_Y)`: the members of `𝒜_Y` that are maximal for inclusion. -/
def maxBelow {G : Type} [DecidableEq G] (A : Finset (Finset G)) (Y : Finset G) :
    Finset (Finset G) :=
  (below A Y).filter (fun X => ∀ Z ∈ below A Y, ¬ X ⊂ Z)

/-- `F_𝒜(a, Y)`: `a ∈ ⋂ max(𝒜_Y)`, where the intersection of the empty family is `∅`
(so `a` is not full in `Y` when `max(𝒜_Y)` is empty). -/
abbrev IsFull {G : Type} [DecidableEq G] (A : Finset (Finset G)) (a : G) (Y : Finset G) :
    Prop :=
  (maxBelow A Y).Nonempty ∧ ∀ X ∈ maxBelow A Y, a ∈ X

/-- `F_𝒜(a, ·) = {Y ∈ 𝒜 : F_𝒜(a, Y)}`. -/
def fullSet {G : Type} [DecidableEq G] (A : Finset (Finset G)) (a : G) : Finset (Finset G) :=
  A.filter (fun Y => IsFull A a Y)

theorem main : ∃ C : ℝ, C < 1 ∧ ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G]
    (A : Finset (Finset G)), A.Nonempty →
    ∃ a : G, ((fullSet A a).card : ℝ) / (A.card : ℝ) ≤ C := by
  sorry

end OMA.S_mo_290906
