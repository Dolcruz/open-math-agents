import RoughCofactors

open Finset

namespace DenseIntervalCover

/-- Add one composite label to an ordered family of reservations. Only
earlier labels sharing a prime can use up hosts needed by this label. -/
theorem extend_block (D J : Finset ℕ) (U : ℕ → Finset ℕ) (d m : ℕ)
    (room : m + ∑ a ∈ D.filter (fun a => ¬ a.Coprime d), (U a).card ≤ multiples J d) :
    ∃ V ⊆ J.filter (fun b => d ∣ b), V.card = m ∧
      ∀ a ∈ D, ¬ a.Coprime d → Disjoint V (U a) := by
  classical
  let T := (D.filter (fun a => ¬ a.Coprime d)).biUnion U
  let H := J.filter (fun b => d ∣ b)
  have size : T.card ≤ ∑ a ∈ D.filter (fun a => ¬ a.Coprime d), (U a).card :=
    card_biUnion_le
  have count : H.card ≤ (H \ T).card + T.card := by
    have sub : H ⊆ (H \ T) ∪ T := by
      intro b hb
      by_cases h : b ∈ T
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hb, h⟩)
    exact (card_le_card sub).trans (card_union_le ..)
  change m + _ ≤ H.card at room
  obtain ⟨V, inc, eqn⟩ := exists_subset_card_eq (show m ≤ (H \ T).card by omega)
  refine ⟨V, inc.trans sdiff_subset, eqn, ?_⟩
  intro a ha h
  exact disjoint_left.mpr fun _ hv hu => (mem_sdiff.mp (inc hv)).2
    (mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨ha, h⟩, hu⟩)

/-- For every power of a prime, reservations for labels divisible by that
power are disjoint, and every selected element is divisible by the power. -/
theorem block_layers (D : Finset ℕ) (U : ℕ → Finset ℕ) (p j : ℕ) (hp : p.Prime)
    (hj : 0 < j) (divides : ∀ d ∈ D, ∀ b ∈ U d, d ∣ b)
    (separate : ∀ d ∈ D, ∀ e ∈ D, d ≠ e → ¬ d.Coprime e → Disjoint (U d) (U e)) :
    (∑ d ∈ D.filter (fun d => p^j ∣ d), (U d).card) ≤ multiples (D.biUnion U) (p^j) := by
  classical
  let T := D.filter (fun d => p^j ∣ d)
  have sep : (T : Set ℕ).PairwiseDisjoint U := by
    intro d hd e he hne
    obtain ⟨hd, hpd⟩ := mem_filter.mp hd
    obtain ⟨he, hpe⟩ := mem_filter.mp he
    apply separate d hd e he hne
    intro cop
    have pj := dvd_pow_self p hj.ne'
    exact hp.not_dvd_one (cop ▸ Nat.dvd_gcd (pj.trans hpd) (pj.trans hpe))
  change (∑ d ∈ T, (U d).card) ≤ _
  rw [← card_biUnion sep]
  apply card_le_card
  intro b hb
  obtain ⟨d, hd, hu⟩ := mem_biUnion.mp hb
  obtain ⟨hd, pow⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨d, hd, hu⟩, pow.trans (divides d hd b hu)⟩

#print axioms extend_block
#print axioms block_layers

end DenseIntervalCover
