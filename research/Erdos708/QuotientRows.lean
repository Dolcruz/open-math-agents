import ProgressionCover

open Finset
namespace DenseIntervalCover.QuotientRows

/-- Scaling the available host progression by c supplies every divisor
layer of an arbitrary set of different scaled indices from the prefix. -/
theorem prefix_layer {g h q x K : ℕ} (hg : 0 < g) (cop : q.Coprime h)
    {S : Finset ℕ} (inside : S ⊆ Ioc 0 K) :
    (S.filter (fun k => g*q ∣ (g*h)*k)).card ≤
      ((Ioc x (x+K)).filter (fun k => g*q ∣ (g*h)*k)).card := by
  have eqn (k : ℕ) : g*q ∣ (g*h)*k ↔ q ∣ k := by
    rw [Nat.mul_assoc, Nat.mul_dvd_mul_iff_left hg]
    exact ⟨cop.dvd_of_dvd_mul_left, fun hk => hk.trans (dvd_mul_left ..)⟩
  simp only [eqn]
  calc
    _ ≤ multiples (Ioc 0 K) q := card_le_card (filter_subset_filter _ inside)
    _ = _ := prefix_count K q
    _ ≤ _ := (shift K x q).1

/-- A complete host residue class supplies at least floor(K/d) at every
layer d coprime to its increment Q, independently of its starting point. -/
theorem residue_lower (K x r : ℕ) {Q d : ℕ}
    (hQ : 0 < Q) (hd : 0 < d) (cop : Q.Coprime d) :
    K/d ≤ multiples ((Ioc x (x+K*Q)).filter (fun a => Nat.ModEq Q a r)) d := by
  let w := Nat.chineseRemainder cop r 0
  have lower := (residue_count (K*Q) x (Q*d) w.val (Nat.mul_pos hQ hd)).1
  have sub : (Ioc x (x+K*Q)).filter (fun a => Nat.ModEq (Q*d) a w.val) ⊆
      ((Ioc x (x+K*Q)).filter (fun a => Nat.ModEq Q a r)).filter (fun a => d ∣ a) := by
    intro a ha
    obtain ⟨mem, rem⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem,
      (rem.of_dvd (dvd_mul_right Q d)).trans w.property.1⟩,
      Nat.modEq_zero_iff_dvd.mp ((rem.of_dvd (dvd_mul_left d Q)).trans w.property.2)⟩
  simpa only [Nat.mul_comm Q d, Nat.mul_div_mul_right K d hQ, multiples] using
    lower.trans (card_le_card sub)

theorem residue_layer {A : Finset ℕ} {K x y Q r s d : ℕ}
    (hQ : 0 < Q) (hd : 0 < d) (cop : Q.Coprime d) (unit : s.Coprime Q)
    (inside : A ⊆ Ioc y (y+K*Q)) (colour : ∀ a ∈ A, Nat.ModEq Q a s) :
    multiples A d ≤
      multiples ((Ioc x (x+K*Q)).filter (fun a => Nat.ModEq Q a r)) d + 1 :=
  (progression_layer hQ hd unit inside colour).trans
    (Nat.add_le_add_right (residue_lower K x r hQ hd cop) 1)

#print axioms prefix_layer
#print axioms residue_lower
#print axioms residue_layer

end DenseIntervalCover.QuotientRows
