import Mathlib

open Finset
namespace DenseIntervalCover

/-- Count ordered pairs of positions that are both multiples of the same
modulus. Their nonzero difference is shorter than the interval. -/
theorem short_divisor_packing {x M P B : ℕ} (G Y : Finset ℕ)
    (inside : Y ⊆ Ioc x (x+M))
    (room : ∀ d ∈ G, P ≤ (Y.filter (fun u => d ∣ u)).card)
    (divisors : ∀ m, 0 < m → m < M → m.divisors.card ≤ B) :
    G.card * (P*(P-1)) ≤ (Y.card*(Y.card-1))*B := by
  classical
  let hit (d : ℕ) (u : ℕ × ℕ) := d ∣ u.1 ∧ d ∣ u.2
  have row (d : ℕ) (hd : d ∈ G) :
      P*(P-1) ≤ (Y.offDiag.filter (hit d)).card := by
    have eqn : Y.offDiag.filter (hit d) = (Y.filter (fun u => d ∣ u)).offDiag := by
      ext u
      simp only [hit, mem_filter, mem_offDiag]
      tauto
    rw [eqn, offDiag_card]
    simpa [Nat.mul_sub_left_distrib] using
      Nat.mul_le_mul (room d hd) (Nat.sub_le_sub_right (room d hd) 1)
  have col (u : ℕ × ℕ) (hu : u ∈ Y.offDiag) :
      (G.filter (fun d => hit d u)).card ≤ B := by
    obtain ⟨h1,h2,ne⟩ := mem_offDiag.mp hu
    have a := mem_Ioc.mp (inside h1)
    have b := mem_Ioc.mp (inside h2)
    by_cases lt : u.1 < u.2
    · apply le_trans _ (divisors (u.2-u.1) (by omega) (by omega))
      apply card_le_card
      intro d hd
      have h := (mem_filter.mp hd).2
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_sub h.2 h.1, by omega⟩
    · apply le_trans _ (divisors (u.1-u.2) (by omega) (by omega))
      apply card_le_card
      intro d hd
      have h := (mem_filter.mp hd).2
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_sub h.1 h.2, by omega⟩
  calc
    _ = ∑ _ ∈ G, P*(P-1) := by simp
    _ ≤ ∑ d ∈ G, (Y.offDiag.filter (hit d)).card := sum_le_sum row
    _ = ∑ u ∈ Y.offDiag, (G.filter (fun d => hit d u)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ Y.offDiag, B := sum_le_sum col
    _ = _ := by simp [Nat.mul_sub_left_distrib]

#print axioms short_divisor_packing

end DenseIntervalCover
