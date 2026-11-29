import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4
import Mathlib

/-!
# Proof of `Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R4.H1`

Covers `Icc 1 N` with `q = (N + k - 1) / k` disjoint consecutive blocks of length `k`:
`B m = Icc (m * k + 1) ((m + 1) * k)`. No block `B m` can be wholly contained in `S` (since
it forms a `k`-AP of step `1`), so `(S ∩ B m).card ≤ k - 1` for every `m < q`, giving
`S.card ≤ q * (k - 1)` and hence `k * S.card ≤ (k - 1) * (k * q) ≤ (k - 1) * (N + k - 1)`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4.H1 := by
  intro k N S hk hS hfree
  let q : ℕ := (N + k - 1) / k
  let B (m : ℕ) : Finset ℕ := Finset.Icc (m * k + 1) ((m + 1) * k)
  have hcov : S ⊆ (Finset.range q).biUnion B := by
    intro x hx
    rcases Finset.mem_Icc.mp (hS hx) with ⟨hx1, hxN⟩
    have hq_mul : N ≤ q * k := by
      have hdiv : k * q + (N + k - 1) % k = N + k - 1 := Nat.div_add_mod (N + k - 1) k
      have hmod : (N + k - 1) % k < k := Nat.mod_lt (N + k - 1) (show 0 < k by omega)
      have hcomm : q * k = k * q := mul_comm q k
      omega
    refine Finset.mem_biUnion.mpr ⟨(x - 1) / k, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hlt : x - 1 < q * k := by omega
      exact (Nat.div_lt_iff_lt_mul (show 0 < k by omega)).mpr hlt
    · have hdiv : k * ((x - 1) / k) + (x - 1) % k = x - 1 := Nat.div_add_mod (x - 1) k
      have hmod : (x - 1) % k < k := Nat.mod_lt (x - 1) (show 0 < k by omega)
      have hcomm : (x - 1) / k * k = k * ((x - 1) / k) := mul_comm _ k
      have hsucc : ((x - 1) / k + 1) * k = (x - 1) / k * k + k := by ring
      refine Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hblock : ∀ m : ℕ, (S ∩ B m).card ≤ k - 1 := by
    intro m
    have hBcard : (B m).card = k := by
      dsimp only [B]
      rw [Nat.card_Icc]
      have : (m + 1) * k + 1 - (m * k + 1) = k := by
        have hm : (m + 1) * k = m * k + k := by ring
        omega
      exact this
    have hle : (S ∩ B m).card ≤ k := by
      calc (S ∩ B m).card ≤ (B m).card := Finset.card_le_card Finset.inter_subset_right
        _ = k := hBcard
    by_contra hgt
    have heq_card : (S ∩ B m).card = k := by omega
    have heq_set : S ∩ B m = B m :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hBcard, heq_card])
    apply hfree
    refine ⟨m * k + 1, 1, Nat.one_pos, fun i hi => ?_⟩
    have hmemB : m * k + 1 + i * 1 ∈ B m := by
      refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      have hm : (m + 1) * k = m * k + k := by ring
      omega
    rw [← heq_set] at hmemB
    exact (Finset.mem_inter.mp hmemB).1
  have hScard_le : S.card ≤ q * (k - 1) := by
    have h1 : S = (Finset.range q).biUnion (fun m => S ∩ B m) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter]
      constructor
      · intro hx
        obtain ⟨m, hm, hxB⟩ := Finset.mem_biUnion.mp (hcov hx)
        exact ⟨m, Finset.mem_range.mp hm, hx, hxB⟩
      · rintro ⟨_, _, hx, _⟩
        exact hx
    calc S.card
        = ((Finset.range q).biUnion (fun m => S ∩ B m)).card := by rw [← h1]
      _ ≤ ∑ m ∈ Finset.range q, (S ∩ B m).card := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Finset.range q, (k - 1) := Finset.sum_le_sum fun m _ => hblock m
      _ = q * (k - 1) := by simp
  have hkq : k * q ≤ N + k - 1 := Nat.mul_div_le (N + k - 1) k
  calc k * S.card
      ≤ k * (q * (k - 1)) := Nat.mul_le_mul_left k hScard_le
    _ = (k - 1) * (k * q) := by ring
    _ ≤ (k - 1) * (N + k - 1) := Nat.mul_le_mul_left (k - 1) hkq
