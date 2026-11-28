import Mathlib

open Finset

namespace DenseIntervalCover.SmoothCell

/-- Two compatible choices in the same smooth-part cell have at least the
cell label's worth of quotient length at their least common multiple. -/
theorem common_modulus {M c d f : ℕ} (hd : 0 < d)
    (left : (c*d)*(c*d) ≤ M*(d.gcd f))
    (right : (c*f)*(c*f) ≤ M*(d.gcd f)) :
    c*(c*(d.lcm f)) ≤ M := by
  have cross : (c*d)*(c*f) ≤ M*(d.gcd f) := by
    rcases le_total (c*d) (c*f) with h | h
    · exact (Nat.mul_le_mul_right _ h).trans right
    · exact (Nat.mul_le_mul_left _ h).trans left
  have step : c*(c*(d.lcm f))*(d.gcd f) ≤ M*(d.gcd f) := by
    calc
      _ = (c*c)*((d.gcd f)*(d.lcm f)) := by ring
      _ = (c*d)*(c*f) := by rw [Nat.gcd_mul_lcm]; ring
      _ ≤ _ := cross
  exact Nat.le_of_mul_le_mul_right step (Nat.gcd_pos_of_pos_left _ hd)

private theorem coprime_fiber {ι : Type*} (S : Finset ι) (d : ι → ℕ) (b : ℕ)
    (hit : ∀ i ∈ S, d i ∣ b)
    (compatible : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (d i).Coprime (d j)) :
    (∏ i ∈ S, d i) ∣ b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S fresh ih =>
    rw [prod_insert fresh]
    have cp : (d i).Coprime (∏ j ∈ S, d j) := Nat.coprime_prod_right_iff.mpr
      fun j hj => compatible i (mem_insert_self ..) j (mem_insert_of_mem hj)
        (fun e => fresh (e ▸ hj))
    exact cp.mul_dvd_of_dvd_of_dvd (hit i (mem_insert_self ..))
      (ih (fun j hj => hit j (mem_insert_of_mem hj))
        (fun j hj k hk => compatible j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)))

/-- The rows may share small primes. Every row is paid one full copy of c,
even if several pairwise coprime rough labels have the same representative. -/
theorem padded_product {ι : Type*} (S : Finset ι) (H : Finset ℕ) (c : ℕ)
    (quotient : ℕ → ℕ) (d f : ι → ℕ) (cap : S.card ≤ H.card)
    (parts : ∀ b ∈ H, b = c * quotient b) (inside : ∀ i ∈ S, f i ∈ H)
    (hit : ∀ i ∈ S, d i ∣ quotient (f i))
    (compatible : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i = f j → (d i).Coprime (d j)) :
    ∃ B ⊆ H, B.card = S.card ∧ (∏ i ∈ S, (c*d i)) ∣ ∏ b ∈ B, b := by
  classical
  obtain ⟨B, imageSub, sub, size⟩ := exists_subsuperset_card_eq
    (show S.image f ⊆ H from fun b hb => by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact inside i hi) card_image_le cap
  have maps : ∀ i ∈ S, f i ∈ B := fun i hi => imageSub (mem_image_of_mem _ hi)
  have rough : (∏ i ∈ S, d i) ∣ ∏ b ∈ B, quotient b := by
    rw [← prod_fiberwise_of_maps_to maps d]
    apply prod_dvd_prod_of_dvd
    intro b hb
    apply coprime_fiber
    · intro i hi
      obtain ⟨hi,eq⟩ := mem_filter.mp hi
      simpa only [eq] using hit i hi
    · intro i hi j hj neq
      obtain ⟨hi,ei⟩ := mem_filter.mp hi
      obtain ⟨hj,ej⟩ := mem_filter.mp hj
      exact compatible i hi j hj neq (ei.trans ej.symm)
  refine ⟨B,sub,size,?_⟩
  calc
    _ = c^S.card * (∏ i ∈ S, d i) := by simp [prod_mul_distrib]
    _ ∣ c^B.card * (∏ b ∈ B, quotient b) := by rw [size]; exact mul_dvd_mul_left _ rough
    _ = ∏ b ∈ B, (c*quotient b) := by simp [prod_mul_distrib]
    _ = _ := prod_congr rfl (fun b hb => (parts b (sub hb)).symm)

#print axioms common_modulus
#print axioms padded_product

end DenseIntervalCover.SmoothCell
