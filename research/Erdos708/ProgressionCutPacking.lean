import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace DenseIntervalCover

/-- After restricting an interval to any residue class modulo q, every short
coprime divisor supplies a progression with its original step in the quotient. -/
theorem compressed_progression (x : ℤ) {d q k M R : ℕ} (hd : 0 < d) (hq : 0 < q)
    (cop : d.Coprime q) (room : k*(d*q) ≤ M) :
    ∃ u : ℤ, ∀ j : ℕ, j < k →
      let y := (R : ℤ) + q * (u + j*(d : ℤ))
      x < y ∧ y ≤ x + M ∧ (d : ℤ) ∣ y := by
  let c := Nat.chineseRemainder cop 0 R
  have cd : (d : ℤ) ∣ (c.val : ℤ) := by
    exact_mod_cast Nat.modEq_zero_iff_dvd.mp c.property.1
  have cq : (q : ℤ) ∣ (c.val : ℤ) - R := Nat.modEq_iff_dvd.mp c.property.2.symm
  let m : ℤ := (d : ℤ)*q
  have hm : 0 < m := mul_pos (by exact_mod_cast hd) (by exact_mod_cast hq)
  let offset := ((c.val : ℤ)-x-1) % m
  have nonneg : 0 ≤ offset := Int.emod_nonneg _ hm.ne'
  have short : offset < m := Int.emod_lt_of_pos _ hm
  let z := x + 1 + offset
  have formula : z = (c.val : ℤ) - m * (((c.val : ℤ)-x-1) / m) := by
    dsimp [z, offset]
    rw [Int.emod_def]
    ring
  have dm : (d : ℤ) ∣ m := dvd_mul_right _ _
  have qm : (q : ℤ) ∣ m := dvd_mul_left _ _
  have dz : (d : ℤ) ∣ z := by
    rw [formula]
    exact dvd_sub cd (dm.trans (dvd_mul_right _ _))
  have qz : (q : ℤ) ∣ z-R := by
    rw [formula, sub_right_comm]
    exact dvd_sub cq (qm.trans (dvd_mul_right _ _))
  obtain ⟨u, hu⟩ := qz
  refine ⟨u, fun j hj => ?_⟩
  have start : (R : ℤ) + q*u = z := by linarith
  have expand : (R : ℤ) + q*(u+j*(d : ℤ)) = z+j*m := by
    rw [← start]
    dsimp [m]
    ring
  dsimp only
  rw [expand]
  have hlow : x < z := by dsimp [z]; omega
  have hhigh : z ≤ x + m := by dsimp [z]; omega
  have hj' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hj
  have cap : (k : ℤ)*m ≤ M := by
    dsimp [m]
    exact_mod_cast room
  have upper := mul_le_mul_of_nonneg_right hj' hm.le
  have lower : 0 ≤ (j : ℤ)*m := mul_nonneg (Int.natCast_nonneg _) hm.le
  exact ⟨by linarith, by linarith, dvd_add dz (dm.trans (dvd_mul_left _ _))⟩

#print axioms compressed_progression

end DenseIntervalCover
