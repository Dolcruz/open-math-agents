import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

namespace Erdos396ShiftIrreducible

open Polynomial IntermediateField

/-- A prime dividing the normalized constant coefficient just once works for every exponent. -/
theorem irreducible_comp_power {f : ℚ[X]} (irr : Irreducible f) (monic : f.Monic)
    {q t : ℕ} [Fact q.Prime] (val : padicValRat q (f.coeff 0)=1) (ht : 0<t) :
    Irreducible (f.comp (X^t)) := by
  classical
  let G := f.comp (X^t)
  have degree : G.natDegree = f.natDegree*t := by
    dsimp [G]
    rw [natDegree_comp,natDegree_X_pow]
  have pos : 0<G.natDegree := degree ▸ Nat.mul_pos irr.natDegree_pos ht
  have G0 : G≠0 := fun h => by simp [h] at pos
  obtain ⟨g,hg,dvd⟩ := exists_irreducible_of_natDegree_pos pos
  let _ : Fact (Irreducible g) := ⟨hg⟩
  let E := AdjoinRoot g
  let _ : FiniteDimensional ℚ E := (AdjoinRoot.powerBasis hg.ne_zero).finite
  let x : E := AdjoinRoot.root g
  let y := x^t
  have evG : aeval x G=0 := (AdjoinRoot.aeval_eq G).trans (AdjoinRoot.mk_eq_zero.mpr dvd)
  have evf : aeval y f=0 := by simpa [G,aeval_comp,y] using evG
  have mf : minpoly ℚ y=f := by
    have he := minpoly.Irreducible.eq_minpoly irr evf
    simpa [monic.leadingCoeff] using he.symm
  have hy : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
  let K := ℚ⟮y⟯
  have nk : Module.finrank ℚ K=f.natDegree := (adjoin.finrank hy).trans (congrArg natDegree mf)
  have ne : Module.finrank ℚ E=g.natDegree :=
    (AdjoinRoot.powerBasis hg.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hg.ne_zero)
  let pb := adjoin.powerBasis hy
  have normK := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  rw [adjoin.powerBasis_gen,IntermediateField.minpoly_gen,mf] at normK
  have nonzero : f.coeff 0≠0 := by intro h; simp [h] at val
  have vk := congrArg (padicValRat q) normK
  rw [padicValRat.mul (pow_ne_zero _ (by norm_num : (-1:ℚ)≠0)) nonzero,
    padicValRat.pow,val] at vk
  simp at vk
  have nv := Algebra.norm_eq_norm_adjoin ℚ y
  change Algebra.norm ℚ (x^t) = _ at nv
  rw [map_pow] at nv
  have vals := congrArg (padicValRat q) nv
  simp only [padicValRat.pow,vk,mul_one] at vals
  have td : t ∣ Module.finrank K E := by
    have hz : (t:ℤ) ∣ (Module.finrank K E:ℤ) := ⟨_,vals.symm⟩
    exact_mod_cast hz
  have tower := Module.finrank_mul_finrank ℚ K E
  rw [nk,ne] at tower
  have low := Nat.mul_le_mul_left f.natDegree (Nat.le_of_dvd Module.finrank_pos td)
  have eq := associated_of_dvd_of_natDegree_le dvd G0 (by rw [degree,←tower]; exact low)
  exact eq.irreducible hg

theorem irreducible_shift_power {f : ℚ[X]} (irr : Irreducible f) (monic : f.Monic)
    {a : ℚ} {q t : ℕ} [Fact q.Prime] (val : padicValRat q (f.eval a)=1) (ht : 0<t) :
    Irreducible (f.comp (X^t+C a)) := by
  have shifted : Irreducible (taylor a f) := by
    change Irreducible (taylorEquiv a f)
    exact (MulEquiv.irreducible_iff (taylorEquiv a)).mpr irr
  have hm : (taylor a f).Monic := (leadingCoeff_taylor a f).trans monic
  have one : padicValRat q ((taylor a f).coeff 0)=1 := by rwa [taylor_coeff_zero]
  have lift := irreducible_comp_power shifted hm one ht
  simpa only [taylor_apply,comp_assoc,add_comp,X_comp,C_comp] using lift

private def witness : Fin 18 → ℕ := ![11,2,97,3,5,2,3,23,7,2,89,11,3,2,5,3,83,2]

/-- The same eighteen consecutive shifts are irreducible for every positive degree. -/
theorem eighteen_irreducible (i : Fin 18) {t : ℕ} (ht : 0<t) :
    Irreducible (X^t+C ((99-i.val:ℕ):ℚ)) := by
  have check : ∀ j : Fin 18, (witness j).Prime ∧
      padicValNat (witness j) (99-j.val)=1 := by decide +kernel
  have h := check i
  let _ : Fact (witness i).Prime := ⟨h.1⟩
  let a : ℚ := (99-i.val : ℕ)
  have val : padicValRat (witness i) a=1 := by
    change padicValRat (witness i) ((99-i.val:ℕ):ℚ)=1
    rw [padicValRat.of_nat,h.2]
    rfl
  have irr : Irreducible (X+C a) := by
    simpa using irreducible_X_sub_C (-a)
  have monic : (X+C a).Monic := monic_X_add_C a
  have atzero : padicValRat (witness i) ((X+C a).coeff 0)=1 := by simpa using val
  simpa only [add_comp,X_comp,C_comp,a] using irreducible_comp_power irr monic atzero ht

#print axioms irreducible_comp_power
#print axioms irreducible_shift_power
#print axioms eighteen_irreducible

end Erdos396ShiftIrreducible
