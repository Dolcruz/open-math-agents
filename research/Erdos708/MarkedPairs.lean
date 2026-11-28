import DenseCover

open Finset
namespace DenseIntervalCover

def markedWeight (r : ℚ) (k : ℕ) : ℚ := 1-(1-r)^k

theorem marked_bounds {r : ℚ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (k : ℕ) :
    0 ≤ markedWeight r k ∧ markedWeight r k ≤ 1 ∧ markedWeight r k ≤ k*r ∧
      (k:ℚ)*r-(k.choose 2:ℚ)*r^2 ≤ markedWeight r k := by
  induction k with
  | zero => simp [markedWeight]
  | succ k ih =>
    have step : markedWeight r (k+1) = r+(1-r)*markedWeight r k := by
      simp only [markedWeight,pow_succ]; ring
    have low := mul_le_mul_of_nonneg_left ih.2.2.2 (sub_nonneg.mpr h1)
    have up := mul_le_mul_of_nonneg_left ih.2.2.1 (sub_nonneg.mpr h1)
    have non := mul_nonneg (sub_nonneg.mpr h1) ih.1
    have ceiling := mul_le_mul_of_nonneg_left ih.2.1 (sub_nonneg.mpr h1)
    have err : 0 ≤ (k.choose 2:ℚ)*r^3 := by positivity
    rw [step,Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    refine ⟨by linarith,by linarith,?_,?_⟩
    · nlinarith [mul_nonneg (show (0:ℚ) ≤ k by positivity) (sq_nonneg r)]
    · nlinarith

theorem marked_mono {r : ℚ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {k l : ℕ} (h : k ≤ l) :
    markedWeight r k ≤ markedWeight r l := by
  unfold markedWeight
  exact sub_le_sub_left (pow_le_pow_of_le_one (sub_nonneg.mpr h1) (by linarith) h) _

/-- Twice the unordered mass of all distinct pairs meeting S is at
most this expression; the identity on ordered pairs includes the diagonal. -/
theorem cutoff_pair_mass (P S : Finset ℕ) (sub : S ⊆ P) (v : ℕ → ℚ) :
    (∑ p ∈ P, ∑ q ∈ P, if p ∈ S ∨ q ∈ S then v p*v q else 0) =
      2*(∑ p ∈ S, v p)*(∑ p ∈ P, v p)-(∑ p ∈ S, v p)^2 := by
  classical
  let a (p : ℕ) := if p ∈ S then v p else 0
  have one (p q : ℕ) : (if p ∈ S ∨ q ∈ S then v p*v q else 0) =
      a p*v q+v p*a q-a p*a q := by
    by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;> simp [a,hp,hq]
  have sa : (∑ p ∈ P, a p) = ∑ p ∈ S, v p := by
    dsimp [a]
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  simp_rw [one,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,sa]
  ring

/-- First and second incidence counts at a divisor layer pay for all
input pairs having at least one member below its square-root cutoff. -/
theorem marked_layer {L u r a b X Y demand cost : ℚ}
    (hL : 0 ≤ L) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (first : L*u-a ≤ X) (second : Y ≤ L*u^2/2+b)
    (select : r*X-r^2*Y ≤ cost) (pairs : demand ≤ L*(u*r-u^2/2)) :
    demand ≤ cost+r*a+r^2*b := by
  have f := mul_le_mul_of_nonneg_left first r0
  have s := mul_le_mul_of_nonneg_left second (sq_nonneg r)
  have slack := mul_nonneg (mul_nonneg hL (sq_nonneg u))
    (show 0 ≤ 1-r^2 by nlinarith [mul_nonneg (sub_nonneg.mpr r1) (show 0 ≤ 1+r by linarith)])
  nlinarith

/-- In a partition, the mass of potential collisions between marks is
controlled by the sum of the within-group corrections to input demand. -/
theorem group_slack {ι : Type*} (K : Finset ι) (r u : ι → ℚ)
    (pos : ∀ i ∈ K, 0 ≤ r i) (mass : (∑ i ∈ K, r i) ≤ 1) :
    (∑ i ∈ K, r i*u i)^2 ≤ ∑ i ∈ K, (u i)^2 := by
  have norm : (∑ i ∈ K, (r i)^2) ≤ 1 := by
    apply le_trans _ mass
    apply sum_le_sum
    intro i hi
    have h := (single_le_sum pos hi).trans mass
    nlinarith [mul_nonneg (pos i hi) (sub_nonneg.mpr h)]
  exact (sum_mul_sq_le_sq_mul_sq K r u).trans
    (mul_le_of_le_one_left (sum_nonneg fun i _ => sq_nonneg (u i)) norm)

/-- Round a rational fractional template and repair integer layer losses. -/
theorem round_with_losses {M x : ℕ} (A : Finset ℕ) (hA : A ⊆ Ioc 0 M) (w : ℕ → ℚ)
    (hw : ∀ b ∈ Ioc x (x+M), 0 ≤ w b ∧ w b ≤ 1) (loss : ℕ → ℕ)
    (coverage : ∀ d ∈ powersThrough M, (multiples A d:ℚ) ≤
      (∑ b ∈ (Ioc x (x+M)).filter (fun b => d ∣ b), w b)+loss d) :
    ∃ B ⊆ Ioc x (x+M), (B.card:ℚ) ≤ (∑ b ∈ Ioc x (x+M), w b) +
      (powersThrough M).card + 1 + (∑ d ∈ powersThrough M, loss d : ℕ) ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  let I := Ioc x (x+M)
  let D := powersThrough M
  let v := fun (a : ℕ) (d : ↥D) => if d.val ∣ a then (1:ℚ) else 0
  obtain ⟨C,hi,cc,cover⟩ := round_cover I v
    (fun a _ d => by dsimp [v]; split_ifs <;> norm_num) w hw
  have miss (d : ℕ) (hd : d ∈ D) : multiples A d - multiples C d ≤ loss d := by
    have h := cover ⟨d,hd⟩
    have cnt : (multiples C d:ℚ) = ∑ b ∈ C, v b ⟨d,hd⟩ := by
      simp only [multiples,card_filter,v,Nat.cast_sum]
      apply sum_congr rfl
      intro b _
      split_ifs <;> norm_num
    rw [← cnt] at h
    have wt : (∑ b ∈ I, w b*v b ⟨d,hd⟩) = ∑ b ∈ I.filter (fun a => d ∣ a), w b := by
      rw [sum_filter]
      apply sum_congr rfl
      intro b _
      by_cases z : d ∣ b <;> simp [v,z]
    rw [wt] at h
    have hm : (multiples A d : ℚ) ≤ multiples C d+loss d :=
      (coverage d hd).trans (add_le_add h le_rfl)
    have hn : multiples A d ≤ multiples C d+loss d := by exact_mod_cast hm
    omega
  obtain ⟨B,bi,_,size,dvd⟩ := repair hA hi
  have bsize := size.trans (Nat.add_le_add_left (sum_le_sum miss) _)
  have bcast : (B.card:ℚ) ≤ C.card+(∑ d ∈ D, loss d : ℕ) := by exact_mod_cast bsize
  simp only [Fintype.card_coe] at cc
  exact ⟨B,bi,by change (B.card:ℚ) ≤ (∑ b ∈ I, w b) + D.card + 1 + (∑ d ∈ D, loss d : ℕ); linarith,dvd⟩

end DenseIntervalCover

#print axioms DenseIntervalCover.marked_bounds
#print axioms DenseIntervalCover.marked_mono
#print axioms DenseIntervalCover.cutoff_pair_mass
#print axioms DenseIntervalCover.marked_layer
#print axioms DenseIntervalCover.group_slack
#print axioms DenseIntervalCover.round_with_losses
