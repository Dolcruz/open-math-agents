import ProgressionCover

open Finset
namespace DenseIntervalCover

/-- An n-term block pays the baseline. For small primes charge only
the largest excess in any one layer. Above n charge one host per
input/prime incidence. The inequality holds for every interval length. -/
theorem layered_incidence (A : Finset ℕ) {M n : ℕ} (x : ℕ) (hA : A ⊆ Ioc 0 M)
    (size : A.card = n) (e : ℕ → ℕ)
    (bias : ∀ p, p.Prime → p ≤ n → ∀ j ≤ M, multiples A (p^j) ≤ n/(p^j)+e p) :
    ∃ B ⊆ Ioc x (x+M), B.card ≤ n+(∑ p ∈ (Icc 1 n).filter Nat.Prime, e p) +
        ∑ p ∈ (Ioc n M).filter Nat.Prime, multiples A p ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  have nm : n ≤ M := by simpa [size] using card_le_card hA
  let C := Ioc x (x+n)
  let P := (Icc 1 M).filter Nat.Prime
  let m (p : ℕ) := if p ≤ n then e p else multiples A p
  have ci : C ⊆ Ioc x (x+M) := Ioc_subset_Ioc_right (by omega)
  obtain ⟨B,bi,cost,dvd⟩ := prime_repair (x:=x) A C hA ci m (fun p pp j hj => by
    by_cases pn : p ≤ n
    · simpa [m,pn] using (bias p pp pn j hj).trans (Nat.add_le_add_right (shift n x (p^j)).1 _)
    · simp only [m,if_neg pn]
      cases j with
      | zero => simp [multiples,C,size]
      | succ j =>
        have s : A.filter (fun a => p^(j+1) ∣ a) ⊆ A.filter (fun a => p ∣ a) := by
          intro a ha
          obtain ⟨ha,d⟩ := mem_filter.mp ha
          exact mem_filter.mpr ⟨ha,(dvd_pow_self p (Nat.succ_ne_zero j)).trans d⟩
        exact (card_le_card s).trans (Nat.le_add_left _ _))
  have split : (∑ p ∈ P, m p) = (∑ p ∈ (Icc 1 n).filter Nat.Prime, e p) +
      ∑ p ∈ (Ioc n M).filter Nat.Prime, multiples A p := by
    have lo : P.filter (fun p => p ≤ n) = (Icc 1 n).filter Nat.Prime := by
      ext p
      simp only [P,mem_filter,mem_Icc]
      exact ⟨fun ⟨⟨⟨l,_⟩,pr⟩,u⟩ => ⟨⟨l,u⟩,pr⟩,
        fun ⟨⟨l,u⟩,pr⟩ => ⟨⟨⟨l,u.trans nm⟩,pr⟩,u⟩⟩
    have hi : P.filter (fun p => ¬ p ≤ n) = (Ioc n M).filter Nat.Prime := by
      ext p
      simp only [P,mem_filter,mem_Icc,mem_Ioc,not_le]
      exact ⟨fun ⟨⟨⟨_,u⟩,pr⟩,l⟩ => ⟨⟨l,u⟩,pr⟩,
        fun ⟨⟨l,u⟩,pr⟩ => ⟨⟨⟨by omega,u⟩,pr⟩,l⟩⟩
    change (∑ p ∈ P, if p ≤ n then e p else multiples A p) = _
    rw [Finset.sum_ite,lo,hi]
  have cc : C.card = n := by simp [C]
  exact ⟨B,bi,by change B.card ≤ C.card + ∑ p ∈ P, m p at cost; omega,dvd⟩

/-- Up to quadratic interval length, each input contributes at most one
incidence with a prime exceeding n. -/
theorem quadratic_layers (A : Finset ℕ) {M n : ℕ} (x : ℕ) (hA : A ⊆ Ioc 0 M)
    (size : A.card = n) (quad : M ≤ n*n) (e : ℕ → ℕ)
    (bias : ∀ p, p.Prime → p ≤ n → ∀ j ≤ M, multiples A (p^j) ≤ n/(p^j)+e p) :
    ∃ B ⊆ Ioc x (x+M), B.card ≤ 2*n+∑ p ∈ (Icc 1 n).filter Nat.Prime, e p ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  let P := (Ioc n M).filter Nat.Prime
  have one (a : ℕ) (ha : a ∈ A) : (P.filter (fun p => p ∣ a)).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp,pd⟩ := mem_filter.mp hp
    obtain ⟨hq,qd⟩ := mem_filter.mp hq
    obtain ⟨hp,pp⟩ := mem_filter.mp hp
    obtain ⟨hq,qp⟩ := mem_filter.mp hq
    by_contra ne
    have d := (Nat.coprime_primes pp qp).mpr ne
    have big := Nat.mul_self_lt_mul_self (lt_min (mem_Ioc.mp hp).1 (mem_Ioc.mp hq).1)
    have le := Nat.mul_le_mul (min_le_left p q) (min_le_right p q)
    have lim := Nat.le_of_dvd (mem_Ioc.mp (hA ha)).1 (d.mul_dvd_of_dvd_of_dvd pd qd)
    have := (mem_Ioc.mp (hA ha)).2
    omega
  have mass : (∑ p ∈ P, multiples A p) ≤ n := by
    calc
      _ = ∑ a ∈ A, (P.filter (fun p => p ∣ a)).card := by simp only [multiples,card_filter]; rw [sum_comm]
      _ ≤ ∑ _a ∈ A, 1 := sum_le_sum one
      _ = n := by simp [size]
  obtain ⟨B,bi,cost,dvd⟩ := layered_incidence A x hA size e bias
  change B.card ≤ n+_+∑ p ∈ P, multiples A p at cost
  exact ⟨B,bi,by omega,dvd⟩

end DenseIntervalCover

#print axioms DenseIntervalCover.layered_incidence
#print axioms DenseIntervalCover.quadratic_layers
