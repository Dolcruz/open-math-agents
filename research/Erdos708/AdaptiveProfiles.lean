import ProgressionCover

open Finset
namespace DenseIntervalCover

/-- A cell of a divisibility partition. To prescribe the S-part d,
use the forbidden moduli d*p as p runs over S. -/
def cell (I : Finset ℕ) (d : ℕ) (R : Finset ℕ) : Finset ℕ :=
  I.filter (fun b => d ∣ b ∧ ∀ r ∈ R, ¬r ∣ b)

private theorem cell_split (I : Finset ℕ) (d t : ℕ) (R : Finset ℕ) (w : ℕ → ℤ) :
    (∑ b ∈ cell I d (insert t R), w b) =
      (∑ b ∈ cell I d R, w b) - ∑ b ∈ cell I (Nat.lcm d t) R, w b := by
  classical
  have yes : (cell I d R).filter (fun b => t ∣ b) = cell I (Nat.lcm d t) R := by
    ext b
    simp only [cell,mem_filter,Nat.lcm_dvd_iff]
    tauto
  have no : (cell I d R).filter (fun b => ¬t ∣ b) = cell I d (insert t R) := by
    ext b
    simp only [cell,mem_filter,Finset.forall_mem_insert]
    tauto
  have part := sum_filter_add_sum_filter_not (cell I d R) (fun b => t ∣ b) w
  rw [yes,no] at part
  omega

/-- Absolute discrepancy for multiples extends to any cell cut out by
s forbidden divisibilities, at a cost of at most a factor 2^s. -/
theorem cell_discrepancy (I : Finset ℕ) (w : ℕ → ℤ) (ε : ℤ) (good : ℕ → Prop)
    (closed : ∀ d t, good d → good t → good (Nat.lcm d t))
    (base : ∀ d, good d → |∑ b ∈ I.filter (fun v => d ∣ v), w b| ≤ ε)
    (R : Finset ℕ) (hr : ∀ r ∈ R, good r) (d : ℕ) (hd : good d) :
    |∑ b ∈ cell I d R, w b| ≤ 2^R.card * ε := by
  classical
  induction R using Finset.induction_on generalizing d with
  | empty => simpa [cell] using base d hd
  | @insert t R fresh ih =>
    rw [cell_split,card_insert_of_notMem fresh,pow_succ]
    have ht := hr t (mem_insert_self ..)
    have rest : ∀ r ∈ R, good r := fun r h => hr r (mem_insert_of_mem h)
    have u := ih rest d hd
    have v := ih rest _ (closed d t hd ht)
    exact (abs_sub _ _).trans (by linarith)

/-- A finite cost estimate for a padded template C. The term E controls
the loss of baseline multiples outside the prescribed primes; a small
layer cannot lose more than its full baseline n/p. -/
theorem profile_cover (A C S : Finset ℕ) {M n x E : ℕ} (hA : A ⊆ Ioc 0 M)
    (hC : C ⊆ Ioc x (x+M)) (size : A.card = n) (csize : C.card = n)
    (err extra : ℕ → ℕ)
    (matched : ∀ p ∈ S, ∀ j ≤ M, multiples A (p^j) ≤ multiples C (p^j)+extra p)
    (density : ∀ p, p.Prime → p ∉ S → p ≤ n → ∀ j ≤ M,
        n/(p^j) ≤ multiples C (p^j)+E)
    (bias : ∀ p, p.Prime → p ∉ S → p ≤ n → ∀ j ≤ M,
        multiples A (p^j) ≤ n/(p^j)+err p) :
    let cost := fun p => if p ∈ S then extra p else
      if p ≤ n then err p + min E (n/p) else multiples A p
    ∃ B ⊆ Ioc x (x+M), B.card ≤ n+∑ p ∈ (Icc 1 M).filter Nat.Prime, cost p ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  dsimp only
  rw [← csize]
  apply prime_repair A C hA hC
  intro p pp j hj
  by_cases ps : p ∈ S
  · simpa [ps] using matched p ps j hj
  · simp only [if_neg ps,csize]
    cases j with
    | zero => simp [multiples,size,csize]
    | succ j =>
      by_cases pn : p ≤ n
      · simp only [if_pos pn]
        have b := bias p pp ps pn (j+1) hj
        have den := density p pp ps pn (j+1) hj
        have pd : p ≤ p^(j+1) := Nat.le_of_dvd (pow_pos pp.pos _) (dvd_pow_self p (Nat.succ_ne_zero j))
        have le : n/(p^(j+1)) ≤ n/p := Nat.div_le_div_left pd pp.pos
        omega
      · simp only [if_neg pn]
        have s : A.filter (fun a => p^(j+1) ∣ a) ⊆ A.filter (fun a => p ∣ a) := by
          intro a ha
          obtain ⟨ha,d⟩ := mem_filter.mp ha
          exact mem_filter.mpr ⟨ha,(dvd_pow_self p (Nat.succ_ne_zero j)).trans d⟩
        exact (card_le_card s).trans (Nat.le_add_left _ _)

end DenseIntervalCover

#print axioms DenseIntervalCover.cell_discrepancy
#print axioms DenseIntervalCover.profile_cover
