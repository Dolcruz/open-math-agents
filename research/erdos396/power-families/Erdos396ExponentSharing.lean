import Mathlib

/-! How many of the eighteen power representations can share each exponent prime. -/

namespace Erdos396ExponentSharing
open Finset

abbrev Row := Fin 18
def idx (i : Row) : ℕ := i.val+1
def raw (j : ℕ) : List ℕ := [2,3,5,7,11,13,17].map (fun q => j.factorization q)
def sig (p j : ℕ) : List ℕ := (raw j).map (fun a => a%p)
def countRows (p : ℕ) (m : Row → ℕ) : ℕ :=
  (univ.filter (fun i => p ∈ (m i).primeFactors)).card

theorem residues {c j u v m p : ℕ} (hc : c ≠ 0) (hj : j ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (equation : c*v^m=j*u^m) (divides : p ∣ m) : sig p c = sig p j := by
  obtain ⟨k,rfl⟩ := divides
  unfold sig raw
  simp only [List.map_map]
  apply List.map_congr_left
  intro q _
  change c.factorization q%p=j.factorization q%p
  have eq := congrArg (fun n : ℕ => n.factorization q) equation
  simp only [Nat.factorization_mul hc (pow_ne_zero _ hv),
    Nat.factorization_mul hj (pow_ne_zero _ hu), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at eq
  have eq' := congrArg (fun a : ℕ => a%p) eq
  simpa [Nat.add_mod,Nat.mul_assoc] using eq'

private theorem raw_large (p : ℕ) (hp : 5 ≤ p) (i : Row) : sig p (idx i)=raw (idx i) := by
  have little : ∀ j : Row, (raw (idx j)).all (fun a => decide (a<5)) = true := by decide +kernel
  have hh := List.all_eq_true.mp (little i)
  change (raw (idx i)).map _ = _
  conv_rhs => rw [← List.map_id (raw (idx i))]
  apply List.map_congr_left
  intro x hx
  exact Nat.mod_eq_of_lt ((of_decide_eq_true (hh _ hx)).trans_le hp)

private theorem capacity (p : ℕ) (hp : p.Prime) (j : Row) :
    (univ.filter (fun i : Row => sig p (idx i)=sig p (idx j))).card ≤
      if p=2 then 4 else if p=3 then 2 else 1 := by
  by_cases h2 : p=2
  · subst p
    exact (by decide +kernel : ∀ j : Row, (univ.filter (fun i : Row =>
      sig 2 (idx i)=sig 2 (idx j))).card ≤ 4) j
  by_cases h3 : p=3
  · subst p
    exact (by decide +kernel : ∀ j : Row, (univ.filter (fun i : Row =>
      sig 3 (idx i)=sig 3 (idx j))).card ≤ 2) j
  have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  have ge : 5 ≤ p := by have := hp.two_le; omega
  simp only [h2,h3,if_false,raw_large p ge]
  exact (by decide +kernel : ∀ j : Row, (univ.filter (fun i : Row =>
    raw (idx i)=raw (idx j))).card ≤ 1) j

theorem sharing {c : ℕ} (hc : c ≠ 0) (m u v : Row → ℕ)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (eq : ∀ i, c*(v i)^(m i)=idx i*(u i)^(m i)) {p : ℕ} (hp : p.Prime) :
    countRows p m ≤ if p=2 then 4 else if p=3 then 2 else 1 := by
  classical
  unfold countRows
  let rows := univ.filter (fun i => p ∈ (m i).primeFactors)
  by_cases ne : rows.Nonempty
  · obtain ⟨j,hj⟩ := ne
    have same (i : Row) (hi : i ∈ rows) : sig p c = sig p (idx i) :=
      residues hc (Nat.succ_ne_zero _) (hu i) (hv i) (eq i)
        (Nat.dvd_of_mem_primeFactors (mem_filter.mp hi).2)
    apply (card_le_card (t := univ.filter (fun i : Row => sig p (idx i)=sig p (idx j))) _).trans
      (capacity p hp j)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(same i hi).symm.trans (same j hj)⟩
  · change rows.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp ne]

def w (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
def weight (P : Finset ℕ) : ℚ := ∏ p ∈ P, w p

private theorem w_ge_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ w p := by
  have ht : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  unfold w
  apply (le_div_iff₀ (by linarith : (0:ℚ)<p-1)).mpr
  linarith

theorem weight_le_card (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    weight P ≤ (P.card:ℚ)+1 := by
  induction P using Finset.induction_on_max with
  | empty => simp [weight]
  | insert a P top ih =>
    have ha := hP a (mem_insert_self _ _)
    have hS (p) (hp : p ∈ P) : 2 ≤ p := hP _ (mem_insert_of_mem hp)
    have na : a ∉ P := fun h => (lt_irrefl a) (top a h)
    have sub : P ⊆ Icc 2 (a-1) := by
      intro p h
      exact mem_Icc.mpr ⟨hS p h,by have := top p h; omega⟩
    have bound := card_le_card sub
    rw [Nat.card_Icc] at bound
    have boundQ : (P.card:ℚ)+2 ≤ a := by exact_mod_cast (show P.card+2≤a by omega)
    have aQ : (1:ℚ)<a := by exact_mod_cast (show 1<a by omega)
    rw [weight,prod_insert na,card_insert_of_notMem na]
    push_cast
    calc
      w a * (∏ p ∈ P, w p) ≤ w a * ((P.card:ℚ)+1) :=
        mul_le_mul_of_nonneg_left (ih hS) (by linarith [w_ge_one ha])
      _ ≤ _ := by
        unfold w
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by linarith : (0:ℚ)<a-1)).mpr
        nlinarith

private theorem expandWeights (m : Row → ℕ) (P : Finset ℕ)
    (incl : ∀ i, (m i).primeFactors ⊆ P) :
    (∏ i : Row, weight (m i).primeFactors) = ∏ p ∈ P, (w p)^(countRows p m) := by
  classical
  calc
    _ = ∏ i : Row, ∏ p ∈ P, if p ∈ (m i).primeFactors then w p else 1 := by
      apply prod_congr rfl
      intro i _
      rw [← prod_filter]
      have heq : P.filter (fun p => p ∈ (m i).primeFactors) = (m i).primeFactors := by
        ext p
        simp only [mem_filter]
        exact ⟨And.right,fun h => ⟨incl i h,h⟩⟩
      rw [heq,weight]
    _ = ∏ p ∈ P, ∏ i : Row, if p ∈ (m i).primeFactors then w p else 1 := prod_comm
    _ = _ := by
      apply prod_congr rfl
      intro p _
      rw [← prod_filter,prod_const]
      rfl

theorem eighteen_weight_bound {c : ℕ} (hc : c ≠ 0) (m u v : Row → ℕ)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (eq : ∀ i, c*(v i)^(m i)=idx i*(u i)^(m i)) (P : Finset ℕ)
    (prime : ∀ p ∈ P, Nat.Prime p) (incl : ∀ i, (m i).primeFactors ⊆ P) :
    (∏ i : Row, weight (m i).primeFactors) ≤ 12*weight P := by
  classical
  rw [expandWeights m P incl]
  have single (p : ℕ) (hp : p ∈ P) :
      (w p)^(countRows p m) ≤ w p * (if p=2 then 8 else 1) * (if p=3 then 3/2 else 1) := by
    have limit := sharing hc m u v hu hv eq (prime p hp)
    have high := pow_le_pow_right₀ (w_ge_one (prime p hp).two_le) limit
    by_cases h2 : p=2
    · subst p
      norm_num [w] at high ⊢
      exact high
    by_cases h3 : p=3
    · subst p
      norm_num [w] at high ⊢
      exact high
    simpa [h2,h3] using high
  calc
    _ ≤ ∏ p ∈ P, w p * (if p=2 then 8 else 1) * (if p=3 then 3/2 else 1) :=
      prod_le_prod (fun p hp => pow_nonneg (by linarith [w_ge_one (prime p hp).two_le]) _) single
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_mul_distrib]
      have nonneg : 0 ≤ weight P := prod_nonneg (fun p hp => by linarith [w_ge_one (prime p hp).two_le])
      change weight P * _ * _ ≤ 12*weight P
      by_cases h2 : 2 ∈ P <;> by_cases h3 : 3 ∈ P <;>
        simp [prod_ite_eq',h2,h3] <;> linarith

theorem exponent_prime_lower_bound {c : ℕ} (hc : c ≠ 0) (m u v : Row → ℕ)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (eq : ∀ i, c*(v i)^(m i)=idx i*(u i)^(m i)) (P : Finset ℕ)
    (prime : ∀ p ∈ P, Nat.Prime p) (incl : ∀ i, (m i).primeFactors ⊆ P)
    (K : ℚ) (hK : 0 ≤ K) (smooth : ∀ i, K ≤ weight (m i).primeFactors) :
    K^18 ≤ 12*((P.card:ℚ)+1) := by
  calc
    K^18 = ∏ _ : Row, K := by simp [Row]
    _ ≤ ∏ i : Row, weight (m i).primeFactors := prod_le_prod (fun _ _ => hK) (fun i _ => smooth i)
    _ ≤ 12*weight P := eighteen_weight_bound hc m u v hu hv eq P prime incl
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_le_card P (fun p hp => (prime p hp).two_le)) (by norm_num)

theorem totient_weight (n : ℕ) (hn : n ≠ 0) :
    weight n.primeFactors = (n:ℚ)/n.totient := by
  have ht : (n.totient:ℚ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne'
  apply (eq_div_iff ht).mpr
  rw [Nat.totient_eq_mul_prod_factors, mul_left_comm, weight, ← prod_mul_distrib]
  have one : ∏ p ∈ n.primeFactors, w p * (1-(p:ℚ)⁻¹) = 1 := by
    apply prod_eq_one
    intro p hp
    have h : (1:ℚ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    unfold w
    field_simp [show (p:ℚ)≠0 by linarith,show (p:ℚ)-1≠0 by linarith]
  rw [one,mul_one]

/-- Even the smoothing target phi(m_i)/m_i <= 1/2 forces a row with 1214 exponent primes. -/
theorem one_row_many_primes {c : ℕ} (hc : c ≠ 0) (m u v : Row → ℕ)
    (hm : ∀ i, m i ≠ 0) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (eq : ∀ i, c*(v i)^(m i)=idx i*(u i)^(m i))
    (smooth : ∀ i, 2*(m i).totient ≤ m i) :
    ∃ i, 1214 ≤ (m i).primeFactors.card := by
  classical
  let P := univ.biUnion (fun i => (m i).primeFactors)
  have prime : ∀ p ∈ P, Nat.Prime p := by
    intro p h
    obtain ⟨_,_,h⟩ := mem_biUnion.mp h
    exact Nat.prime_of_mem_primeFactors h
  have incl (i : Row) : (m i).primeFactors ⊆ P := fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩
  have bound := exponent_prime_lower_bound hc m u v hu hv eq P prime incl 2 (by norm_num) (by
    intro i
    rw [totient_weight _ (hm i)]
    apply (le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hm i)))).mpr
    exact_mod_cast smooth i)
  norm_num at bound
  have many : 21845 ≤ P.card := by
    by_contra! h
    have h' : (P.card:ℚ) ≤ 21844 := by exact_mod_cast (show P.card≤21844 by omega)
    linarith
  have cover : P.card ≤ ∑ i : Row, (m i).primeFactors.card := card_biUnion_le
  by_contra! none
  have upper : (∑ i : Row, (m i).primeFactors.card) ≤ ∑ _ : Row, 1213 := by
    apply sum_le_sum
    exact fun i _ => Nat.le_of_lt_succ (none i)
  norm_num [Row] at upper
  omega

private def sharpM (j : ℕ) : ℕ := if j=1 then 6 else if j=8 then 3
  else if j=4 ∨ j=9 ∨ j=16 then 2 else 1
private def sharpV (j : ℕ) : ℕ := if j=8 ∨ j=4 then 2 else if j=9 then 3
  else if j=16 then 4 else j

theorem twelve_is_attained :
    (∀ i : Row, (sharpV (idx i))^(sharpM (idx i)) = idx i) ∧
    (∏ i : Row, weight (sharpM (idx i)).primeFactors) = 12 * weight {2,3} := by
  decide +kernel

#print axioms eighteen_weight_bound
#print axioms exponent_prime_lower_bound
#print axioms one_row_many_primes
#print axioms twelve_is_attained

end Erdos396ExponentSharing
