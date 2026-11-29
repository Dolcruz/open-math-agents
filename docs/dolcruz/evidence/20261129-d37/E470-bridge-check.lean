import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset
namespace E470Minimal

lemma pseudoperfect_multiple {d n : ℕ} (hd : d ∣ n) (hn : 0 < n)
    (h : d.Pseudoperfect) : n.Pseudoperfect := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨_, s, hsub, hsum⟩ := h
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  let scale : ℕ ↪ ℕ := ⟨(· * k), fun _ _ h => Nat.eq_of_mul_eq_mul_right hk h⟩
  refine ⟨hn, s.map scale, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨had, halt⟩ := Nat.mem_properDivisors.mp (hsub ha)
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right had k, Nat.mul_lt_mul_of_pos_right halt hk⟩
  · rw [sum_map]
    change (∑ a ∈ s, a * k) = d * k
    rw [← sum_mul, hsum]

theorem exists_primitive_abundant_divisor {n : ℕ} (hn : 0 < n)
    (ha : n.Abundant) (hnot : ¬ n.Pseudoperfect) :
    ∃ d, d ∣ n ∧ 0 < d ∧ d.Abundant ∧ ¬ d.Pseudoperfect ∧
      ∀ e ∈ d.properDivisors, e.Deficient := by
  have ex : ∃ d : ℕ, d ∣ n ∧ d.Abundant := ⟨n, dvd_rfl, ha⟩
  let d := Nat.find ex
  have hd : d ∣ n ∧ d.Abundant := Nat.find_spec ex
  have hdnot : ¬ d.Pseudoperfect := fun h =>
    hnot (pseudoperfect_multiple hd.1 hn h)
  refine ⟨d, hd.1, hd.2.pos, hd.2, hdnot, ?_⟩
  intro e he
  obtain ⟨hed, helt⟩ := Nat.mem_properDivisors.mp he
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos hed hd.2.pos
  apply (Nat.deficient_iff_not_abundant_and_not_perfect hepos.ne').mpr
  constructor
  · intro hea
    exact Nat.find_min ex helt ⟨hed.trans hd.1, hea⟩
  · intro hep
    exact hdnot (pseudoperfect_multiple hed hd.2.pos hep.pseudoperfect)

end E470Minimal


namespace Dolcruz470Bridge

lemma local_ratio (p a : ℕ) (hp : p.Prime) :
    (p^a).abundancyIndex = (∑ j ∈ range (a+1), (p : ℚ)^j) / (p : ℚ)^a := by
  rw [Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast
  rfl

lemma local_ratio_le (p a : ℕ) (hp : p.Prime) (B : ℚ) (h : (p : ℚ) ≤ B*(p-1)) :
    (p^a).abundancyIndex ≤ B := by
  rw [local_ratio p a hp, div_le_iff₀ (pow_pos (by exact_mod_cast hp.pos) a)]
  have h1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr h1)).mp
  rw [geom_sum_mul, pow_succ]
  have aux := mul_le_mul_of_nonneg_right h (show 0 ≤ (p : ℚ)^a by positivity)
  linarith only [aux]

lemma ratio_factors (n : ℕ) (hn : 0 < n) :
    n.abundancyIndex = ∏ p ∈ n.primeFactors, (p^(n.factorization p)).abundancyIndex := by
  have hs : (∑ d ∈ n.divisors, (d : ℚ)) =
      ∏ p ∈ n.primeFactors, ∑ j ∈ range (n.factorization p + 1), (p : ℚ)^j := by
    simpa only [Nat.cast_sum, Nat.cast_prod, Nat.cast_pow] using
      congrArg (fun k : ℕ => (k : ℚ)) (Nat.sum_divisors hn.ne')
  have hprod : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ)^n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
  calc
    _ = (∑ d ∈ n.divisors, (d : ℚ)) / n := by simp [Nat.abundancyIndex]
    _ = _ := by
      rw [hs,hprod,← prod_div_distrib]
      exact Finset.prod_congr rfl (fun p hp => (local_ratio p _ (Nat.prime_of_mem_primeFactors hp)).symm)

lemma supported_upper {K : ℕ} (n : ℕ) (hn : 0 < n) (card : n.primeFactors.card ≤ K)
    (S : Finset ℕ) (sub : S ⊆ n.primeFactors) (A B : ℚ) (one : 1 ≤ B)
    (fixed : (∏ p ∈ S, (p^(n.factorization p)).abundancyIndex) ≤ A)
    (outside : ∀ p ∈ n.primeFactors, p ∉ S → (p^(n.factorization p)).abundancyIndex ≤ B) :
    n.abundancyIndex ≤ B^(K-S.card)*A := by
  rw [ratio_factors _ hn, ← prod_sdiff sub]
  let R := n.primeFactors \ S
  have nonnegative (p : ℕ) : 0 ≤ (p^(n.factorization p)).abundancyIndex := by
    simp only [Nat.abundancyIndex]; positivity
  have hR : (∏ p ∈ R, (p^(n.factorization p)).abundancyIndex) ≤ B^R.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p _ => nonnegative p)
      (fun p h => outside p (mem_sdiff.mp h).1 (mem_sdiff.mp h).2)
  have count : R.card ≤ K - S.card := by
    dsimp [R]; rw [Finset.card_sdiff_of_subset sub]; omega
  exact mul_le_mul ((hR.trans (pow_le_pow_right₀ one count))) fixed
    (prod_nonneg fun p _ => nonnegative p) (by positivity)

lemma new_prime {K : ℕ} (n : ℕ) (hn : 0 < n) (ab : n.Abundant) (card : n.primeFactors.card ≤ K)
    (S : Finset ℕ) (sub : S ⊆ n.primeFactors) (P : ℕ) (hP : 1 < P) (A : ℚ)
    (fixed : (∏ p ∈ S, (p^(n.factorization p)).abundancyIndex) ≤ A)
    (limit : ((P : ℚ)/(P-1))^(K-S.card)*A ≤ 2) :
    ∃ p ∈ n.primeFactors, p ∉ S ∧ p < P := by
  by_contra! missing
  have Ppos : (1 : ℚ) < P := by exact_mod_cast hP
  let B : ℚ := (P : ℚ)/(P-1)
  have one : 1 ≤ B := by dsimp [B]; apply (le_div_iff₀ (by linarith)).mpr; linarith
  have eq : B*(P-1) = P := div_mul_cancel₀ _ (by linarith)
  have outside (p : ℕ) (hp : p ∈ n.primeFactors) (no : p ∉ S) : (p ^ n.factorization p).abundancyIndex ≤ B := by
    have lb : (P : ℚ) ≤ p := by exact_mod_cast missing p hp no
    apply local_ratio_le _ _ (Nat.prime_of_mem_primeFactors hp)
    nlinarith [mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr lb)]
  exact (not_lt_of_ge ((supported_upper n hn card S sub A B one fixed outside).trans limit))
    (Nat.abundant_iff_two_lt_abundancyIndex.mp ab)
lemma ratio_to_cap (p k n : ℕ) (hp : p.Prime) (le : n.factorization p ≤ k) (v : ℚ)
    (h : (∑ i ∈ range (k+1), (p : ℚ)^i)/(p : ℚ)^k ≤ v) :
    (p^(n.factorization p)).abundancyIndex ≤ v := by
  apply (Nat.abundancyIndex_le_of_dvd (pow_ne_zero _ hp.ne_zero) (pow_dvd_pow p le)).trans
  rwa [local_ratio p k hp]

lemma ratio_nonneg (x a : ℕ) : 0 ≤ (x^a).abundancyIndex := by
  unfold Nat.abundancyIndex
  positivity

lemma list_ratio_upper (n : ℕ) (l : List ℕ) (w : List ℚ)
    (h : List.Forall₂ (fun p c => (p^(n.factorization p)).abundancyIndex ≤ c) l w) :
    (l.map (fun p => (p^(n.factorization p)).abundancyIndex)).prod ≤ w.prod := by
  induction h with
  | nil => simp
  | @cons p c ps cs first _ ih =>
    simp only [List.map_cons, List.prod_cons]
    apply mul_le_mul first ih _ ((ratio_nonneg _ _).trans first)
    exact List.prod_nonneg (fun x hx => by obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx; exact ratio_nonneg _ _)

lemma next_from_bounds {K : ℕ} (n : ℕ) (npos : 0 < n) (ab : n.Abundant) (hc : n.primeFactors.card ≤ K)
    (l : List ℕ) (w : List ℚ) (P : ℕ) (hP : 1 < P) (nd : l.Nodup)
    (sub : ∀ x ∈ l, x ∈ n.primeFactors)
    (bounds : List.Forall₂ (fun p c => (p^(n.factorization p)).abundancyIndex ≤ c) l w)
    (limit : ((P : ℚ)/(P-1))^(K-l.length)*w.prod ≤ 2) :
    ∃ p ∈ n.primeFactors, p ∉ l ∧ p < P := by
  have sub' : l.toFinset ⊆ n.primeFactors := fun x hx => sub x (List.mem_toFinset.mp hx)
  have fixed : (∏ p ∈ l.toFinset, (p^(n.factorization p)).abundancyIndex) ≤ w.prod := by
    rw [List.prod_toFinset _ nd]; exact list_ratio_upper n l w bounds
  have size := List.toFinset_card_of_nodup nd
  obtain ⟨p,hp,hs,lt⟩ := new_prime n npos ab hc l.toFinset sub' P hP w.prod fixed (by rwa [size])
  exact ⟨p,hp,fun x => hs (List.mem_toFinset.mpr x),lt⟩

lemma at_most_exponent (p e n : ℕ) (hp : p.Prime) (hn : 0 < n) (h : ¬p^(e+1) ∣ n) :
    n.factorization p ≤ e := by
  have := (hp.pow_dvd_iff_le_factorization hn.ne' (k:=e+1)).not.mp h
  omega

lemma at_least_one {n p : ℕ} (h : p ∈ n.primeFactors) : 1 ≤ n.factorization p :=
  (Nat.Prime.pow_dvd_iff_le_factorization (Nat.prime_of_mem_primeFactors h)
    (Nat.mem_primeFactors.mp h).2.2 (k:=1)).mp (by simpa using Nat.dvd_of_mem_primeFactors h)


lemma next_with_5 (n : ℕ) (odd : Odd n) (ab : n.Abundant) (hc : n.primeFactors.card ≤ 5)
    (m3 : 3 ∈ n.primeFactors) (m5 : 5 ∈ n.primeFactors) (no : ¬7 ∣ n) :
    ∃ r ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), r ∣ n := by
  have sub : ∀ x ∈ ([3,5] : List ℕ), x ∈ n.primeFactors := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> assumption
  have c3 := local_ratio_le 3 (n.factorization 3) (by decide) (3/2) (by norm_num)
  have cp := local_ratio_le 5 (n.factorization 5) (by decide) (5/4) (by norm_num)
  obtain ⟨r,mr,out,lt⟩ := next_from_bounds n odd.pos ab hc [3,5] [3/2,5/4] 47
    (by decide) (by decide) sub (.cons c3 (.cons cp .nil)) (by norm_num [List.prod_cons])
  have dv := Nat.dvd_of_mem_primeFactors mr
  have t : ∀ i : Fin 47, i.val.Prime → i.val ∉ ([3,5] : List ℕ) → i.val ≠ 2 → i.val ≠ 7 → i.val ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ) := by decide
  exact ⟨r,t ⟨r,lt⟩ (Nat.prime_of_mem_primeFactors mr) out (fun e => odd.not_two_dvd_nat (e ▸ dv)) (fun e => no (e ▸ dv)),dv⟩

lemma four_with_5 (n : ℕ) (odd : Odd n) (ab : n.Abundant)
    (m3 : 3 ∈ n.primeFactors) (mp : 5 ∈ n.primeFactors) (no : ¬7 ∣ n) (a : ¬11 ∣ n) (b : ¬13 ∣ n) : 4 ≤ n.primeFactors.card := by
  by_contra! small
  have sub : ∀ x ∈ ([3,5] : List ℕ), x ∈ n.primeFactors := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> assumption
  have c3 := local_ratio_le 3 (n.factorization 3) (by decide) (3/2) (by norm_num)
  have cp := local_ratio_le 5 (n.factorization 5) (by decide) (5/4) (by norm_num)
  obtain ⟨r,mr,out,lt⟩ := next_from_bounds n odd.pos ab (show n.primeFactors.card ≤ 3 by omega) [3,5] [3/2,5/4] 16
    (by decide) (by decide) sub (.cons c3 (.cons cp .nil)) (by norm_num [List.prod_cons])
  have dv := Nat.dvd_of_mem_primeFactors mr
  have t : ∀ i : Fin 16, i.val.Prime → i.val ∉ ([3,5] : List ℕ) → i.val ≠ 2 → i.val ≠ 7 → i.val ≠ 11 → i.val ≠ 13 → False := by decide
  exact t ⟨r,lt⟩ (Nat.prime_of_mem_primeFactors mr) out (fun e => odd.not_two_dvd_nat (e ▸ dv)) (fun e => no (e ▸ dv)) (fun e => a (e ▸ dv)) (fun e => b (e ▸ dv))

lemma forced_45 (n : ℕ) (npos : 0 < n) (ab : n.Abundant)
    (hc : n.primeFactors.card ≤ 5)
    (support : ∀ p ∈ n.primeFactors, p ≠ 3 → p ≠ 5 → 17 ≤ p) :
    45 ∣ n := by
  have small (p : ℕ) (mp : p ∈ n.primeFactors) (lt : p < 17) :
      p = 3 ∨ p = 5 := by
    by_contra! h
    have := support p mp h.1 h.2
    omega
  have c5 := local_ratio_le 5 (n.factorization 5) (by decide) (5/4) (by norm_num)
  have c3 := local_ratio_le 3 (n.factorization 3) (by decide) (3/2) (by norm_num)
  have m3 : 3 ∈ n.primeFactors := by
    obtain ⟨p,mp,out,lt⟩ := next_from_bounds n npos ab hc [] [] 9
      (by decide) (by decide) (by simp) .nil (by norm_num)
    have hp := small p mp (by omega)
    rcases hp with rfl | rfl
    · exact mp
    · obtain ⟨q,mq,oq,lq⟩ := next_from_bounds n npos ab hc [5] [5/4] 11
        (by decide) (by decide) (by simpa using mp) (.cons c5 .nil)
        (by norm_num)
      have hq := small q mq (by omega)
      have nq : q ≠ 5 := by simpa using oq
      have eq : q = 3 := by omega
      simpa [eq] using mq
  have m5 : 5 ∈ n.primeFactors := by
    obtain ⟨p,mp,out,lt⟩ := next_from_bounds n npos ab hc [3] [3/2] 17
      (by decide) (by decide) (by simpa using m3) (.cons c3 .nil)
      (by norm_num)
    have hp := small p mp (by omega)
    have np : p ≠ 3 := by simpa using out
    have eq : p = 5 := by omega
    simpa [eq] using mp
  have sub : ∀ p ∈ ([3,5] : List ℕ), p ∈ n.primeFactors := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption
  have d9 : 9 ∣ n := by
    by_contra no
    have cap := at_most_exponent 3 1 n (by decide) npos no
    have c31 := ratio_to_cap 3 1 n (by decide) cap (4/3)
      (by norm_num [Finset.sum_range_succ])
    obtain ⟨p,mp,out,lt⟩ := next_from_bounds n npos ab hc [3,5] [4/3,5/4] 17
      (by decide) (by decide) sub (.cons c31 (.cons c5 .nil))
      (by norm_num)
    have hp := small p mp (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    omega
  exact (by decide : Nat.Coprime 9 5).mul_dvd_of_dvd_of_dvd d9
    (Nat.dvd_of_mem_primeFactors m5)

theorem lift_primitive_bound
    (parent : ∀ n : ℕ, Odd n → n.Abundant → 4 ≤ n.primeFactors.card →
      n.primeFactors.card ≤ 5 → (∀ d ∈ n.properDivisors, d.Deficient) →
      45 ∣ n → ¬7 ∣ n → ¬11 ∣ n → ¬13 ∣ n →
      (∃ r ∈ ([17,19,23,29,31,37,41,43] : List ℕ), r ∣ n) → n.Pseudoperfect)
    (n : ℕ) (odd : Odd n) (ab : n.Abundant) (hc : n.primeFactors.card ≤ 5)
    (support : ∀ p ∈ n.primeFactors, p ≠ 3 → p ≠ 5 → 17 ≤ p) :
    n.Pseudoperfect := by
  by_contra bad
  obtain ⟨d,dn,dpos,dab,dbad,primitive⟩ :=
    E470Minimal.exists_primitive_abundant_divisor odd.pos ab bad
  have subset : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono dn odd.pos.ne'
  have dc : d.primeFactors.card ≤ 5 := (Finset.card_le_card subset).trans hc
  have dsupport (p : ℕ) (hp : p ∈ d.primeFactors) (h3 : p ≠ 3) (h5 : p ≠ 5) :
      17 ≤ p := support p (subset hp) h3 h5
  have dodd : Odd d := odd.of_dvd_nat dn
  have d45 := forced_45 d dpos dab dc dsupport
  have excluded (p : ℕ) (hp : p.Prime) (h3 : p ≠ 3) (h5 : p ≠ 5) (lt : p < 17) :
      ¬ p ∣ d := by
    intro hd
    have := dsupport p (Nat.mem_primeFactors.mpr ⟨hp,hd,dpos.ne'⟩) h3 h5
    omega
  have no7 := excluded 7 (by decide) (by decide) (by decide) (by decide)
  have no11 := excluded 11 (by decide) (by decide) (by decide) (by decide)
  have no13 := excluded 13 (by decide) (by decide) (by decide) (by decide)
  have m3 : 3 ∈ d.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(by decide : 3 ∣ 45).trans d45,dpos.ne'⟩
  have m5 : 5 ∈ d.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(by decide : 5 ∣ 45).trans d45,dpos.ne'⟩
  have four := four_with_5 d dodd dab m3 m5 no7 no11 no13
  obtain ⟨r,mem,div⟩ := next_with_5 d dodd dab dc m3 m5 no7
  have small : ∃ r ∈ ([17,19,23,29,31,37,41,43] : List ℕ), r ∣ d := by
    refine ⟨r,?_,div⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
    rcases mem with rfl | rfl | rest
    · exact (no11 div).elim
    · exact (no13 div).elim
    · exact rest
  exact dbad (parent d dodd dab four dc primitive d45 no7 no11 no13 small)

def TargetH2 : Prop := ∀ n : ℕ, Odd n → n.Abundant → n.primeFactors.card ≤ 5 → 45 ∣ n → 19 ∣ n →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → 19 ≤ r) → ∀ q ∈ ([89, 97, 101] : List ℕ), q.Prime → q ∣ n → 19 < q →
    (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ 19 → q ≤ r) → n.Pseudoperfect


theorem check_wrapper
    (parent : ∀ n : ℕ, Odd n → n.Abundant → 4 ≤ n.primeFactors.card →
      n.primeFactors.card ≤ 5 → (∀ d ∈ n.properDivisors, d.Deficient) →
      45 ∣ n → ¬7 ∣ n → ¬11 ∣ n → ¬13 ∣ n →
      (∃ r ∈ ([17,19,23,29,31,37,41,43] : List ℕ), r ∣ n) → n.Pseudoperfect)
    : TargetH2 := by
  intro n odd ab hc _ _ least q _ _ _ _ _
  exact lift_primitive_bound parent n odd ab hc (fun p hp h3 h5 =>
    (by decide : 17 ≤ 19).trans (least p hp h3 h5))

end Dolcruz470Bridge

#print axioms Dolcruz470Bridge.forced_45
#print axioms Dolcruz470Bridge.lift_primitive_bound

#print axioms Dolcruz470Bridge.check_wrapper
