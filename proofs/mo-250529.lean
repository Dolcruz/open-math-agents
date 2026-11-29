import OMAStatements.S_mo_250529

/-!
Disproof of mo-250529: Equation (16) fails for X = 5, P = 2, Q = 3, s = 0 and a = indicator of
n = 8 (= P³). The left side is a_8 = 1. On the right, n = 8 only occurs as p·m = 2·4, with
weight 1/(#{q ∈ {2,3} : q ∣ 4} + 1) = 1/2; 8 is not coprime to 𝒫 = 6. So the right side is 1/2.
-/

namespace OMA.D_mo_250529

open OMA.S_mo_250529

lemma natsIn_eq (A B : ℝ) (lo hi : ℕ) (hlo : ∀ n : ℕ, A ≤ (n : ℝ) ↔ lo ≤ n) (hhi : ⌊B⌋₊ = hi) :
    natsIn A B = Finset.Icc lo hi := by
  ext n
  simp only [natsIn, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, hlo, hhi]
  omega

lemma primes23 : primesIn 2 3 = {2, 3} := by
  ext p
  simp only [primesIn, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  have h3 : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  rw [h3]
  have hc : (2 : ℝ) ≤ (p : ℝ) ↔ 2 ≤ p := by exact_mod_cast Iff.rfl
  rw [hc]
  constructor
  · rintro ⟨hp4, hpr, hp2⟩
    interval_cases p <;> simp_all
  · rintro (rfl | rfl) <;> norm_num

lemma nats_5_10 : natsIn 5 (2 * 5) = Finset.Icc 5 10 := by
  apply natsIn_eq
  · intro n; exact_mod_cast Iff.rfl
  · norm_num

lemma nats_p2 : natsIn (5 / ((2 : ℕ) : ℝ)) (2 * 5 / ((2 : ℕ) : ℝ)) = Finset.Icc 3 5 := by
  apply natsIn_eq
  · intro n
    constructor
    · intro h; by_contra hn; push Not at hn
      have : (n : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp hn
      norm_num at h; linarith
    · intro h; have : (3 : ℝ) ≤ n := by exact_mod_cast h
      norm_num; linarith
  · norm_num

lemma nats_p3 : natsIn (5 / ((3 : ℕ) : ℝ)) (2 * 5 / ((3 : ℕ) : ℝ)) = Finset.Icc 2 3 := by
  apply natsIn_eq
  · intro n
    constructor
    · intro h; by_contra hn; push Not at hn
      have : (n : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hn
      norm_num at h; linarith
    · intro h; have : (2 : ℝ) ≤ n := by exact_mod_cast h
      norm_num; linarith
  · rw [Nat.floor_eq_iff (by norm_num)]; norm_num

end OMA.D_mo_250529

open OMA.S_mo_250529 OMA.D_mo_250529 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250529.main) := by
  intro h
  have key := h 5 2 3 (fun n => if n = 8 then 1 else 0) 0 (by norm_num) (by norm_num) (by norm_num)
  rw [nats_5_10, primes23, Finset.sum_pair (by norm_num : (2:ℕ) ≠ 3), nats_p2, nats_p3,
    Finset.prod_pair (by norm_num : (2:ℕ) ≠ 3)] at key
  simp only [Complex.cpow_zero, div_one] at key
  have e1 : Finset.Icc 5 10 = ({5, 6, 7, 8, 9, 10} : Finset ℕ) := by decide
  have e2 : Finset.Icc 3 5 = ({3, 4, 5} : Finset ℕ) := by decide
  have e3 : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by decide
  have e4 : ((({5, 6, 7, 8, 9, 10} : Finset ℕ)).filter (fun n => Nat.Coprime n (2 * 3))) =
      ({5, 7} : Finset ℕ) := by decide
  rw [e1, e2, e3, e4] at key
  simp [Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton] at key
