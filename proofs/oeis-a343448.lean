import OMAStatements.S_oeis_a343448
import Mathlib

open Polynomial

namespace OMA.P_oeis_a343448

open OMA.S_oeis_a343448

/-- The five polynomials `x, x + 2, x + 6, x + 8, 2x^2 + 19x + 28`. -/
noncomputable def F : Fin 5 → Polynomial ℤ :=
  ![X, X + C 2, X + C 6, X + C 8, C 2 * X ^ 2 + C 19 * X + C 28]

theorem irr_lin (c : ℤ) : Irreducible (X + C c : ℤ[X]) := by
  have h := Polynomial.irreducible_X_sub_C (-c)
  rwa [map_neg, sub_neg_eq_add] at h

/-- `2x^2 + 19x + 28` is irreducible over `ℤ`: it is primitive, and over `ℚ` a root `x` would give
`(4x + 19)^2 = 137`, but `137` is prime, hence not a rational square. -/
theorem irr_quad : Irreducible (C 2 * X ^ 2 + C 19 * X + C 28 : ℤ[X]) := by
  have hprim : (C 2 * X ^ 2 + C 19 * X + C 28 : ℤ[X]).IsPrimitive := by
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h1 := hr 1
    have h2 := hr 2
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h1 h2
    norm_num at h1 h2
    have h3 : r ∣ 19 - 2 * 9 := dvd_sub h1 (dvd_mul_of_dvd_left h2 9)
    norm_num at h3
    exact isUnit_of_dvd_one h3
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mpr
  have hmap : (C 2 * X ^ 2 + C 19 * X + C 28 : ℤ[X]).map (Int.castRingHom ℚ) =
      C 2 * X ^ 2 + C 19 * X + C 28 := by
    rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X]
    simp only [eq_intCast, Int.cast_ofNat]
  rw [hmap]
  have hdeg : (C 2 * X ^ 2 + C 19 * X + C 28 : ℚ[X]).natDegree = 2 :=
    natDegree_quadratic (by norm_num)
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hdeg])
    (by rw [hdeg]; norm_num)]
  by_contra hne
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have hp0 : (C 2 * X ^ 2 + C 19 * X + C 28 : ℚ[X]) ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [hdeg] at this
    simp at this
  have hx' := (Polynomial.mem_roots hp0).mp hx
  simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx'
  have hsq : IsSquare ((137 : ℕ) : ℚ) := ⟨4 * x + 19, by push_cast; linear_combination (-8) * hx'⟩
  rw [Rat.isSquare_natCast_iff] at hsq
  exact (show Nat.Prime 137 by norm_num).not_isSquare hsq

theorem irr : ∀ i, Irreducible (F i) ∧ 0 < (F i).leadingCoeff := by
  intro i
  fin_cases i
  · show Irreducible (X : ℤ[X]) ∧ 0 < (X : ℤ[X]).leadingCoeff
    exact ⟨irreducible_X, by rw [leadingCoeff_X]; norm_num⟩
  · show Irreducible (X + C 2 : ℤ[X]) ∧ 0 < (X + C 2 : ℤ[X]).leadingCoeff
    exact ⟨irr_lin 2, by rw [leadingCoeff_X_add_C]; norm_num⟩
  · show Irreducible (X + C 6 : ℤ[X]) ∧ 0 < (X + C 6 : ℤ[X]).leadingCoeff
    exact ⟨irr_lin 6, by rw [leadingCoeff_X_add_C]; norm_num⟩
  · show Irreducible (X + C 8 : ℤ[X]) ∧ 0 < (X + C 8 : ℤ[X]).leadingCoeff
    exact ⟨irr_lin 8, by rw [leadingCoeff_X_add_C]; norm_num⟩
  · show Irreducible (C 2 * X ^ 2 + C 19 * X + C 28 : ℤ[X]) ∧
      0 < (C 2 * X ^ 2 + C 19 * X + C 28 : ℤ[X]).leadingCoeff
    exact ⟨irr_quad, by rw [leadingCoeff_quadratic (by norm_num)]; norm_num⟩

theorem prod_eval (m : ℤ) :
    ∏ i, (F i).eval m = m * (m + 2) * (m + 6) * (m + 8) * (2 * m ^ 2 + 19 * m + 28) := by
  rw [Fin.prod_univ_five]
  show (X : ℤ[X]).eval m * (X + C 2 : ℤ[X]).eval m * (X + C 6 : ℤ[X]).eval m *
      (X + C 8 : ℤ[X]).eval m * (C 2 * X ^ 2 + C 19 * X + C 28 : ℤ[X]).eval m = _
  simp only [eval_X, eval_add, eval_C, eval_mul, eval_pow]

/-- No prime divides every value: `m = 1` gives `3^3 * 7^3`, `m = 2` gives `2^8 * 5 * 37`. -/
theorem adm : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (F i).eval m := by
  intro q hq
  by_cases h : q = 3 ∨ q = 7
  · refine ⟨2, ?_⟩
    rw [prod_eval]
    rcases h with rfl | rfl <;> norm_num
  · refine ⟨1, ?_⟩
    rw [prod_eval]
    intro hd
    have hd' : q ∣ 3 ^ 3 * 7 ^ 3 := by
      have : ((q : ℤ) ∣ ((3 ^ 3 * 7 ^ 3 : ℕ) : ℤ)) := by norm_num at hd ⊢; exact hd
      exact_mod_cast this
    rcases (Nat.Prime.dvd_mul hq).mp hd' with h3 | h7
    · exact h (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3)))
    · exact h (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h7)))

theorem natAbs_eq {z : ℤ} {n : ℕ} (h : z = (n : ℤ)) : z.natAbs = n := by
  rw [h]; simp

theorem not_prime_even (k : ℕ) (h2 : k % 2 = 0) (hk : 2 < k) : ¬ k.Prime := fun hp => by
  have := hp.eq_two_or_odd
  omega

theorem cnt (k : ℕ) (h : ¬ k.Prime) : Nat.count Nat.Prime (k + 1) = Nat.count Nat.Prime k := by
  rw [Nat.count_succ, if_neg h, add_zero]

theorem cntp (k : ℕ) (h : k.Prime) : Nat.count Nat.Prime (k + 1) = Nat.count Nat.Prime k + 1 := by
  rw [Nat.count_succ, if_pos h]

/-- If `m > 3` and `m, m + 2, m + 6, m + 8, 2m^2 + 19m + 28` are all prime, then `m` is special:
`m + 1, m + 3, m + 5, m + 7` are even and `3 ∣ m + 4`, so the four primes are consecutive. -/
theorem special_of (m : ℕ) (hm3 : 3 < m) (hp0 : m.Prime) (hp2 : (m + 2).Prime)
    (hp6 : (m + 6).Prime) (hp8 : (m + 8).Prime) (hq : (2 * m ^ 2 + 19 * m + 28).Prime) :
    Special m := by
  have hodd : m % 2 = 1 := hp0.eq_two_or_odd.resolve_left (by omega)
  have n1 : ¬ (m + 1).Prime := not_prime_even _ (by omega) (by omega)
  have n3 : ¬ (m + 3).Prime := not_prime_even _ (by omega) (by omega)
  have n5 : ¬ (m + 5).Prime := not_prime_even _ (by omega) (by omega)
  have n7 : ¬ (m + 7).Prime := not_prime_even _ (by omega) (by omega)
  have n4 : ¬ (m + 4).Prime := by
    intro h
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h3 | h3 | h3
    · have := hp0.eq_one_or_self_of_dvd 3 (by omega); omega
    · have := hp2.eq_one_or_self_of_dvd 3 (by omega); omega
    · have := h.eq_one_or_self_of_dvd 3 (by omega); omega
  have a1 : Nat.count Nat.Prime (m + 1) = Nat.count Nat.Prime m + 1 := cntp m hp0
  have a2 : Nat.count Nat.Prime (m + 2) = Nat.count Nat.Prime (m + 1) := cnt (m + 1) n1
  have a3 : Nat.count Nat.Prime (m + 3) = Nat.count Nat.Prime (m + 2) + 1 := cntp (m + 2) hp2
  have a4 : Nat.count Nat.Prime (m + 4) = Nat.count Nat.Prime (m + 3) := cnt (m + 3) n3
  have a5 : Nat.count Nat.Prime (m + 5) = Nat.count Nat.Prime (m + 4) := cnt (m + 4) n4
  have a6 : Nat.count Nat.Prime (m + 6) = Nat.count Nat.Prime (m + 5) := cnt (m + 5) n5
  have a7 : Nat.count Nat.Prime (m + 7) = Nat.count Nat.Prime (m + 6) + 1 := cntp (m + 6) hp6
  have a8 : Nat.count Nat.Prime (m + 8) = Nat.count Nat.Prime (m + 7) := cnt (m + 7) n7
  refine ⟨⟨Nat.count Nat.Prime m, Nat.nth_count hp0, ?_, ?_, ?_⟩, hq⟩
  · rw [show Nat.count Nat.Prime m + 1 = Nat.count Nat.Prime (m + 2) by omega]
    exact Nat.nth_count hp2
  · rw [show Nat.count Nat.Prime m + 2 = Nat.count Nat.Prime (m + 6) by omega]
    exact Nat.nth_count hp6
  · rw [show Nat.count Nat.Prime m + 3 = Nat.count Nat.Prime (m + 8) by omega]
    exact Nat.nth_count hp8

theorem part1 : ∀ p : ℕ, Special p → IsTerm p := by
  rintro p ⟨⟨i, h0, h1, h2, h3⟩, hp⟩
  refine ⟨i, h0, ?_⟩
  rw [h1, h2, h3]
  have e : p + (p + 2) * (p + 6 + (p + 8)) = 2 * p ^ 2 + 19 * p + 28 := by ring
  rw [e]
  exact hp

theorem part2 : HypothesisH → Set.Infinite {p : ℕ | Special p} := by
  intro hH
  have hS := hH 5 F irr adm
  refine (hS.sdiff (Set.finite_Iic 3)).mono ?_
  rintro m ⟨hm, hm3⟩
  simp only [Set.mem_Iic, not_le] at hm3
  have h0 : 0 < (X : ℤ[X]).eval (m : ℤ) ∧ ((X : ℤ[X]).eval (m : ℤ)).natAbs.Prime := hm 0
  have h1 : 0 < (X + C 2 : ℤ[X]).eval (m : ℤ) ∧ ((X + C 2 : ℤ[X]).eval (m : ℤ)).natAbs.Prime := hm 1
  have h2 : 0 < (X + C 6 : ℤ[X]).eval (m : ℤ) ∧ ((X + C 6 : ℤ[X]).eval (m : ℤ)).natAbs.Prime := hm 2
  have h3 : 0 < (X + C 8 : ℤ[X]).eval (m : ℤ) ∧ ((X + C 8 : ℤ[X]).eval (m : ℤ)).natAbs.Prime := hm 3
  have h4 : 0 < (C 2 * X ^ 2 + C 19 * X + C 28 : ℤ[X]).eval (m : ℤ) ∧
      ((C 2 * X ^ 2 + C 19 * X + C 28 : ℤ[X]).eval (m : ℤ)).natAbs.Prime := hm 4
  simp only [eval_X, eval_add, eval_C, eval_mul, eval_pow] at h0 h1 h2 h3 h4
  rw [natAbs_eq (n := m) rfl] at h0
  rw [natAbs_eq (n := m + 2) (by push_cast; ring)] at h1
  rw [natAbs_eq (n := m + 6) (by push_cast; ring)] at h2
  rw [natAbs_eq (n := m + 8) (by push_cast; ring)] at h3
  rw [natAbs_eq (n := 2 * m ^ 2 + 19 * m + 28) (by push_cast; ring)] at h4
  exact special_of m hm3 h0.2 h1.2 h2.2 h3.2 h4.2

end OMA.P_oeis_a343448

theorem OMA.solution : type_of% @OMA.S_oeis_a343448.main :=
  ⟨OMA.P_oeis_a343448.part1, OMA.P_oeis_a343448.part2⟩
