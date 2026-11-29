import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
namespace OMA.S_oeis_a036840


/-- `sigma m`: the sum of the divisors of `m`. -/
def sigma (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

/-- The phi/sigma tug-of-war sequence with seed `n`. -/
def T (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => if Even k then Nat.totient (T n k) else sigma (T n k)


end OMA.S_oeis_a036840
namespace OMA.R_oeis_a036840_R1
open OMA.S_oeis_a036840
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100 → (∃ N P : ℕ, 0 < P ∧ ∀ k, N ≤ k → T n (k + P) = T n k)


end OMA.R_oeis_a036840_R1
/-!
The finite-seed hypothesis of reduction PR #105395.
For each seed from 1 through 100 the state at time 22 equals the state at
time 10. Since 12 is even, the transition rule has the same parity at both
times; induction propagates this checked equality to every later time.
Each distinct numerical transition is checked by the Lean kernel using
`decide`; the finite seed traces are then rewritten using those lemmas.
-/

namespace A036840FiniteSeeds

open OMA.S_oeis_a036840

theorem period_propagates (n N P : ℕ) (hP : Even P)
    (h0 : T n (N + P) = T n N) :
    ∀ k, N ≤ k → T n (k + P) = T n k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h0
  | succ k hk ih =>
    rw [Nat.add_right_comm k 1 P]
    change (if Even (k + P) then Nat.totient (T n (k + P)) else sigma (T n (k + P))) =
      (if Even k then Nat.totient (T n k) else sigma (T n k))
    rw [ih]
    simp only [Nat.even_add, hP, iff_true]

set_option maxRecDepth 4096 in
theorem phi_0 : Nat.totient 0 = 0 := by decide
set_option maxRecDepth 4096 in
theorem phi_1 : Nat.totient 1 = 1 := by decide
set_option maxRecDepth 4096 in
theorem phi_2 : Nat.totient 2 = 1 := by decide
set_option maxRecDepth 4096 in
theorem phi_3 : Nat.totient 3 = 2 := by decide
set_option maxRecDepth 4096 in
theorem phi_4 : Nat.totient 4 = 2 := by decide
set_option maxRecDepth 4096 in
theorem phi_5 : Nat.totient 5 = 4 := by decide
set_option maxRecDepth 4096 in
theorem phi_6 : Nat.totient 6 = 2 := by decide
set_option maxRecDepth 4096 in
theorem phi_7 : Nat.totient 7 = 6 := by decide
set_option maxRecDepth 4096 in
theorem phi_8 : Nat.totient 8 = 4 := by decide
set_option maxRecDepth 4096 in
theorem phi_9 : Nat.totient 9 = 6 := by decide
set_option maxRecDepth 4096 in
theorem phi_10 : Nat.totient 10 = 4 := by decide
set_option maxRecDepth 4096 in
theorem phi_11 : Nat.totient 11 = 10 := by decide
set_option maxRecDepth 4096 in
theorem phi_12 : Nat.totient 12 = 4 := by decide
set_option maxRecDepth 4096 in
theorem phi_13 : Nat.totient 13 = 12 := by decide
set_option maxRecDepth 4096 in
theorem phi_14 : Nat.totient 14 = 6 := by decide
set_option maxRecDepth 4096 in
theorem phi_15 : Nat.totient 15 = 8 := by decide
set_option maxRecDepth 4096 in
theorem phi_16 : Nat.totient 16 = 8 := by decide
set_option maxRecDepth 4096 in
theorem phi_17 : Nat.totient 17 = 16 := by decide
set_option maxRecDepth 4096 in
theorem phi_18 : Nat.totient 18 = 6 := by decide
set_option maxRecDepth 4096 in
theorem phi_19 : Nat.totient 19 = 18 := by decide
set_option maxRecDepth 4096 in
theorem phi_20 : Nat.totient 20 = 8 := by decide
set_option maxRecDepth 4096 in
theorem phi_21 : Nat.totient 21 = 12 := by decide
set_option maxRecDepth 4096 in
theorem phi_22 : Nat.totient 22 = 10 := by decide
set_option maxRecDepth 4096 in
theorem phi_23 : Nat.totient 23 = 22 := by decide
set_option maxRecDepth 4096 in
theorem phi_24 : Nat.totient 24 = 8 := by decide
set_option maxRecDepth 4096 in
theorem phi_25 : Nat.totient 25 = 20 := by decide
set_option maxRecDepth 4096 in
theorem phi_26 : Nat.totient 26 = 12 := by decide
set_option maxRecDepth 4096 in
theorem phi_27 : Nat.totient 27 = 18 := by decide
set_option maxRecDepth 4096 in
theorem phi_28 : Nat.totient 28 = 12 := by decide
set_option maxRecDepth 4096 in
theorem phi_29 : Nat.totient 29 = 28 := by decide
set_option maxRecDepth 4096 in
theorem phi_30 : Nat.totient 30 = 8 := by decide
set_option maxRecDepth 4096 in
theorem phi_31 : Nat.totient 31 = 30 := by decide
set_option maxRecDepth 4096 in
theorem phi_32 : Nat.totient 32 = 16 := by decide
set_option maxRecDepth 4096 in
theorem phi_33 : Nat.totient 33 = 20 := by decide
set_option maxRecDepth 4096 in
theorem phi_34 : Nat.totient 34 = 16 := by decide
set_option maxRecDepth 4096 in
theorem phi_35 : Nat.totient 35 = 24 := by decide
set_option maxRecDepth 4096 in
theorem phi_36 : Nat.totient 36 = 12 := by decide
set_option maxRecDepth 4096 in
theorem phi_37 : Nat.totient 37 = 36 := by decide
set_option maxRecDepth 4096 in
theorem phi_38 : Nat.totient 38 = 18 := by decide
set_option maxRecDepth 4096 in
theorem phi_39 : Nat.totient 39 = 24 := by decide
set_option maxRecDepth 4096 in
theorem phi_40 : Nat.totient 40 = 16 := by decide
set_option maxRecDepth 4096 in
theorem phi_41 : Nat.totient 41 = 40 := by decide
set_option maxRecDepth 4096 in
theorem phi_42 : Nat.totient 42 = 12 := by decide
set_option maxRecDepth 4096 in
theorem phi_43 : Nat.totient 43 = 42 := by decide
set_option maxRecDepth 4096 in
theorem phi_44 : Nat.totient 44 = 20 := by decide
set_option maxRecDepth 4096 in
theorem phi_45 : Nat.totient 45 = 24 := by decide
set_option maxRecDepth 4096 in
theorem phi_46 : Nat.totient 46 = 22 := by decide
set_option maxRecDepth 4096 in
theorem phi_47 : Nat.totient 47 = 46 := by decide
set_option maxRecDepth 4096 in
theorem phi_48 : Nat.totient 48 = 16 := by decide
set_option maxRecDepth 4096 in
theorem phi_49 : Nat.totient 49 = 42 := by decide
set_option maxRecDepth 4096 in
theorem phi_50 : Nat.totient 50 = 20 := by decide
set_option maxRecDepth 4096 in
theorem phi_51 : Nat.totient 51 = 32 := by decide
set_option maxRecDepth 4096 in
theorem phi_52 : Nat.totient 52 = 24 := by decide
set_option maxRecDepth 4096 in
theorem phi_53 : Nat.totient 53 = 52 := by decide
set_option maxRecDepth 4096 in
theorem phi_54 : Nat.totient 54 = 18 := by decide
set_option maxRecDepth 4096 in
theorem phi_55 : Nat.totient 55 = 40 := by decide
set_option maxRecDepth 4096 in
theorem phi_56 : Nat.totient 56 = 24 := by decide
set_option maxRecDepth 4096 in
theorem phi_57 : Nat.totient 57 = 36 := by decide
set_option maxRecDepth 4096 in
theorem phi_58 : Nat.totient 58 = 28 := by decide
set_option maxRecDepth 4096 in
theorem phi_59 : Nat.totient 59 = 58 := by decide
set_option maxRecDepth 4096 in
theorem phi_60 : Nat.totient 60 = 16 := by decide
set_option maxRecDepth 4096 in
theorem phi_61 : Nat.totient 61 = 60 := by decide
set_option maxRecDepth 4096 in
theorem phi_62 : Nat.totient 62 = 30 := by decide
set_option maxRecDepth 4096 in
theorem phi_63 : Nat.totient 63 = 36 := by decide
set_option maxRecDepth 4096 in
theorem phi_64 : Nat.totient 64 = 32 := by decide
set_option maxRecDepth 4096 in
theorem phi_65 : Nat.totient 65 = 48 := by decide
set_option maxRecDepth 4096 in
theorem phi_66 : Nat.totient 66 = 20 := by decide
set_option maxRecDepth 4096 in
theorem phi_67 : Nat.totient 67 = 66 := by decide
set_option maxRecDepth 4096 in
theorem phi_68 : Nat.totient 68 = 32 := by decide
set_option maxRecDepth 4096 in
theorem phi_69 : Nat.totient 69 = 44 := by decide
set_option maxRecDepth 4096 in
theorem phi_70 : Nat.totient 70 = 24 := by decide
set_option maxRecDepth 4096 in
theorem phi_71 : Nat.totient 71 = 70 := by decide
set_option maxRecDepth 4096 in
theorem phi_72 : Nat.totient 72 = 24 := by decide
set_option maxRecDepth 4096 in
theorem phi_73 : Nat.totient 73 = 72 := by decide
set_option maxRecDepth 4096 in
theorem phi_74 : Nat.totient 74 = 36 := by decide
set_option maxRecDepth 4096 in
theorem phi_75 : Nat.totient 75 = 40 := by decide
set_option maxRecDepth 4096 in
theorem phi_76 : Nat.totient 76 = 36 := by decide
set_option maxRecDepth 4096 in
theorem phi_77 : Nat.totient 77 = 60 := by decide
set_option maxRecDepth 4096 in
theorem phi_78 : Nat.totient 78 = 24 := by decide
set_option maxRecDepth 4096 in
theorem phi_79 : Nat.totient 79 = 78 := by decide
set_option maxRecDepth 4096 in
theorem phi_80 : Nat.totient 80 = 32 := by decide
set_option maxRecDepth 4096 in
theorem phi_81 : Nat.totient 81 = 54 := by decide
set_option maxRecDepth 4096 in
theorem phi_82 : Nat.totient 82 = 40 := by decide
set_option maxRecDepth 4096 in
theorem phi_83 : Nat.totient 83 = 82 := by decide
set_option maxRecDepth 4096 in
theorem phi_84 : Nat.totient 84 = 24 := by decide
set_option maxRecDepth 4096 in
theorem phi_85 : Nat.totient 85 = 64 := by decide
set_option maxRecDepth 4096 in
theorem phi_86 : Nat.totient 86 = 42 := by decide
set_option maxRecDepth 4096 in
theorem phi_87 : Nat.totient 87 = 56 := by decide
set_option maxRecDepth 4096 in
theorem phi_88 : Nat.totient 88 = 40 := by decide
set_option maxRecDepth 4096 in
theorem phi_89 : Nat.totient 89 = 88 := by decide
set_option maxRecDepth 4096 in
theorem phi_90 : Nat.totient 90 = 24 := by decide
set_option maxRecDepth 4096 in
theorem phi_91 : Nat.totient 91 = 72 := by decide
set_option maxRecDepth 4096 in
theorem phi_92 : Nat.totient 92 = 44 := by decide
set_option maxRecDepth 4096 in
theorem phi_93 : Nat.totient 93 = 60 := by decide
set_option maxRecDepth 4096 in
theorem phi_94 : Nat.totient 94 = 46 := by decide
set_option maxRecDepth 4096 in
theorem phi_95 : Nat.totient 95 = 72 := by decide
set_option maxRecDepth 4096 in
theorem phi_96 : Nat.totient 96 = 32 := by decide
set_option maxRecDepth 4096 in
theorem phi_97 : Nat.totient 97 = 96 := by decide
set_option maxRecDepth 4096 in
theorem phi_98 : Nat.totient 98 = 42 := by decide
set_option maxRecDepth 4096 in
theorem phi_99 : Nat.totient 99 = 60 := by decide
set_option maxRecDepth 4096 in
theorem phi_100 : Nat.totient 100 = 40 := by decide
set_option maxRecDepth 4096 in
theorem phi_120 : Nat.totient 120 = 32 := by decide
set_option maxRecDepth 4096 in
theorem phi_124 : Nat.totient 124 = 60 := by decide
set_option maxRecDepth 4096 in
theorem phi_126 : Nat.totient 126 = 36 := by decide
set_option maxRecDepth 4096 in
theorem phi_127 : Nat.totient 127 = 126 := by decide
set_option maxRecDepth 4096 in
theorem phi_144 : Nat.totient 144 = 48 := by decide
set_option maxRecDepth 4096 in
theorem phi_168 : Nat.totient 168 = 48 := by decide
set_option maxRecDepth 4096 in
theorem phi_180 : Nat.totient 180 = 48 := by decide
set_option maxRecDepth 4096 in
theorem phi_195 : Nat.totient 195 = 96 := by decide
set_option maxRecDepth 4096 in
theorem phi_252 : Nat.totient 252 = 72 := by decide
set_option maxRecDepth 4096 in
theorem phi_312 : Nat.totient 312 = 96 := by decide
set_option maxRecDepth 4096 in
theorem sigma_0 : sigma 0 = 0 := by decide
set_option maxRecDepth 4096 in
theorem sigma_1 : sigma 1 = 1 := by decide
set_option maxRecDepth 4096 in
theorem sigma_2 : sigma 2 = 3 := by decide
set_option maxRecDepth 4096 in
theorem sigma_4 : sigma 4 = 7 := by decide
set_option maxRecDepth 4096 in
theorem sigma_6 : sigma 6 = 12 := by decide
set_option maxRecDepth 4096 in
theorem sigma_8 : sigma 8 = 15 := by decide
set_option maxRecDepth 4096 in
theorem sigma_10 : sigma 10 = 18 := by decide
set_option maxRecDepth 4096 in
theorem sigma_12 : sigma 12 = 28 := by decide
set_option maxRecDepth 4096 in
theorem sigma_16 : sigma 16 = 31 := by decide
set_option maxRecDepth 4096 in
theorem sigma_18 : sigma 18 = 39 := by decide
set_option maxRecDepth 4096 in
theorem sigma_20 : sigma 20 = 42 := by decide
set_option maxRecDepth 4096 in
theorem sigma_22 : sigma 22 = 36 := by decide
set_option maxRecDepth 4096 in
theorem sigma_24 : sigma 24 = 60 := by decide
set_option maxRecDepth 4096 in
theorem sigma_28 : sigma 28 = 56 := by decide
set_option maxRecDepth 4096 in
theorem sigma_30 : sigma 30 = 72 := by decide
set_option maxRecDepth 4096 in
theorem sigma_32 : sigma 32 = 63 := by decide
set_option maxRecDepth 4096 in
theorem sigma_36 : sigma 36 = 91 := by decide
set_option maxRecDepth 4096 in
theorem sigma_40 : sigma 40 = 90 := by decide
set_option maxRecDepth 4096 in
theorem sigma_42 : sigma 42 = 96 := by decide
set_option maxRecDepth 4096 in
theorem sigma_44 : sigma 44 = 84 := by decide
set_option maxRecDepth 4096 in
theorem sigma_46 : sigma 46 = 72 := by decide
set_option maxRecDepth 4096 in
theorem sigma_48 : sigma 48 = 124 := by decide
set_option maxRecDepth 4096 in
theorem sigma_52 : sigma 52 = 98 := by decide
set_option maxRecDepth 4096 in
theorem sigma_54 : sigma 54 = 120 := by decide
set_option maxRecDepth 4096 in
theorem sigma_56 : sigma 56 = 120 := by decide
set_option maxRecDepth 4096 in
theorem sigma_58 : sigma 58 = 90 := by decide
set_option maxRecDepth 4096 in
theorem sigma_60 : sigma 60 = 168 := by decide
set_option maxRecDepth 4096 in
theorem sigma_64 : sigma 64 = 127 := by decide
set_option maxRecDepth 4096 in
theorem sigma_66 : sigma 66 = 144 := by decide
set_option maxRecDepth 4096 in
theorem sigma_70 : sigma 70 = 144 := by decide
set_option maxRecDepth 4096 in
theorem sigma_72 : sigma 72 = 195 := by decide
set_option maxRecDepth 4096 in
theorem sigma_78 : sigma 78 = 168 := by decide
set_option maxRecDepth 4096 in
theorem sigma_82 : sigma 82 = 126 := by decide
set_option maxRecDepth 4096 in
theorem sigma_88 : sigma 88 = 180 := by decide
set_option maxRecDepth 4096 in
theorem sigma_96 : sigma 96 = 252 := by decide
set_option maxRecDepth 4096 in
theorem sigma_126 : sigma 126 = 312 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem checked_seeds : ∀ n : Fin 101, T n.val 22 = T n.val 10 := by
  intro n
  fin_cases n <;> norm_num only [T, Nat.even_iff, if_true, if_false, phi_0, phi_1, phi_2, phi_3, phi_4, phi_5, phi_6, phi_7, phi_8, phi_9, phi_10, phi_11, phi_12, phi_13, phi_14, phi_15, phi_16, phi_17, phi_18, phi_19, phi_20, phi_21, phi_22, phi_23, phi_24, phi_25, phi_26, phi_27, phi_28, phi_29, phi_30, phi_31, phi_32, phi_33, phi_34, phi_35, phi_36, phi_37, phi_38, phi_39, phi_40, phi_41, phi_42, phi_43, phi_44, phi_45, phi_46, phi_47, phi_48, phi_49, phi_50, phi_51, phi_52, phi_53, phi_54, phi_55, phi_56, phi_57, phi_58, phi_59, phi_60, phi_61, phi_62, phi_63, phi_64, phi_65, phi_66, phi_67, phi_68, phi_69, phi_70, phi_71, phi_72, phi_73, phi_74, phi_75, phi_76, phi_77, phi_78, phi_79, phi_80, phi_81, phi_82, phi_83, phi_84, phi_85, phi_86, phi_87, phi_88, phi_89, phi_90, phi_91, phi_92, phi_93, phi_94, phi_95, phi_96, phi_97, phi_98, phi_99, phi_100, phi_120, phi_124, phi_126, phi_127, phi_144, phi_168, phi_180, phi_195, phi_252, phi_312, sigma_0, sigma_1, sigma_2, sigma_4, sigma_6, sigma_8, sigma_10, sigma_12, sigma_16, sigma_18, sigma_20, sigma_22, sigma_24, sigma_28, sigma_30, sigma_32, sigma_36, sigma_40, sigma_42, sigma_44, sigma_46, sigma_48, sigma_52, sigma_54, sigma_56, sigma_58, sigma_60, sigma_64, sigma_66, sigma_70, sigma_72, sigma_78, sigma_82, sigma_88, sigma_96, sigma_126]

end A036840FiniteSeeds

theorem OMA.solution : OMA.R_oeis_a036840_R1.H1 := by
  intro n hn hn100
  refine ⟨10, 12, by decide, ?_⟩
  apply A036840FiniteSeeds.period_propagates n 10 12 (by decide)
  exact A036840FiniteSeeds.checked_seeds ⟨n, by omega⟩

#print axioms OMA.solution
