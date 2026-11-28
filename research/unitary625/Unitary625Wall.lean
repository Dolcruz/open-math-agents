import Unitary625Factors

/-! The exact Left to Solve step follows from the finite certificate. -/
namespace Unitary625Search
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK54)

theorem wall_subcase {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (ha4 : padicValNat 2 n % 4 = 2)
    (h9 : 9 ∣ padicValNat 2 n) :
    padicValNat 2 n < 128 := by
  by_contra! hm
  obtain ⟨hP, h5P, E⟩ := setup h hS
  rw [he] at E
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) = P at hP E h5P
  generalize padicValNat 2 n = m at E ha4 hm h9
  have hn5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, -, -, S6, S7, S8⟩ := facts hP hK54 E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one ha4
  have h313 := S7 313 (by norm_num) (by decide) (by decide) (by norm_num)
  have h157 := S1 157 (by norm_num) (by decide) (by decide) 313 h313 (by norm_num)
  have h79 := S1 79 (by norm_num) (by decide) (by decide) 157 h157 (by norm_num)
  have hled : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 5 * 5 ^ 4 ∣ (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) := by
      have e : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
          (2 ^ m + 1) * (∏ p ∈ P, (p + 1)) * (1 + 5 ^ 4) := by ring
      rw [e]
      exact (Nat.mul_dvd_mul h5m hd).mul_right _
    rw [E] at h1
    have h2 : 5 ^ 4 * 5 ∣ 5 ^ 4 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 5 ^ 4 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p := by ring
      rw [e, mul_comm (5 ^ 4) 5]
      exact h1
    have h3 : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      omega
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h5P (h5 ▸ hp)
  have C : Ctx P m :=
    { hP := hP
      E := E
      s1 := fun c hc hc2 hc5 p hp hd => S1 c hc hc2 (hn5 hc5) p hp hd
      s3 := fun c hc hc2 hc5 p hp p' hp' hd hd' => S3 c hc hc2 (hn5 hc5) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc5 p hp => S6 c hc hc2 (hn5 hc5) p hp
      hc313 := S8 313 (by norm_num) (by decide) (by decide) (by norm_num)
      led := hled
      hm := hm }
  have hs36 : m % (2 * 18) = 18 := by omega
  have hsd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z := 2) hs36
  rw [add_comm 1 (2 ^ m)] at hsd
  have g13 := S2 13 (by norm_num) (by decide) (by decide) ((by decide : 13 ∣ 1 + 2 ^ 18).trans hsd)
  have g37 := S2 37 (by norm_num) (by decide) (by decide) ((by decide : 37 ∣ 1 + 2 ^ 18).trans hsd)
  have g109 := S2 109 (by norm_num) (by decide) (by decide) ((by decide : 109 ∣ 1 + 2 ^ 18).trans hsd)
  have g7 := S1 7 (by norm_num) (by decide) (by decide) 13 g13 (by decide)
  have g19 := S1 19 (by norm_num) (by decide) (by decide) 37 g37 (by decide)
  have g11 := S1 11 (by norm_num) (by decide) (by decide) 109 g109 (by decide)
  have g3 := S1 3 (by norm_num) (by decide) (by decide) 11 g11 (by decide)
  apply audit_sound C h5P suggestedDivisor 42 [3,7,11,13,19,37,79,109,157,313] 3 (by decide +kernel)
  refine ⟨?_, by decide, by simp, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro p hp hlt
    have := (hP p hp).1.two_le
    have := (hP p hp).2
    omega

end Unitary625Search

#print axioms Unitary625Search.wall_subcase
