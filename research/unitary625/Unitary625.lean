import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Abundancy bounds for a unitary perfect number whose repeated odd part is 625. -/

namespace Unitary625
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

def Balance (m : ℕ) (P : Finset ℕ) : Prop :=
  (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
    2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p

theorem large_parent_of_three {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : Balance m P) (hm : 0 < m) (hd : 8192 ∣ m) :
    ∀ p ∈ P, 3 ∣ p + 1 → 8192 ≤ p := by
  obtain ⟨k, hk⟩ := hd
  have hmod : (2 ^ m + 1) % 3 = 2 := by
    rw [show m = 2 * (4096 * k) by omega, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨r, hr, hrd, hr3⟩ := exists_prime_mod3 _ hmod
  have hr2 : r ≠ 2 := by
    rintro rfl
    have := (Nat.dvd_add_right (dvd_pow_self 2 (by omega : m ≠ 0))).mp hrd
    omega
  have hh : r ∣ (2 ^ k) ^ (2 ^ 13) + 1 := by
    rwa [← pow_mul, show k * 2 ^ 13 = m by omega]
  obtain ⟨t, ht⟩ := Nat.pow_pow_add_primeFactors_one_lt hr hr2 hh
  have hbig : 8192 ≤ r := by
    norm_num at ht
    have := hr.two_le
    omega
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP hK54 E
  have hrP := S2 r hr hr2 (by simp; omega) hrd
  intro p hp hp3
  have := S3 3 (by norm_num) (by decide) (by decide) p hp r hrP hp3 (by omega)
  omega


def weight (p : ℕ) : ℚ :=
  if p = 3 then 10924 / 8191 else
  if p = 7 then 512 / 411 else
  if p = 13 then 448 / 411 else
  if p = 19 then 56 / 51 else
  if p = 31 then 2048 / 1947 else
  if p = 37 then 266 / 255 else
  if p = 61 then 1984 / 1947 else
  if p = 73 then 259 / 255 else
  if p = 79 then 320 / 313 else
  if p = 103 then 416 / 411 else
  if p = 127 then 112 / 111 else
  if p = 157 then 316 / 313 else
  if p = 199 then 1400 / 1389 else
  if p = 313 then 314 / 313 else
  if p = 397 then 1393 / 1389 else
  if p = 487 then 1952 / 1947 else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)

theorem weight_bounds {p : ℕ} (hp : p.Prime) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases eq3 : p = 3
  · subst p; norm_num [weight]
  by_cases eq7 : p = 7
  · subst p; norm_num [weight]
  by_cases eq13 : p = 13
  · subst p; norm_num [weight]
  by_cases eq19 : p = 19
  · subst p; norm_num [weight]
  by_cases eq31 : p = 31
  · subst p; norm_num [weight]
  by_cases eq37 : p = 37
  · subst p; norm_num [weight]
  by_cases eq61 : p = 61
  · subst p; norm_num [weight]
  by_cases eq73 : p = 73
  · subst p; norm_num [weight]
  by_cases eq79 : p = 79
  · subst p; norm_num [weight]
  by_cases eq103 : p = 103
  · subst p; norm_num [weight]
  by_cases eq127 : p = 127
  · subst p; norm_num [weight]
  by_cases eq157 : p = 157
  · subst p; norm_num [weight]
  by_cases eq199 : p = 199
  · subst p; norm_num [weight]
  by_cases eq313 : p = 313
  · subst p; norm_num [weight]
  by_cases eq397 : p = 397
  · subst p; norm_num [weight]
  by_cases eq487 : p = 487
  · subst p; norm_num [weight]
  simp only [weight, eq3, eq7, eq13, eq19, eq31, eq37, eq61, eq73, eq79, eq103, eq127, eq157, eq199, eq313, eq397, eq487, if_false]
  exact ⟨one_add_le_B hp.two_le, le_rfl⟩


theorem forced_primes {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : Balance m P) : 313 ∈ P ∧ 157 ∈ P ∧ 79 ∈ P ∧ (∀ p ∈ P, ¬ 313 ∣ p + 1) := by
  obtain ⟨S1, -, -, -, -, -, S7, S8⟩ := facts hP hK54 E
  have h313 := S7 313 (by norm_num) (by decide) (by decide) (by norm_num)
  have h157 := S1 157 (by norm_num) (by decide) (by decide) 313 h313 (by norm_num)
  have h79 := S1 79 (by norm_num) (by decide) (by decide) 157 h157 (by norm_num)
  exact ⟨h313, h157, h79, S8 313 (by norm_num) (by decide) (by decide) (by norm_num)⟩

private theorem edge7 {p : ℕ} (hpp : p.Prime) (ho : Odd p)
    (hsmall : p < 8192 → p = 3 ∨ p % 3 = 1) (hd : 7 ∣ p + 1) :
    (1 + 1 / (7 : ℚ)) * weight p ≤ weight 7 := by
  have hub := (weight_bounds hpp).2
  obtain ⟨j, hj⟩ := ho
  by_cases h : 55 ≤ p
  · exact step_ge (t := 55) (by decide) h hub (by norm_num [weight])
  · have hs := hsmall (by omega)
    have he : p = 13 := by omega
    rcases he with rfl
    norm_num [weight]


private theorem edge13 {p : ℕ} (hpp : p.Prime) (ho : Odd p)
    (hsmall : p < 8192 → p = 3 ∨ p % 3 = 1) (hd : 13 ∣ p + 1) :
    (1 + 1 / (13 : ℚ)) * weight p ≤ weight 13 := by
  have hub := (weight_bounds hpp).2
  obtain ⟨j, hj⟩ := ho
  by_cases h : 181 ≤ p
  · exact step_ge (t := 181) (by decide) h hub (by norm_num [weight])
  · have hs := hsmall (by omega)
    have he : p = 25 ∨ p = 103 := by omega
    rcases he with rfl | rfl
    · norm_num at hpp
    · norm_num [weight]


private theorem edge19 {p : ℕ} (hpp : p.Prime) (ho : Odd p)
    (hsmall : p < 8192 → p = 3 ∨ p % 3 = 1) (hd : 19 ∣ p + 1) :
    (1 + 1 / (19 : ℚ)) * weight p ≤ weight 19 := by
  have hub := (weight_bounds hpp).2
  obtain ⟨j, hj⟩ := ho
  by_cases h : 151 ≤ p
  · exact step_ge (t := 151) (by decide) h hub (by norm_num [weight])
  · have hs := hsmall (by omega)
    have he : p = 37 := by omega
    rcases he with rfl
    norm_num [weight]


private theorem edge31 {p : ℕ} (hpp : p.Prime) (ho : Odd p)
    (hsmall : p < 8192 → p = 3 ∨ p % 3 = 1) (hd : 31 ∣ p + 1) :
    (1 + 1 / (31 : ℚ)) * weight p ≤ weight 31 := by
  have hub := (weight_bounds hpp).2
  obtain ⟨j, hj⟩ := ho
  by_cases h : 247 ≤ p
  · exact step_ge (t := 247) (by decide) h hub (by norm_num [weight])
  · have hs := hsmall (by omega)
    have he : p = 61 := by omega
    rcases he with rfl
    norm_num [weight]


private theorem edge37 {p : ℕ} (hpp : p.Prime) (ho : Odd p)
    (hsmall : p < 8192 → p = 3 ∨ p % 3 = 1) (hd : 37 ∣ p + 1) :
    (1 + 1 / (37 : ℚ)) * weight p ≤ weight 37 := by
  have hub := (weight_bounds hpp).2
  obtain ⟨j, hj⟩ := ho
  by_cases h : 295 ≤ p
  · exact step_ge (t := 295) (by decide) h hub (by norm_num [weight])
  · have hs := hsmall (by omega)
    have he : p = 73 := by omega
    rcases he with rfl
    norm_num [weight]


private theorem edge61 {p : ℕ} (hpp : p.Prime) (ho : Odd p)
    (hsmall : p < 8192 → p = 3 ∨ p % 3 = 1) (hd : 61 ∣ p + 1) :
    (1 + 1 / (61 : ℚ)) * weight p ≤ weight 61 := by
  have hub := (weight_bounds hpp).2
  obtain ⟨j, hj⟩ := ho
  by_cases h : 853 ≤ p
  · exact step_ge (t := 853) (by decide) h hub (by norm_num [weight])
  · have hs := hsmall (by omega)
    have he : p = 121 ∨ p = 487 := by omega
    rcases he with rfl | rfl
    · norm_num at hpp
    · norm_num [weight]


private theorem edge73 {p : ℕ} (hpp : p.Prime) (ho : Odd p)
    (hsmall : p < 8192 → p = 3 ∨ p % 3 = 1) (hd : 73 ∣ p + 1) :
    (1 + 1 / (73 : ℚ)) * weight p ≤ weight 73 := by
  have hub := (weight_bounds hpp).2
  obtain ⟨j, hj⟩ := ho
  by_cases h : 1021 ≤ p
  · exact step_ge (t := 1021) (by decide) h hub (by norm_num [weight])
  · have hs := hsmall (by omega)
    have he : p = 145 ∨ p = 583 := by omega
    rcases he with rfl | rfl
    · norm_num at hpp
    · norm_num at hpp


private theorem edge103 {p : ℕ} (hpp : p.Prime) (ho : Odd p)
    (hsmall : p < 8192 → p = 3 ∨ p % 3 = 1) (hd : 103 ∣ p + 1) :
    (1 + 1 / (103 : ℚ)) * weight p ≤ weight 103 := by
  have hub := (weight_bounds hpp).2
  obtain ⟨j, hj⟩ := ho
  by_cases h : 823 ≤ p
  · exact step_ge (t := 823) (by decide) h hub (by norm_num [weight])
  · have hs := hsmall (by omega)
    have he : p = 205 := by omega
    rcases he with rfl
    norm_num at hpp


private theorem edge127 {p : ℕ} (hpp : p.Prime) (ho : Odd p)
    (hsmall : p < 8192 → p = 3 ∨ p % 3 = 1) (hd : 127 ∣ p + 1) :
    (1 + 1 / (127 : ℚ)) * weight p ≤ weight 127 := by
  have hub := (weight_bounds hpp).2
  obtain ⟨j, hj⟩ := ho
  by_cases h : 1777 ≤ p
  · exact step_ge (t := 1777) (by decide) h hub (by norm_num [weight])
  · have hs := hsmall (by omega)
    have he : p = 253 ∨ p = 1015 := by omega
    rcases he with rfl | rfl
    · norm_num at hpp
    · norm_num at hpp


private theorem edge199 {p : ℕ} (hpp : p.Prime) (ho : Odd p)
    (hsmall : p < 8192 → p = 3 ∨ p % 3 = 1) (hd : 199 ∣ p + 1) :
    (1 + 1 / (199 : ℚ)) * weight p ≤ weight 199 := by
  have hub := (weight_bounds hpp).2
  obtain ⟨j, hj⟩ := ho
  by_cases h : 1591 ≤ p
  · exact step_ge (t := 1591) (by decide) h hub (by norm_num [weight])
  · have hs := hsmall (by omega)
    have he : p = 397 := by omega
    rcases he with rfl
    norm_num [weight]


private theorem edge397 {p : ℕ} (hpp : p.Prime) (ho : Odd p)
    (hsmall : p < 8192 → p = 3 ∨ p % 3 = 1) (hd : 397 ∣ p + 1) :
    (1 + 1 / (397 : ℚ)) * weight p ≤ weight 397 := by
  have hub := (weight_bounds hpp).2
  obtain ⟨j, hj⟩ := ho
  by_cases h : 5557 ≤ p
  · exact step_ge (t := 5557) (by decide) h hub (by norm_num [weight])
  · have hs := hsmall (by omega)
    have he : p = 793 ∨ p = 3175 := by omega
    rcases he with rfl | rfl
    · norm_num at hpp
    · norm_num at hpp


private theorem edge487 {p : ℕ} (hpp : p.Prime) (ho : Odd p)
    (hsmall : p < 8192 → p = 3 ∨ p % 3 = 1) (hd : 487 ∣ p + 1) :
    (1 + 1 / (487 : ℚ)) * weight p ≤ weight 487 := by
  have hub := (weight_bounds hpp).2
  obtain ⟨j, hj⟩ := ho
  by_cases h : 3895 ≤ p
  · exact step_ge (t := 3895) (by decide) h hub (by norm_num [weight])
  · have hs := hsmall (by omega)
    obtain ⟨b, hb⟩ := hd
    have hb7 : b ≤ 7 := by omega
    have he : p = 973 := by interval_cases b <;> omega
    rcases he with rfl
    norm_num at hpp


theorem weight_edge {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : Balance m P) (h3 : ∀ p ∈ P, 3 ∣ p + 1 → 8192 ≤ p)
    {p c : ℕ} (hp : p ∈ P) (hd : c ∣ p + 1)
    (hne : weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) :
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
  obtain ⟨h313, h157, -, no313⟩ := forced_primes hP E
  obtain ⟨-, -, uniqueParent, -, -, -, -, -⟩ := facts hP hK54 E
  obtain ⟨hpp, hp2⟩ := hP p hp
  have hub := (weight_bounds hpp).2
  obtain ⟨j, hj⟩ := hpp.odd_of_ne_two hp2
  have hsmall : p < 8192 → p = 3 ∨ p % 3 = 1 := by
    intro hs
    have hn : ¬ 3 ∣ p + 1 := fun h => (Nat.not_le_of_gt hs) (h3 p hp h)
    by_cases h : 3 ∣ p
    · exact Or.inl (((Nat.prime_dvd_prime_iff_eq (by norm_num) hpp).mp h).symm)
    · omega
  have hc : c ∈ ({3, 7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 157, 199, 313, 397, 487} : Finset ℕ) := by
    by_contra h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    obtain ⟨n3, n7, n13, n19, n31, n37, n61, n73, n79, n103, n127, n157, n199, n313, n397, n487⟩ := h
    exact hne (by simp [weight, n3, n7, n13, n19, n31, n37, n61, n73, n79, n103, n127, n157, n199, n313, n397, n487])
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact step_ge (t := 8192) (by decide) (h3 p hp hd) hub (by norm_num [weight])
  · exact edge7 hpp (hpp.odd_of_ne_two hp2) hsmall hd
  · exact edge13 hpp (hpp.odd_of_ne_two hp2) hsmall hd
  · exact edge19 hpp (hpp.odd_of_ne_two hp2) hsmall hd
  · exact edge31 hpp (hpp.odd_of_ne_two hp2) hsmall hd
  · exact edge37 hpp (hpp.odd_of_ne_two hp2) hsmall hd
  · exact edge61 hpp (hpp.odd_of_ne_two hp2) hsmall hd
  · exact edge73 hpp (hpp.odd_of_ne_two hp2) hsmall hd
  · obtain rfl := uniqueParent 79 (by norm_num) (by decide) (by decide) p hp 157 h157 hd (by decide)
    norm_num [weight]
  · exact edge103 hpp (hpp.odd_of_ne_two hp2) hsmall hd
  · exact edge127 hpp (hpp.odd_of_ne_two hp2) hsmall hd
  · obtain rfl := uniqueParent 157 (by norm_num) (by decide) (by decide) p hp 313 h313 hd (by decide)
    norm_num [weight]
  · exact edge199 hpp (hpp.odd_of_ne_two hp2) hsmall hd
  · exact (no313 p hp hd).elim
  · exact edge397 hpp (hpp.odd_of_ne_two hp2) hsmall hd
  · exact edge487 hpp (hpp.odd_of_ne_two hp2) hsmall hd

end Unitary625
