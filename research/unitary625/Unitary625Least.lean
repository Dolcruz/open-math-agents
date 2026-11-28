import Unitary625Search

namespace Unitary625Search

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

theorem least_shape {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {p : ℕ}
    (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup) (hp : p ∈ P) (hpX : p ∉ X)
    (hmin : ∀ c ∈ P, c < p → c ∈ X) :
    ∃ d ∈ subProds (opens X), ∃ j < 4, ¬ 5 ^ 4 ∣ 5 ^ j * succProd X ∧
      ∃ i, 1 ≤ i ∧ p + 1 = 2 ^ i * (5 ^ j * d) := by
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hmin c hcP (by have := hc.two_le; omega)
    refine mem_opens hcX (fun e => C.hc313 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 4 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 4 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 5 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (5 ^ j * d) := by rw [hiu, hjd]
  refine ⟨d, hmem, j, hjL, ?_, i, hi1, hpw⟩
  intro hbad
  have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
  have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
    (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
  rw [Finset.prod_singleton] at h4
  exact C.led (hbad.trans (h3.trans h4))

/-- A divisor suggested by the certificate can only remove a composite. -/
def composite (f : ℕ → ℕ) (p : ℕ) : Bool :=
  let d := f p
  decide (1 < d ∧ d < p ∧ p % d = 0)

theorem prime_passes {p : ℕ} (hp : p.Prime) (f : ℕ → ℕ) : composite f p = false := by
  simp only [composite, decide_eq_false_iff_not]
  rintro ⟨h1, h2, h3⟩
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

def powerCandidates (w N B : ℕ) : List ℕ :=
  let lo := (N / w).log2 + 1
  let hi := (B / w).log2 + 1
  (List.range (hi - lo)).map fun k => 2 ^ (lo + k) * w - 1

theorem mem_powerCandidates {w N B i p : ℕ} (hw : 0 < w) (hi : 1 ≤ i)
    (hN : N ≤ p) (hB : p < B) (h : p + 1 = 2 ^ i * w) : p ∈ powerCandidates w N B := by
  have hlo : (N / w).log2 + 1 ≤ i := by
    by_cases hz : N / w = 0
    · simp [hz, hi]
    · have hh : N / w < 2 ^ i := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
      have hlog := (Nat.log2_lt hz).mpr hh
      omega
  have hhi : i ≤ (B / w).log2 := by
    have hh : 2 ^ i ≤ B / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
    exact (Nat.le_log2 (by have := Nat.one_le_two_pow (n := i); omega)).mpr hh
  apply List.mem_map.mpr
  refine ⟨i - ((N / w).log2 + 1), List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.add_sub_of_le hlo]
  omega

def pool (f : ℕ → ℕ) (X : List ℕ) (N B : ℕ) : List ℕ :=
  (subProds (opens X)).flatMap fun d =>
    (List.range 4).flatMap fun j =>
      if (5 ^ j * succProd X) % (5 ^ 4) == 0 then []
      else (powerCandidates (5 ^ j * d) N B).filter fun p =>
        decide (N ≤ p ∧ p < B ∧ p ∉ X ∧ p ≠ 5) && !composite f p

theorem least_mem_pool {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N B p : ℕ}
    (f : ℕ → ℕ) (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup) (hp : p ∈ P) (hpX : p ∉ X)
    (hmin : ∀ c ∈ P, c < p → c ∈ X) (hN : N ≤ p) (hB : p < B) (hp5 : p ≠ 5) :
    p ∈ pool f X N B := by
  obtain ⟨d, hd, j, hj, hledger, i, hi, h⟩ := least_shape C hXP hXn hp hpX hmin
  have hn : (5^j * succProd X) % (5^4) ≠ 0 := fun he => hledger (Nat.dvd_of_mod_eq_zero he)
  apply List.mem_flatMap.mpr
  refine ⟨d, hd, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩⟩
  simp only [hn, beq_iff_eq, if_false, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', prime_passes (C.hP p hp).1, and_true]
  exact ⟨mem_powerCandidates (by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h; omega)
    hi hN hB h, hN, hB, hpX, hp5⟩

end Unitary625Search
