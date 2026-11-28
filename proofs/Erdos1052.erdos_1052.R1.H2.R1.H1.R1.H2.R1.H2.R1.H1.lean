import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Least-prime certificates for the unitary perfect number balance at odd core 625.

The window, divisibility, and path-tail lemmas below adapt the public proof by
@aroth01 (lefttosolve2/open-math-agents PR 35099) from odd core 25 to 625.
The underlying path and factor lemmas are those of @adammcarter.
-/
namespace Unitary625Search

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 313 && X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)

/-- The window check: for `d` a product of distinct open members of `X` and `5 ^ j` allowed by the ledger, the
only number `2 ^ i * 5 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProds (opens X)).all (fun d => (List.range 4).all (fun j =>
      (5 ^ j * succProd X) % 5 ^ 4 == 0 || decide (N < 5 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1)))

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 625 * X.prod ≤ 626 * succProd X)

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (5 ^ 1 * succProd X) % 5 ^ 4 == 0 then 0 else
  if (5 ^ 2 * succProd X) % 5 ^ 4 == 0 then 1 else
  if (5 ^ 3 * succProd X) % 5 ^ 4 == 0 then 2 else 3

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 626 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 128 * 625 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 626 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc313 : ∀ p ∈ P, ¬ 313 ∣ p + 1
  led : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h313 : c ≠ 313)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h313, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 5 ^ 4 ∣ 5 ^ a * s) : 5 ^ 4 ∣ 5 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: the closure of the known set moves from `N` to `N'`.

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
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
    have hcX : c ∈ X := hcl c hcP (by omega)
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
  have hwN : 5 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (5 ^ j * d) ≤ 2 ^ i * (5 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have h1 := hall d hmem j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 5 ^ 4 ∣ 5 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | ⟨f, -, ⟨hf1, hfp⟩, hmod⟩
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 625 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 128 + 1) * 626 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 128 * 625 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 128 + 1) * 626 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 128 * 625 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc313 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 5 ^ 4 ∣ 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega : 4 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith


end Unitary625Search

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

/-! Soundness of a bounded-height certificate with unbounded prime tails. -/

namespace Unitary625Search

def jump (X : List ℕ) (N : ℕ) : ℕ :=
  let a := 626 * succProd X
  max N (a / (1250 * X.prod - a) + 1)

theorem jump_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N : ℕ}
    (h : St P X [] N) : St P X [] (jump X N) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hlt => ?_⟩
  by_contra hpX
  have hn : N ≤ p := by by_contra! he; exact hpX (h.2.2.2 p hp he)
  have hu : ¬ upOk (p :: X) = true := fun he => up_kill C (incl h hp hpX) he
  simp only [upOk, decide_eq_true_eq, not_le, succProd, List.map_cons, List.prod_cons] at hu
  let a := 626 * succProd X
  let b := 1250 * X.prod
  have hb : a * (p + 1) < b * p := by
    dsimp [a, b, succProd]
    nlinarith only [hu]
  have hab : a ≤ b := by
    by_contra! he
    have := Nat.mul_le_mul_right p he.le
    nlinarith
  have he := Nat.sub_add_cancel hab
  have hprod := congrArg (· * p) he
  have hq : a < p * (b - a) := by nlinarith only [hb, hprod]
  have hb0 : 0 < b - a := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hq
  have hltp := (Nat.div_lt_iff_lt_mul hb0).mpr hq
  change p < max N (a / (b - a) + 1) at hlt
  omega

def cutoff (X : List ℕ) (N : ℕ) : ℕ :=
  let target := 2 ^ 128 * 1250 * X.prod
  let current := (2 ^ 128 + 1) * 626 * succProd X
  let t := (opens X).length + ledgerLeft X
  max 5 (max N ((2 * t + 4) * target / (target - current) + 1))

def audit (f : ℕ → ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, X, N => upOk X || lowOk X N
  | k + 1, X, N =>
    let J := jump X N
    let B := cutoff X J
    upOk X || lowOk X J ||
      (lowOk X B && (pool f X J B).all (fun p => lowOk X p || audit f k (p :: X) (p + 1)))

theorem audit_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (h5 : 5 ∉ P) (f : ℕ → ℕ) :
    ∀ k X N, audit f k X N = true → St P X [] N → False
  | 0, X, N, hg, h => by
    simp only [audit, Bool.or_eq_true] at hg
    rcases hg with hu | hl
    · exact up_kill C h hu
    · exact low_kill C h hl
  | k + 1, X, N, hg, h => by
    simp only [audit, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at hg
    have hj := jump_sound C h
    rcases hg with (hu | hl) | ⟨hcut, hall⟩
    · exact up_kill C h hu
    · exact low_kill C hj hl
    let B := cutoff X (jump X N)
    by_cases hb : ∀ p ∈ P, p < B → p ∈ X
    · exact low_kill C ⟨h.1, h.2.1, h.2.2.1, hb⟩ hcut
    push Not at hb
    obtain ⟨q, hqP, hqB, hqX⟩ := hb
    let Q := P.filter (fun p => p ∉ X)
    have hq : q ∈ Q := Finset.mem_filter.mpr ⟨hqP, hqX⟩
    have hne : Q.Nonempty := ⟨q, hq⟩
    let p := Q.min' hne
    have hpQ : p ∈ Q := Finset.min'_mem Q hne
    obtain ⟨hpP, hpX⟩ := Finset.mem_filter.mp hpQ
    have hmin : ∀ c ∈ P, c < p → c ∈ X := by
      intro c hc hcp
      by_contra hcX
      exact (not_le_of_gt hcp) (Finset.min'_le Q c (Finset.mem_filter.mpr ⟨hc, hcX⟩))
    have hpB : p < B := (Finset.min'_le Q q hq).trans_lt hqB
    have hJ : jump X N ≤ p := by by_contra! hh; exact hpX (hj.2.2.2 p hpP hh)
    have hp5 : p ≠ 5 := fun he => h5 (he ▸ hpP)
    have hpIn := least_mem_pool C f h.1 h.2.1 hpP hpX hmin hJ hpB hp5
    have hsp : St P X [] p := ⟨h.1, h.2.1, h.2.2.1, hmin⟩
    rcases hall p hpIn with hl | ht
    · exact low_kill C hsp hl
    · apply audit_sound C h5 f k (p :: X) (p + 1) ht
      have hin := incl hsp hpP hpX
      refine ⟨hin.1, hin.2.1, hin.2.2.1, fun x hx hxp => ?_⟩
      by_cases hxp' : x = p
      · simp [hxp']
      · exact List.mem_cons_of_mem _ (hmin x hx (by omega))

end Unitary625Search

/-! Divisor witnesses for the least-prime calculation. The soundness check
verifies each returned divisor and does not assume that this table is complete. -/
namespace Unitary625Search

def chooseDivisor (n product : ℕ) (alternatives : List ℕ) : ℕ :=
  let d := n.gcd product
  if d < n then d else (alternatives.find? (fun t => t < n && n % t == 0)).getD 1

private def bucket0 (n key : ℕ) : ℕ :=
  (if key < 8 then (if key < 4 then (if key < 2 then (if key < 1 then chooseDivisor n 637675291873576324512691667 [509, 29, 17, 23, 53, 107, 149, 67, 167, 139, 73, 31, 383, 97] else chooseDivisor n 8601429872328051437745804239788221588611740384281890573 [41, 23, 31, 53, 271, 317, 83, 29, 103, 1867, 613, 71, 1381, 421, 17, 6121, 20411, 1193, 797, 149111, 73, 251]) else (if key < 3 then chooseDivisor n 130200406171571299165691115104484202726709947 [19, 29, 23, 37, 17, 43, 101, 307, 941, 41, 59, 1933, 229469, 179, 79, 1831, 241, 29021, 67] else chooseDivisor n 5664605328560462726660106037162589399493452046341193937397 [17, 53, 23, 61, 29, 9643, 31, 677, 163, 359, 157, 6373, 2033609, 113, 2609, 59, 499, 937, 1801, 787, 556289])) else (if key < 6 then (if key < 5 then chooseDivisor n 57999281190600308214641107365397132266181320385999473417204595812793 [17, 73, 19, 991, 199, 127, 29, 541, 271, 13331, 3221, 6637, 89, 41, 61, 389, 31, 3187, 167, 113, 197, 3167, 3457, 107, 4325333, 503] else chooseDivisor n 403313310529188683655111067551598097850006698101069 [17, 19, 43, 47, 79, 199, 53, 263, 563, 41, 919, 107, 337, 113, 8297, 163, 252481, 373, 61, 67, 223, 281]) else (if key < 7 then chooseDivisor n 9762032399604677053868219923543899719146511839297256198541318118491799 [17, 31, 53, 83, 577, 1109, 43, 131, 1123, 193, 41, 59, 29, 6287, 20873, 3343, 24029, 51659, 7879, 19, 797, 191, 89, 17183, 67, 60427] else chooseDivisor n 5703843851353800298429008800136197680726004746404062487209242532680638913 [23, 17, 43, 181, 557, 757, 71, 47, 4339, 4987, 317, 197, 2099, 827, 2617, 139, 251, 29, 653, 127, 10597, 61, 1741, 67, 59, 267727, 89, 31, 787]))) else (if key < 12 then (if key < 10 then (if key < 9 then chooseDivisor n 1698290918222819121027738929189872815886259169493576076330177 [17, 691, 683, 31, 337, 29, 1021, 1019, 5903, 23, 28591, 601, 8609, 103001, 43, 158243, 179, 556267, 19, 167, 151] else chooseDivisor n 65629260100739140957309848445652941546899908106238579 [19, 17, 43, 37, 61, 41, 47, 151, 109, 139, 1483, 77291, 49433, 55511, 613, 101, 59, 14543, 461, 61651]) else (if key < 11 then chooseDivisor n 955901655935766686900687767481252562739260961297 [17, 29, 31, 37, 41, 73, 4993, 4861, 47, 15271, 9511, 31541, 48751, 347, 53, 19, 457, 13883] else chooseDivisor n 15336091690514662797679425974460567698825459243852778517 [19, 29, 23, 31, 17, 1453, 37, 61, 89, 113, 101, 29501, 76831, 1559, 223, 109, 719, 6427, 1117, 2129, 41, 379, 47])) else (if key < 14 then (if key < 13 then chooseDivisor n 55061107028563260921340445986294466974940366953 [23, 31, 137, 17, 53, 487, 29, 2213, 101, 743, 4787, 241, 33029, 59, 43, 109, 7583, 719, 4643] else chooseDivisor n 320516487370942082661232988020506093617743485969782939058012185111721643735487633 [73, 19, 43, 443, 157, 193, 127, 1571, 229, 41, 263, 3823, 311981, 293, 104347, 79, 563, 1052063, 89, 17, 557, 317, 547, 1289, 3559, 59, 241, 61, 23, 239, 149]) else (if key < 15 then chooseDivisor n 799501191080133887994772592685673469753981375152906522063 [19, 29, 31, 47, 601, 83, 2399, 41, 431, 1987, 107, 5779, 14411, 17, 53, 3583, 877, 229, 23, 43, 331, 11383, 109, 101] else chooseDivisor n 373987624379096004334901686717816626451530330273798991 [17, 61, 37, 19, 59, 193, 113, 53, 239, 283, 1867, 1039, 1637, 151, 313, 109, 3931, 23, 73, 143609, 11701, 613]))))

private def bucket16 (n key : ℕ) : ℕ :=
  (if key < 24 then (if key < 20 then (if key < 18 then (if key < 17 then chooseDivisor n 4742357362151590155236160769438897146351186157 [31, 59, 19, 97, 787, 73, 157, 631, 103, 67, 1123, 9769, 349, 191, 331, 89, 61, 29, 939901] else chooseDivisor n 6772733787277674446052639524151191026522129679459 [17, 19, 73, 47, 29, 353, 37, 337, 1033, 16451, 1553, 31, 503, 59, 251, 43, 173, 181, 47521, 617, 199]) else (if key < 19 then chooseDivisor n 385867125932992751209423840065365634808285527127472204609 [29, 23, 17, 31, 941, 139, 61, 1753, 59, 67, 1289, 71, 193, 101, 7789, 37, 467, 19, 1523, 1051, 2143, 53, 107, 977, 229] else chooseDivisor n 5827871599424208873843518079022292581 [17, 29, 37, 6703, 197, 367, 103, 19, 127, 151, 31, 23, 2543, 47, 97, 449, 4733])) else (if key < 22 then (if key < 21 then chooseDivisor n 16768021821774402943780051505395331725933175154161265369048047435363717710382771 [23, 37, 157, 29, 97, 31, 83, 1109, 3457, 19, 26321, 163, 197, 113, 17989, 461, 151, 265021, 11299, 7237, 59, 8693, 74189, 61578701, 167, 234721] else chooseDivisor n 55552940512022658408638964041427917645128479863564143002374569301475539 [17, 47, 29, 19, 41, 251, 73, 107, 659, 1301, 131, 179, 607, 193, 191, 233, 2267, 2297, 3061, 181, 1597, 2173001, 372149, 239849, 16759]) else (if key < 23 then chooseDivisor n 10379423042653536514455258562647590735422972210934159098345884087903097 [17, 47, 23, 73, 223, 373, 163, 113, 1789, 149, 53, 37, 211, 103, 3251, 569, 83, 379, 61, 193, 21379, 16987, 98057, 859, 317, 6329, 109, 97] else chooseDivisor n 5853862482614222433555858624705405519934366323620919490573844632519 [17, 31, 29, 89, 139, 157, 37, 79, 19, 84047, 67, 6221, 461, 47, 2819, 541, 23, 59, 241, 129499, 181, 1871, 2140349, 1407473, 71]))) else (if key < 28 then (if key < 26 then (if key < 25 then chooseDivisor n 129809499259906346109163475370363627434890715062346131741811 [53, 23, 193, 467, 31, 997, 1259, 1531, 1667, 373, 17, 827, 337, 113131, 1361, 19, 691433, 11839, 103, 4129, 661] else chooseDivisor n 23814302153018556987504951960163732596017209315331 [41, 29, 19, 1259, 5927, 619, 97, 631, 1583, 117353, 17, 59447, 2971, 53, 941, 881, 353, 431]) else (if key < 27 then chooseDivisor n 1896730095954867512919640308149533804219018930497261664995428663 [29, 23, 17, 71, 19, 61, 1709, 53, 733, 197, 31, 41, 103, 193, 47, 139, 10477, 6857, 9043, 153701, 1435339, 421, 109, 599, 239] else chooseDivisor n 180059716394521556092294476404236708507 [17, 59, 31, 23, 83, 197, 433, 1301, 137, 37, 347, 103, 241, 5689, 41, 193, 13907])) else (if key < 30 then (if key < 29 then chooseDivisor n 3920204375058960228354288102030237001816996233879336335924119259741 [73, 17, 29, 79, 19, 23, 59, 41, 257, 61, 1109, 101, 37, 311, 37357, 2837, 157, 2339, 163, 107, 47, 53, 223, 6037, 739, 193, 21929, 9067] else chooseDivisor n 1979296573577445755475745806424206233439500252450687654166616577 [19, 29, 71, 587, 17, 179, 1801, 61, 43, 421, 31, 4523, 83, 419, 2677, 412037, 79, 239, 691, 797, 53, 173, 14843, 1871099]) else (if key < 31 then chooseDivisor n 13294553258340321131990226818030542506801219364364657252801578057267 [23, 89, 19, 73, 53, 41, 17, 233, 101, 24379, 523, 149, 29, 25939, 829, 1009, 68699, 59, 8539, 977, 139187, 347, 147709, 18679] else chooseDivisor n 16425829387815675574252575710891586831835401916738803711055259 [17, 383, 41, 359, 31, 23, 61, 7919, 103, 233, 163, 29, 71, 107, 109, 229, 30097, 19, 37, 1009, 22859, 6983, 1277, 4759, 1117]))))

private def bucket32 (n key : ℕ) : ℕ :=
  (if key < 40 then (if key < 36 then (if key < 34 then (if key < 33 then chooseDivisor n 156657471709151336240741773953639743288976892041983454408881399 [31, 59, 41, 139, 773, 263, 1873, 3361, 179, 397, 277, 1663, 3833, 23, 3529, 17, 1879, 521, 161771, 3943, 19, 50593, 113] else chooseDivisor n 4696250811316331373778979872044494398416213087266416232284603757 [19, 17, 23, 193, 149, 607, 577, 433, 1373, 37, 29, 31, 13963, 137, 103, 61, 733, 90841, 1409, 43, 2383, 109, 97, 107, 1217, 71, 281]) else (if key < 35 then chooseDivisor n 12596306952532784193294759795964900777194488965412841459691 [17, 37, 31, 1423, 59, 67, 89, 1619, 19, 191, 53, 61, 173, 1429, 23, 199, 79, 127, 107, 41, 251, 1051, 743, 4871, 113, 269, 47] else chooseDivisor n 5354102319379095911631488485231884891784548612292574986749817 [41, 17, 83, 37, 47, 29, 19, 23, 97, 5827, 71, 107, 4079, 67, 5851, 43, 173, 1699, 1321, 157, 64811, 503, 1381, 1571, 3299])) else (if key < 38 then (if key < 37 then chooseDivisor n 76538030923551504458087225555119586701365198867280483740853 [17, 43, 61, 41, 29, 9901, 139, 14821, 829, 431, 317, 1861, 10891, 523, 113, 37, 20509, 1583, 97, 83, 1021, 2297, 23] else chooseDivisor n 729712016232803360723998165049677908657531639842961211722461 [17, 53, 31, 23, 19, 47, 59, 229, 199, 67, 37, 283, 227, 353, 163, 113, 659, 110647, 1483, 317, 257, 70841, 109, 1913, 3511]) else (if key < 39 then chooseDivisor n 13660975466631618622465463664449740953680038073 [19, 37, 41, 29, 31, 17, 577, 1289, 43, 83, 53, 13789, 16787, 79, 1609, 709, 281, 937, 599, 67] else chooseDivisor n 78252364984522728427965222869142749482982252443 [17, 107, 479, 31, 233, 19, 41, 3539, 151, 223, 1014317, 59, 73, 43853, 1093, 12539, 367, 139]))) else (if key < 44 then (if key < 42 then (if key < 41 then chooseDivisor n 12265919258687618036677259701309312729054168816821277 [31, 17, 37, 61, 23, 19, 181, 43, 167, 3529, 16927, 173, 461, 1499, 101, 131, 29, 61843, 179, 41, 75641, 193] else chooseDivisor n 4938416570459864651113722128298274441976524512885376083496223 [17, 31, 19, 71, 89, 1597, 53, 59, 5689, 1063, 37, 107, 131, 4021, 839, 2287, 61, 5758523, 23, 157, 2539, 67141, 29, 103]) else (if key < 43 then chooseDivisor n 413856939156667357845381622660903004782357780478013407 [41, 37, 23, 47, 431, 757, 31, 223, 9547, 8011, 109, 29, 691, 967, 17, 151, 376811, 27475319, 389, 67] else chooseDivisor n 34451893633098539318560559319719191958437671391642952771819212862107 [29, 43, 17, 103, 499, 2801, 71, 2371, 61, 41, 61949, 30133, 31, 36473, 167, 557, 175699, 6703, 73, 37, 109, 197, 1237, 487, 3319])) else (if key < 46 then (if key < 45 then chooseDivisor n 1246900406113644709159089979468555583886504786071663189670961 [17, 23, 71, 103, 811, 37, 1747, 191, 149, 199, 31, 8317, 47, 89, 157, 79, 239, 2447, 751, 19, 101627, 43, 116741, 25793] else chooseDivisor n 28273665941803275618954644236643782616821643306696860084266039569486407153138506312591234162836249 [37, 29, 137, 193, 857, 2819, 2081, 1093, 739, 18013, 773, 6131, 2129, 67, 3217, 83, 127, 79, 1511, 142789, 241, 213881, 363523, 353, 43451, 25703, 769, 827, 31, 229, 89, 17, 691]) else (if key < 47 then chooseDivisor n 161834418649537059816866121928523587221938601247361139065980918219 [17, 43, 53, 31, 569, 2689, 47, 397, 709, 311, 5641, 19, 229, 293, 4129, 647, 29, 173, 13627, 313, 10399, 809, 491, 23, 13367, 41] else chooseDivisor n 760971974926301913563811736259801893431841 [17, 23, 19, 61, 71, 79, 311, 9293, 113, 35279, 1789, 401, 173, 53, 4243, 1787, 521]))))

private def bucket48 (n key : ℕ) : ℕ :=
  (if key < 56 then (if key < 52 then (if key < 50 then (if key < 49 then chooseDivisor n 37015711143837527494475786948595449341089351027004057247650624620551449 [17, 29, 53, 317, 31, 23, 19, 151, 269, 1723, 103, 61, 3271, 11161, 587, 281, 5309, 37, 3911, 601, 5563, 3157277, 103951, 28513, 71, 73] else chooseDivisor n 6964192697322611857354016699677680259421587214473 [19, 79, 17, 23, 5009, 547, 139, 89, 439, 227, 1483, 2113, 1373, 37, 3779, 307, 41, 83609, 31, 179]) else (if key < 51 then chooseDivisor n 707566131456141864312787497745460597513014798799 [89, 29, 17, 41, 101, 59, 19, 151, 10781, 307, 419, 4973, 4049, 2027, 3257, 162389, 461, 1667] else chooseDivisor n 1185086302139778503140508656847577127790170610120923080580426669482834197 [23, 59, 17, 29, 19, 31, 37, 181, 97, 5669, 3433, 107, 151, 5857, 83857, 1223, 57773, 1249, 167, 337, 4649, 937, 47, 103, 494341, 1307, 443])) else (if key < 54 then (if key < 53 then chooseDivisor n 27186395149054807033456137607047085828321097 [19, 17, 29, 31, 61, 53, 167, 41, 113, 3037, 43, 23, 12457, 20359, 97, 89, 257, 3767, 5879] else chooseDivisor n 8917215438297548520814569228878193423621449793102407543321449290459157 [19, 113, 17, 61, 31, 8627, 241, 41, 383, 67, 593, 563, 3847, 103, 829, 47, 1013, 107, 23, 131, 83719, 59, 4079, 83, 4421, 43, 32839, 3361]) else (if key < 55 then chooseDivisor n 15340793072039363578361411708085763135607059109906971469 [17, 29, 71, 43, 41, 19, 23, 1531, 1373, 619, 139, 47857, 181, 61, 53, 974657, 269, 101, 449, 233, 179, 293, 773] else chooseDivisor n 3305661178686370871964826212335265699838775275242979015010899211 [19, 23, 17, 83, 31, 593, 251, 47, 29, 829, 2477, 59, 163, 101, 281, 37, 79, 127, 883, 84673, 277, 49103, 877, 199, 367, 62903]))) else (if key < 60 then (if key < 58 then (if key < 57 then chooseDivisor n 16560359075937318449312068814299506592021727 [17, 19, 23, 71, 113, 127, 1663, 149, 6661, 101, 1213, 17207, 4643, 29, 59, 1297523, 61] else chooseDivisor n 49816458790519833395570412055053274456351814622663418421947 [17, 37, 29, 127, 449, 19, 31, 109, 113, 3299, 29753, 7229, 241, 433, 59149, 2473, 23, 1657, 4385323, 5419, 673]) else (if key < 59 then chooseDivisor n 3435453261488286285275749398907259675483 [71, 19, 61, 29, 17, 1553, 37, 23, 47, 67, 31, 383, 163, 89, 53, 41, 41687, 1304137] else chooseDivisor n 1295006269071679904572077464240173685925347707 [17, 23, 19, 41, 71, 31, 43, 953, 677, 401, 127, 709, 29, 823, 163, 59, 101, 276371, 613, 491])) else (if key < 62 then (if key < 61 then chooseDivisor n 12016846428512476341574421515271903720794639287066448360157051305225406967709 [17, 59, 47, 41, 31, 97, 53, 251, 23, 19759, 5849, 71, 5003, 157, 149, 131, 36191, 1367, 9689, 311, 1373, 83, 2129, 44497, 2269, 19, 98411, 7867] else chooseDivisor n 12412572283113058558430522975865242578844496186780047522484922567918886794513 [29, 37, 17, 5557, 53, 31, 127, 347, 467, 241, 643, 281, 4787, 107, 19, 1553, 479, 67, 491, 41, 59443, 331, 165229, 6691, 2087, 23, 1481, 5507969]) else (if key < 63 then chooseDivisor n 2197135243864876552642089001598415438597018846294292021 [17, 31, 23, 881, 409, 521, 383, 49823, 1597, 67, 41, 149, 71, 3221, 863, 55381, 1291, 5563, 593, 1663] else chooseDivisor n 90574513750037755922084948106061892118482347179960377061930152986479451 [17, 29, 67, 137, 2711, 503, 19, 163, 12037, 311, 24337, 4831, 223, 181, 6637, 113, 29741, 61757, 59, 2731, 1063, 103, 769, 199, 23, 3119]))))

private def bucket64 (n key : ℕ) : ℕ :=
  (if key < 72 then (if key < 68 then (if key < 66 then (if key < 65 then chooseDivisor n 3729869821631209924039885330838083401610728290034209162756524877 [29, 37, 53, 89, 211, 593, 3467, 3373, 11393, 41, 131, 199999, 13709, 17, 19, 12601, 2473, 691, 97, 31, 543637, 83, 3181] else chooseDivisor n 4105320283746796277315570806590959395497443765001387934871 [29, 53, 163, 31, 41, 167, 701, 37, 859, 8111, 89, 307, 42223, 107, 17, 15731, 67, 101, 179, 131, 577007, 173, 19, 43]) else (if key < 67 then chooseDivisor n 231047961254415630797228052512471569353171223879623907 [17, 23, 29, 61, 293, 89, 19, 281, 53, 5647, 109, 6043, 719, 25801, 513881, 1148111, 2126149, 523] else chooseDivisor n 764891669516660365967141440975785251158054877290019590764510451 [23, 29, 17, 43, 19, 1483, 37, 191, 41, 97, 269, 71, 19013, 48341, 59, 32141, 317, 5693, 11489, 15149, 163, 2273, 101, 61, 83])) else (if key < 70 then (if key < 69 then chooseDivisor n 637361100264351323194951060090951915629166517253220946681 [19, 43, 17, 41, 31, 607, 2963, 23, 82889, 7229, 877, 83, 79, 185737, 24767, 313, 107, 29, 131, 67213, 47, 137] else chooseDivisor n 4917277829651003004941289973725649232824537986708522660589674697333943728801451 [37, 53, 173, 43, 241, 47, 41, 311, 1567, 23, 67, 617, 5261, 157, 31, 54751, 73673, 13757, 307, 22961, 19, 61, 97, 3067, 29, 2713, 13291, 1051, 4007, 103]) else (if key < 71 then chooseDivisor n 1022145172986786171106944534381330071556129289067463056211011517230659908949 [17, 23, 31, 443, 37, 1597, 19, 491, 109, 263, 2381, 1889, 67, 18199, 29, 39631, 1447, 991889, 107, 2111, 54181, 647, 571, 575837, 511457] else chooseDivisor n 33071528659492254116148092187381240854048437056910204243655460294076029731720443 [37, 17, 29, 19, 569, 277, 43, 31, 1987, 4561, 23, 157, 11351, 199, 227, 673, 61, 1553, 599, 293, 271, 3571, 191, 45119, 812477, 6793, 41, 71, 937, 19267]))) else (if key < 76 then (if key < 74 then (if key < 73 then chooseDivisor n 299137621367634719310447611551322516817319901539733407368886954631 [17, 41, 19, 31, 157, 139, 29, 101, 229, 61, 23, 271, 59, 197, 379, 733, 1301, 80909, 137, 163, 245899, 5381, 58073, 46181, 4861] else chooseDivisor n 1375977797378228439080006284972908423137150259124009 [23, 67, 31, 337, 311, 71, 467, 2293, 457, 83, 29879, 269, 17, 277, 73, 193, 43, 30829, 1334771, 101]) else (if key < 75 then chooseDivisor n 4368413438771783060475915472496297978665246070770944117267689 [23, 17, 131, 83, 53, 1307, 31, 13963, 43, 59, 9277, 6121, 227, 239, 353, 169019, 12497, 41, 431, 677, 828917, 593] else chooseDivisor n 121103963543943133600069567041200608470864853834891503583397 [31, 17, 37, 103, 43, 41, 29, 1307, 151, 359, 199, 53173, 229, 1309549, 42013, 431, 97, 829, 307, 109, 227, 10091, 47])) else (if key < 78 then (if key < 77 then chooseDivisor n 23368908284499074885623084813007812132584732019673361735814542404471 [29, 19, 67, 31, 2437, 107, 2243, 1031, 4931, 41, 433, 127, 463, 257, 20809, 83, 13063, 17, 28627, 73, 71, 231019, 53, 233, 157667] else chooseDivisor n 990289034823363573640897293156654854985832899992920787 [31, 71, 19, 29, 257, 251, 701, 17, 601, 5209, 43, 337, 67, 59, 61, 89, 8779, 47, 709, 23, 269, 587, 1026917]) else (if key < 79 then chooseDivisor n 16145274941800082489860699781231714053 [31, 17, 23, 181, 73, 71, 41, 491, 743, 257, 89, 941, 67, 61, 107, 281, 19, 1889] else chooseDivisor n 1653809938941115506428445758990869770620188935279618970509793 [17, 19, 41, 853, 103, 109, 479, 24977, 1723, 227, 149, 43, 571, 401, 239, 89, 37, 9551, 359, 15973, 1609, 408803, 67]))))

private def bucket80 (n key : ℕ) : ℕ :=
  (if key < 88 then (if key < 84 then (if key < 82 then (if key < 81 then chooseDivisor n 14936979530739041810772632822302122080489433041 [19, 17, 41, 23, 71, 191, 101, 257, 109, 29, 103, 457, 124781, 31, 79, 57709, 179, 61, 97, 50129] else chooseDivisor n 3298299286735605566942809663067296514531025102396311596273183308646186867327081 [31, 19, 47, 431, 2083, 1187, 6637, 1997, 59, 79, 2113, 53, 137, 29, 572417, 17, 6323, 101, 71, 3527, 263, 37, 20233, 43, 36319, 109, 277, 241, 1789, 653]) else (if key < 83 then chooseDivisor n 99952587927684852235761408342967724924473654878577130775631 [37, 41, 17, 61, 97, 23, 31, 241, 18911, 181, 71, 491, 43, 8641, 307, 2917, 199, 1433, 197, 157, 53, 331, 4421, 83, 19, 89] else chooseDivisor n 3117266389299671048431655253936270522460632208357 [19, 83, 29, 17, 317, 41, 1193, 223, 103, 73, 1523, 2081, 307, 91771, 8093, 4789, 239, 137, 1361])) else (if key < 86 then (if key < 85 then chooseDivisor n 426898427512978383364660150096944807557113310903763754019 [17, 19, 43, 127, 257, 199, 103, 379, 229, 181, 157, 79, 37, 54347, 21599, 33317, 89, 149, 283, 7963, 5452933] else chooseDivisor n 2120955503596207145763023089051 [17, 29, 31, 23, 73, 89, 19, 773, 3767, 139, 1543, 599, 193, 677]) else (if key < 87 then chooseDivisor n 263028562716029300999539085954334213865403 [19, 17, 31, 103, 307, 709, 283, 367, 67, 157, 23, 37, 4159, 467, 397, 3792161, 431] else chooseDivisor n 76841691078239341665232116179450327452048600279073432597847497 [19, 73, 139, 61, 29, 743, 6079, 23, 2207, 41, 3593, 26431, 56821, 2683, 229, 31, 9931, 3697, 295439, 67, 107, 2999]))) else (if key < 92 then (if key < 90 then (if key < 89 then chooseDivisor n 155613188286791205572921951967819871737666088785294437834736633276599342439299 [17, 31, 83, 211, 29, 349, 461, 641, 23, 73, 8731, 1223, 547, 503, 109, 67, 90931, 139, 71, 37, 2273, 132667, 8527, 241, 18041, 4001, 199, 601, 881] else chooseDivisor n 13889412539681922532192561822284320442970616034830326155631177457495873 [29, 53, 31, 17, 211, 1193, 431, 1423, 37, 5009, 467, 101, 251, 691, 461, 167, 221999, 463, 19, 8353, 263, 110023, 107, 71, 124171, 2137]) else (if key < 91 then chooseDivisor n 10250927238783521007761077549403672964160785174472387 [17, 29, 2131, 8647, 353, 23, 397, 173, 3461, 307, 31, 101, 97511, 19, 1361, 44383, 2081, 967, 37, 73] else chooseDivisor n 54869344943574616065486274502979540143539109042084376757 [23, 41, 79, 17, 137, 47, 373, 163, 1031, 61, 647, 2309, 67, 59, 709, 5737, 2711, 29, 53, 19, 32779, 89, 419, 757])) else (if key < 94 then (if key < 93 then chooseDivisor n 1610815832795856406375193669118585861433866215061263 [17, 37, 19, 59, 1667, 151, 5381, 163, 383, 179, 73, 67, 79, 53, 482093, 617, 71, 7411, 47089373] else chooseDivisor n 239675315317368702644118845773854911274560127357664760243 [17, 23, 31, 47, 19, 167, 4373, 739, 101, 14897, 1993, 66821, 809, 41, 29, 319601, 599, 2221, 191, 443, 61, 97]) else (if key < 95 then chooseDivisor n 95306441267877691773787939264887529497533319119606769129942828980039 [17, 19, 23, 41, 197, 1759, 113, 37, 1303, 103, 13159, 14897, 89, 1789, 107, 47, 5717, 691, 263, 79, 223, 191, 164531, 461, 1171, 241, 137] else chooseDivisor n 538538276378061071749227636540346576606562352714396916016340109121 [149, 29, 1049, 19, 17, 2143, 43, 23, 151, 30941, 257, 71, 3019, 293, 31, 193, 97, 271, 47, 4813, 13249, 2459, 1087, 109, 617, 157, 173]))))

private def bucket96 (n key : ℕ) : ℕ :=
  (if key < 104 then (if key < 100 then (if key < 98 then (if key < 97 then chooseDivisor n 3274151791677101529186608677750773769 [17, 223, 23, 67, 1699, 419, 719, 137, 83, 157, 643, 73, 61, 199, 1076443] else chooseDivisor n 101024473692212706026902699742527458650923743866999192447311 [19, 17, 29, 23, 61, 37, 41, 1249, 1091, 541, 31, 127, 139, 43, 1697, 47, 73, 83, 197, 2971, 2713, 1693, 4099, 2621, 20929]) else (if key < 99 then chooseDivisor n 439135651504388953429055393590749529423494693782280525977589550739014761475641079 [19, 17, 43, 59, 743, 31, 2683, 89, 83, 211, 103, 24907, 78779, 217849, 23789, 23, 383, 147551, 24019, 2903, 569, 47, 2273, 41, 9433, 1997, 29, 43049] else chooseDivisor n 602408824430920095611277619939641109249987376867 [17, 569, 37, 23, 1447, 3389, 29, 25097, 19, 38993, 10853, 13411, 137, 27631, 50231053])) else (if key < 102 then (if key < 101 then chooseDivisor n 57754639841002347942995764405792011582330161 [19, 37, 29, 17, 263, 41, 227, 313, 331, 3793, 31, 1103, 71, 47, 61, 7591, 613, 521, 10267] else chooseDivisor n 808672730279510197776223095370202766819225152177701987298800335316752737524499 [41, 17, 419, 109, 19, 31, 89, 3847, 131, 631, 173, 151, 29, 37, 23, 47, 36709, 47279, 419933, 2243, 269, 59, 104479, 263, 523, 1027003, 193, 680539]) else (if key < 103 then chooseDivisor n 4541931196812830167353571715717999919481372872575938997792054936711317 [29, 71, 47, 1481, 149, 23, 43, 83, 1499, 2833, 15331, 107, 229, 929, 1291, 67, 5881, 59, 21379, 31, 22159, 491, 37, 19, 677, 7129, 2381] else chooseDivisor n 73566142872043099662918785833370801725536396638952109 [31, 17, 29, 47, 499, 23, 1637, 19, 386051, 179, 73, 41, 719, 43, 8933, 523, 14057, 347, 53, 246017, 151]))) else (if key < 108 then (if key < 106 then (if key < 105 then chooseDivisor n 4117178625654847277477892815009785209661562380029813884780869070251 [17, 47, 29, 607, 647, 79, 239, 139, 6199, 2477, 3539, 251, 443, 709, 683, 163, 499, 59, 31, 23, 44701, 26497, 2791, 907, 5743] else chooseDivisor n 40463359809223288251885246541757057179066589213925509 [19, 17, 29, 37, 23, 277, 181, 83, 5323, 18617, 101, 71, 1979, 8011, 28867, 2617, 27481, 107, 811, 601]) else (if key < 107 then chooseDivisor n 2641217895727962448013058813762029027774924019467626363396217 [23, 127, 3557, 43, 97, 3989, 17, 4111, 1571, 157, 53, 4519, 14851, 67, 431, 463, 59, 8597, 29, 733, 51263, 33721] else chooseDivisor n 22046361301532927387424500244056153617899202360051542288598018895318030025064707079282147 [19, 43, 67, 157, 23, 17, 503, 97, 1613, 2347, 3823, 233, 1567, 7477, 9689, 2683, 263, 107, 607, 8597, 277, 33457, 859, 167, 41, 1171, 331, 594571, 577, 8513, 14449])) else (if key < 110 then (if key < 109 then chooseDivisor n 10556389336552417405252919898068585934323795642194116944213 [17, 179, 19, 491, 101, 109, 41, 43, 139, 2473, 919, 229, 47, 82237, 331, 73, 576883, 71, 31, 11611253, 192347] else chooseDivisor n 1766871032407021210343922161701194175317987162751692394887737 [17, 37, 79, 211, 23, 439, 61, 43, 3271, 3769, 1409, 83, 58099, 89519, 2393, 881, 167, 311, 127, 20719, 463, 6361]) else (if key < 111 then chooseDivisor n 883688945032623088389794093132731714751134372658351611814177627 [17, 19, 569, 127, 83, 97, 11047, 29, 9283, 167, 6673, 577, 71, 53, 29311, 113, 347, 43, 151, 54193, 59, 31, 6337, 107, 1303] else chooseDivisor n 575755724947729879033911046080451116807364932193351627267273337 [19, 353, 59, 17, 719, 5309, 131, 2153, 31193, 263, 61, 41, 102797, 43, 71, 37, 6211, 97, 73, 2011, 31, 89, 23, 79, 83, 9067]))))

private def bucket112 (n key : ℕ) : ℕ :=
  (if key < 120 then (if key < 116 then (if key < 114 then (if key < 113 then chooseDivisor n 33247625112624719377532999801409307771524442582949672339 [47, 17, 29, 2383, 19, 107, 239, 157, 349, 167, 151, 431, 8803, 59, 1039, 1471, 109, 5419, 197, 163, 37, 162413, 23] else chooseDivisor n 44293001957550053017051155282012447268528468912086888421261 [31, 19, 17, 23, 41, 109, 5927, 29, 43, 179, 208891, 138323, 528433, 11969, 14489, 192883, 227, 59107, 101, 47]) else (if key < 115 then chooseDivisor n 1600033031053838023600481977304157647232797529413178779942191 [29, 23, 73, 17, 41, 19, 1801, 439, 67, 107, 199, 37, 211, 293, 1013, 1567, 157, 90989, 306239, 23399, 24023, 433, 569] else chooseDivisor n 2203286129921491397810148370384225693033620640189943 [17, 31, 23, 421, 157, 19, 41, 137, 29, 44089, 53, 6977, 47, 149, 163, 101, 79, 73, 349, 241, 937, 9721, 107])) else (if key < 118 then (if key < 117 then chooseDivisor n 1645881083910799010485800820758617895501008758994383703533690494937227838807 [17, 43, 41, 19, 1787, 31, 641, 7103, 101, 113, 61, 23, 59, 181, 3851, 8581, 46877, 227, 89, 67, 22741, 78437, 37, 149, 691, 1352209, 191, 18211] else chooseDivisor n 89953031266858796131932539434368615791376634969983886872316124953029312252173 [19, 29, 41, 17, 131, 67, 461, 3617, 163, 311, 79, 53, 2081, 139, 11927, 1801, 89, 128717, 631, 167, 7817, 100361, 53881, 233, 23, 149, 227, 12037, 109]) else (if key < 119 then chooseDivisor n 417753049914248071668772515417137265369383742705957033091274237367791 [43, 181, 19, 61, 31, 163, 59, 37, 271, 337, 1097, 4463, 71, 29, 4591, 11351, 73, 14723, 45587, 1873, 857, 89, 17, 997, 23, 167, 192043] else chooseDivisor n 2750172415773615724751103386704008210312180111080831515654051003271 [47, 17, 23, 79, 73, 29, 1283, 7457, 2503, 743, 19, 21503, 53, 6373, 12619, 103, 9851, 43, 37, 4093, 269, 727, 41, 43789, 211, 59]))) else (if key < 124 then (if key < 122 then (if key < 121 then chooseDivisor n 1246226515125937190026120537900747501825565472079428854095324039104632699665507 [19, 17, 43, 37, 59, 109, 191, 11909, 61, 2593, 1237, 173, 101, 1723, 197, 29, 47, 61007, 29023, 81953, 83, 6883, 193373, 4909, 1051, 131, 3931, 107, 23] else chooseDivisor n 13346283038647882175443356853330422677279973471856731401 [19, 17, 269, 59, 43, 1619, 89, 79, 197, 387263, 37, 971, 47, 29, 41, 479, 10069, 83, 443, 1427, 342197, 401]) else (if key < 123 then chooseDivisor n 3446069814385484732895874964880024310927 [29, 19, 41, 139, 71, 17, 283, 239, 113, 1429, 107, 37, 599, 40177, 23, 43, 211, 53, 79] else chooseDivisor n 975535352961646575853166023397644092897816598763312605715101 [19, 29, 11681, 79, 17, 163, 113, 191, 11491, 14327, 97, 1187, 37, 136973, 41, 35419, 1171, 239, 71, 31, 1213, 1277, 241])) else (if key < 126 then (if key < 125 then chooseDivisor n 127813289096627574829409487849103044388527488934191208044971 [17, 23, 31, 421, 19, 29, 67, 3739, 3359, 281, 613, 52757, 523, 919, 4657, 59, 659, 769, 541, 2161, 103651, 733] else chooseDivisor n 15968610511955395102406261439256634188335024112167767937243274799658467 [29, 31, 41, 17, 83, 19, 163, 487, 137, 181, 79, 59, 47, 27791, 223, 3877, 6761, 71, 75511, 3361, 13841, 1289, 43, 271, 1571, 61, 313, 2053]) else (if key < 127 then chooseDivisor n 140661241571008439359189767150942145755801537197413 [61, 19, 47, 17, 41, 109, 97, 101, 6803, 73, 463, 149, 1877, 79, 89, 71, 31, 83777, 38299, 1259, 863] else chooseDivisor n 830845699113746048096319629011051408483271571026266941269 [31, 17, 67, 137, 41, 53, 1009, 37, 9013, 7207, 4871, 359, 23, 1129, 14983, 61, 263, 19, 227, 277, 1217, 491, 47, 89]))))

private def bucket128 (n key : ℕ) : ℕ :=
  (if key < 136 then (if key < 132 then (if key < 130 then (if key < 129 then chooseDivisor n 41165013782517432294825355604459642654554308492910361562795968219 [17, 37, 257, 229, 19, 71, 127, 79, 281, 101, 2617, 239, 41, 241, 25747, 20269, 89, 16481, 2741, 3023, 421, 548423, 641, 499] else chooseDivisor n 38161538451675693458883452130840361635149536613 [17, 19, 23, 31, 157, 401, 353, 2909, 53, 101, 131, 173, 43, 26111, 431, 72421, 271, 36469, 61]) else (if key < 131 then chooseDivisor n 172806655429022566857244099043657727283344709474057216577869751633 [19, 17, 103, 619, 29, 127, 163, 577, 67, 1381, 181, 43, 41221, 251, 15017, 141649, 1317493, 169501, 838837, 8159477] else chooseDivisor n 13243769929771362579256221495674717785425243196721 [19, 23, 41, 67, 37, 29, 2131, 571, 1549, 12049, 761, 421, 1429, 73, 1847, 17, 5153, 43, 107, 587, 31])) else (if key < 134 then (if key < 133 then chooseDivisor n 153137633740663276285907590176558098384763749234721242941 [17, 19, 23, 29, 41, 107, 1453, 1747, 887, 37, 227, 2647, 1231, 18353, 43, 337, 45757, 53, 5923, 2801, 7927, 31] else chooseDivisor n 15249679485830554717230957385834214212953836631428450767933 [23, 31, 29, 19, 337, 89, 67, 59, 653, 47, 43, 29387, 167, 499, 151, 41, 17, 37, 296921, 2999, 457, 233, 113, 2427961]) else (if key < 135 then chooseDivisor n 17092065552836486897170048074939269537847846870594481949148142039500188336250853 [17, 43, 37, 19, 139, 61, 181, 83, 107, 29, 2371, 157, 33391, 241, 167, 421, 757, 210923, 191, 28387, 40763, 4363, 131, 257, 23, 41, 88937, 71, 12944389] else chooseDivisor n 365456128624468481710974685573987993510278118847342027221 [19, 23, 131, 103, 1193, 53, 821, 1069, 17, 29, 8081, 3079, 43, 13997, 110183, 107, 59, 199931, 157951, 71, 97]))) else (if key < 140 then (if key < 138 then (if key < 137 then chooseDivisor n 619223682807124504462893048442905867654172220199593092092839183 [31, 17, 73, 89, 19, 53, 149, 373, 30449, 11213, 43, 19009, 83, 503, 1283, 4217, 59, 26731, 9439, 359, 109, 37, 2378399] else chooseDivisor n 859552829764972566574476540896736675734837617126163 [31, 103, 157, 2273, 47, 61, 1979, 19, 1087, 83, 239, 29, 389, 59, 593, 463, 1873, 107, 229, 98963, 23, 17]) else (if key < 139 then chooseDivisor n 4388429457837789561018298207332532166247210649186055362148294865493303 [239, 61, 23, 809, 3851, 71, 257, 191, 3257, 9007, 7823, 97, 127, 181, 47497, 2557, 79, 1747, 19, 895861, 31, 157, 16795291, 101] else chooseDivisor n 2419975517116107135787105690929229738065266715588337087 [17, 23, 37, 29, 53, 41, 89, 83, 79, 263, 109, 347, 271, 139, 19, 38791, 967, 569, 59, 26993, 5297, 233, 157, 97])) else (if key < 142 then (if key < 141 then chooseDivisor n 262570013092877728551014999330424021705889 [29, 47, 109, 31, 17, 71, 743, 37, 1031, 101, 53, 563, 19, 349, 43, 175891, 186877, 59] else chooseDivisor n 9882579009216794094208273798492386765689600976402517742454623 [19, 523, 151, 29, 41, 1847, 5981, 34039, 6091, 37, 727, 709, 9677, 23, 5557, 122131, 109, 331691, 1759, 43, 307]) else (if key < 143 then chooseDivisor n 72845934911420205614113163902113612002871989087060756736725262273004801 [17, 67, 19, 37, 239, 1103, 3049, 1223, 47, 193, 491, 277, 29, 79, 317, 389, 43481, 23, 42197, 61, 241, 53, 59, 94063, 167, 113, 191, 41, 229, 43] else chooseDivisor n 13445413028616392485812328870708878504524648399365904079439 [31, 23, 61, 59, 467, 41, 19, 73, 643, 373, 107, 1951, 1949, 43, 859, 7529, 2521, 53, 223, 83, 67, 3559, 12619, 977]))))

private def bucket144 (n key : ℕ) : ℕ :=
  (if key < 152 then (if key < 148 then (if key < 146 then (if key < 145 then chooseDivisor n 133575036840926206634176199550078417548347526054787774414275602684949111 [37, 19, 59, 47, 113, 211, 23, 89, 3137, 17, 71, 419, 173, 251, 653, 97, 151, 6229, 259631, 278623, 311, 29, 39241, 241, 5837543, 9497] else chooseDivisor n 37323159619234972973977631189207123200752434541713550123564536059 [17, 433, 1481, 443, 2137, 271, 487, 9967, 61, 293, 149, 317, 2749, 71, 47, 137, 97, 23, 29, 115637, 229, 37, 43, 442781, 19, 113]) else (if key < 147 then chooseDivisor n 2465091478589434089002196740261093 [29, 61, 43, 107, 71, 647, 19, 367, 223, 67, 277, 1187, 17, 41, 461, 599] else chooseDivisor n 55988706394944999066432230939887353138018711255951768144937 [23, 31, 19, 79, 193, 29, 37, 1303, 337, 311, 17, 12671, 47, 130369, 151, 137, 30559, 36973, 1097, 139, 1699, 59, 3923])) else (if key < 150 then (if key < 149 then chooseDivisor n 29221558842748392565996103748163755318429287322094820066758098366053 [19, 17, 1667, 29, 15581, 101, 1153, 71, 683, 2767, 233, 947, 367, 1301, 33151, 179, 41, 191, 3181, 3571, 109, 53, 89, 1051, 31, 37, 223] else chooseDivisor n 1098640027816459711109921385192502296129744508002976556623 [17, 19, 23, 29, 43, 47, 149, 503, 89, 839, 37, 541, 41, 825389, 1087, 202231, 167, 91433, 163, 31, 205463, 191]) else (if key < 151 then chooseDivisor n 2885318007348091669478445530443434269180453704647220016933493882454845317 [19, 43, 53, 17, 23, 263, 233, 349, 47, 2063, 6691, 37, 1237, 1657, 271, 90373, 5623, 431, 5303, 1283, 2593, 97, 449, 151, 839, 83, 739, 457] else chooseDivisor n 11507356559148484944660962604927831282990545202233033205409357 [79, 17, 29, 101, 37, 19, 619, 61, 1453, 1277, 283, 137, 43661, 191, 109, 107, 23, 4229, 1699, 1051819, 349, 71, 1031, 3547]))) else (if key < 156 then (if key < 154 then (if key < 153 then chooseDivisor n 582281717149814224577231575540256208931957941135570451 [19, 17, 31, 101, 2699, 97, 89, 109, 29, 23, 37, 139, 1259, 569, 30949, 103, 71, 2131, 997, 7949, 1847, 73, 179] else chooseDivisor n 2585343408150567911877505425644427427214741558338387 [19, 71, 17, 163, 23, 1873, 61, 887, 6133, 3547, 7283, 337, 31, 197, 347, 59, 107, 269, 25301, 911, 67]) else (if key < 155 then chooseDivisor n 38012040957596765198276082948076216004047 [19, 29, 79, 101, 31, 53, 131, 2017, 139, 17, 233, 47, 773, 97, 71, 59, 67, 127, 37, 43, 181] else chooseDivisor n 11709133274263156558689576461776152097020145846774861242618023727311208730481 [19, 37, 17, 79, 151, 1663, 59, 313, 15377, 14897, 659, 73, 41669, 8963, 409, 6871, 67, 11827, 1087, 17191, 139, 41, 1153, 1021, 1223, 149, 241, 53])) else (if key < 158 then (if key < 157 then chooseDivisor n 57257038837730647264079337860915443187434948145768144400176396324579 [19, 17, 23, 139, 877, 1483, 2309, 137, 101, 1009, 135617, 53, 241, 128431, 43, 454721, 449, 947, 157, 107, 61, 24841, 41, 23623, 29] else chooseDivisor n 24353823421897546052825515360607884891101389731 [59, 29, 19, 23, 31, 103, 647, 73, 131, 71, 12143, 457, 17, 157, 263, 631, 41, 53, 269, 61, 264949]) else (if key < 159 then chooseDivisor n 171550692887618837606681064533298340829852406174978447445382563100609 [31, 17, 23, 317, 3449, 43, 73, 211, 107, 19, 2699, 2113, 67, 59, 37, 75997, 8389, 74297, 53, 41, 2153, 29, 163, 1567, 3558739, 1973] else chooseDivisor n 128867430238548875150716709203720724234536609607160810319 [17, 113, 37, 389, 317, 41, 31, 1693, 61, 131, 139, 1637, 2927, 1231, 1093, 55793, 19, 2543, 283, 461, 2713127]))))

private def bucket160 (n key : ℕ) : ℕ :=
  (if key < 168 then (if key < 164 then (if key < 162 then (if key < 161 then chooseDivisor n 4365258021878306974017845628756701481446262297699195768048342691010119297159804986052511659 [43, 73, 19, 23, 17, 389, 61, 29, 67, 1171, 3467, 359, 563, 1979, 69941, 9431, 113, 2111, 191, 37, 31, 17851, 79, 163, 97, 193, 71, 8641, 109, 89, 59, 2207, 25111, 6701, 307, 421] else chooseDivisor n 66110868844123202589597385866363669384933064160314446499615137064938163109 [23, 19, 223, 17, 37, 1061, 103, 3209, 863, 271, 16631, 50423, 39103, 163, 557, 29, 41, 401, 31817, 1847, 229153, 6991, 260207, 378179]) else (if key < 163 then chooseDivisor n 3113322781216496844282239837167402095569291688114373100166064957021 [17, 29, 59, 73, 19, 211, 743, 37, 457, 71, 233, 1039, 4733, 83, 1747, 169639, 41, 46645769, 409, 1061, 19081, 353, 10889, 239] else chooseDivisor n 1713522427602178866821628655902634853744934163113355643171 [41, 19, 227, 53, 2687, 131, 137, 2053, 83, 73, 307, 7247, 1567, 709, 1039, 43, 277, 67, 31, 239, 150439, 23, 5801])) else (if key < 166 then (if key < 165 then chooseDivisor n 66718092731997333787542880914802462460174088427 [19, 71, 41, 31, 17, 29, 37, 1051, 349, 13469, 4957, 425681, 619, 101, 43, 83, 337, 23, 179, 661] else chooseDivisor n 170780030262151107442211387102131722197184874225427 [17, 31, 181, 19, 2099, 6653, 67, 12671, 37, 4483, 47, 769, 593, 5479, 131, 23, 59, 349, 28229, 233]) else (if key < 167 then chooseDivisor n 1023254995602605295917876806077245817377095942695601391771803 [79, 17, 89, 31, 383, 683, 1571, 41, 5351, 353, 173, 2269, 3911, 49939, 23, 103, 19, 7699, 3371, 1201, 109159, 739] else chooseDivisor n 159550658579684558914017994438962299676384810009263 [17, 37, 89, 19, 163, 23, 293, 127, 311, 577, 139, 853, 8941, 103, 193, 67, 31139, 701, 31, 58613, 107]))) else (if key < 172 then (if key < 170 then (if key < 169 then chooseDivisor n 1383174039969412258274824305480826082028723676365321141995012036963 [41, 23, 101, 107, 6421, 103, 19, 83, 137, 37, 7561, 29, 31, 79847, 179, 17, 449, 104831, 239, 127, 1511, 935819, 631151, 167, 73] else chooseDivisor n 505359000959436259112610359423818663668972959352181463565441347 [71, 23, 89, 59, 17, 1511, 41, 53, 1013, 1019, 6043, 107, 563, 103, 571, 47, 31, 443, 7219, 823, 29, 19, 113777, 193, 2389, 431]) else (if key < 171 then chooseDivisor n 507958917520697778575434119208863365084618298291147725542241020713244151610685583879917 [17, 31, 23, 41, 1583, 941, 359, 19, 383, 2113, 37, 4691, 13679, 4729, 389, 53, 5531, 73, 937, 431, 1249, 908603, 4219, 8719, 25644401, 47, 3083, 2383, 151, 59] else chooseDivisor n 1927504875497645077730711930461607063198533809591165771541 [19, 41, 73, 163, 109, 457, 97, 313, 4283, 23339, 23, 47, 29251, 71, 17489, 677, 588509, 229, 1319, 291103])) else (if key < 174 then (if key < 173 then chooseDivisor n 26829307278132362749912123327828212771075240510069522087069267132017 [31, 41, 23, 17, 47, 167, 19, 37, 103, 181, 14447, 1217, 487, 151, 6163, 29, 86599, 9227, 107, 71, 349, 83, 1069, 53, 455219, 500777] else chooseDivisor n 15767713387427546130696732417233027437946323 [23, 29, 113, 19, 17, 53, 61, 191, 719, 163, 83591, 43, 823, 241, 7019, 31, 1407151, 41]) else (if key < 175 then chooseDivisor n 5057097742106686007878842056436616787375262517 [19, 109, 71, 79, 2843, 113, 4409, 1451, 17, 53, 3761, 41, 2027, 337, 569, 1151, 2339, 31, 47] else chooseDivisor n 11619059538615893423969836730500281617333378209836107 [29, 17, 41, 37, 1163, 1283, 47, 271, 19, 883, 15601, 43, 971, 479, 149, 841457, 1811, 211, 23, 141719]))))

private def bucket176 (n key : ℕ) : ℕ :=
  (if key < 184 then (if key < 180 then (if key < 178 then (if key < 177 then chooseDivisor n 2420152961242615996140553249756811872387390637908310071 [23, 19, 17, 89, 43, 131, 1013, 229, 7583, 389, 47, 309037, 1171, 281, 1259, 443, 29, 21943, 127, 109, 1093, 37] else chooseDivisor n 104724892236630346337485860513520380794058255307403 [23, 103, 131, 211, 17, 479, 241, 16253, 1321, 71, 3691, 53, 29, 14009, 421, 37, 193, 181, 12362041]) else (if key < 179 then chooseDivisor n 32423036969681023167320981908628046170300329867215749 [83, 29, 31, 101, 127, 19, 17, 23, 113, 1453, 1181, 16763, 12043, 67, 313, 193, 191, 37, 521, 2145713, 3643] else chooseDivisor n 213164659189904276103354655968427846884381986381467830402866033238281 [17, 19, 31, 911, 6581, 4723, 313, 3307, 2099, 317, 3169, 38303, 211, 59, 227, 223, 283, 43, 99371, 977, 361223, 10889, 37, 83])) else (if key < 182 then (if key < 181 then chooseDivisor n 12730080830596934906237654683525023955951379 [19, 17, 227, 23, 199, 557, 6199, 157, 15619, 6113, 23629, 3517, 53, 211, 25439, 31] else chooseDivisor n 5263673118079731614249816131368279321731618375647931073093012524863 [29, 223, 23, 131, 251, 59, 2617, 1091, 41, 137, 79, 293, 20939, 43, 367, 163, 311, 2879, 19, 97, 4723, 6551, 101111, 401, 440717]) else (if key < 183 then chooseDivisor n 375113619471500320684828048871312076724349386469814093134356999278167263 [19, 47, 23, 17, 67, 59, 53, 167, 109, 1789, 6833, 479, 229, 1297, 997, 41, 29, 42793, 2683, 31, 809, 90437, 768983, 101, 2311333, 37, 79] else chooseDivisor n 77723447008423659267077013454457576746274919141428833886516631321143964677 [17, 61, 71, 29, 67, 83, 257, 53, 397, 109, 2729, 23, 14447, 1609, 4801, 103, 19, 89, 1103, 3881, 149, 59, 101, 77191, 827, 9629, 1787, 401, 5437]))) else (if key < 188 then (if key < 186 then (if key < 185 then chooseDivisor n 55988485895908769326620713898767878166351868531184268623 [19, 17, 41, 379, 31, 467, 107, 7417, 61, 23, 547, 173, 157, 5683, 29, 67, 409, 4129, 23581, 1039, 89, 4793, 239] else chooseDivisor n 3301095868099455233008083698573974083945503712851768152751 [23, 53, 181, 383, 1213, 2239, 79, 179, 151, 29, 743, 41, 107, 809, 2383, 43, 233, 17, 67, 103, 1597, 21841, 211, 4273]) else (if key < 187 then chooseDivisor n 95222706419041476619512073277799150354926362128107393918604457 [23, 31, 109, 43, 131, 19, 79, 157, 1279, 59, 29, 17, 41651, 1913, 25999, 20963, 619, 71, 271177, 149, 1699, 1367, 83, 1669] else chooseDivisor n 20159684200314836880323359106100292796861 [41, 19, 163, 17, 53, 29, 223, 107, 23, 283, 1650137, 29033, 4969, 431, 97, 3931])) else (if key < 190 then (if key < 189 then chooseDivisor n 524982149915414004587641441221149770745527672499718081536489 [17, 29, 53, 149, 173, 719, 293, 587, 37, 41, 3067, 101, 79, 9371, 769, 3433, 31, 6581, 787, 227, 1337057, 140837] else chooseDivisor n 90610349761950081422121880453726706780698015587479930021844147283 [23, 17, 79, 53, 19, 317, 29, 173, 4271, 41, 197, 443, 107, 2017, 2843, 3257, 47, 1489, 83, 43, 27409, 347, 27617, 163, 139, 157, 257]) else (if key < 191 then chooseDivisor n 256760253208014552476990945087465293213079039710406041375391 [47, 17, 41, 61, 19, 23, 113, 349, 3793, 3863, 239, 449, 101, 643, 6761, 787, 4273, 191, 43, 8293, 547, 3673, 757, 31] else chooseDivisor n 7469064871605726598327195276099043337488483205565553 [23, 31, 29, 461, 541, 47, 107, 3457, 193, 2753, 11071, 41, 68699, 59, 103, 17, 12457, 2767, 7393, 191]))))

private def bucket192 (n key : ℕ) : ℕ :=
  (if key < 200 then (if key < 196 then (if key < 194 then (if key < 193 then chooseDivisor n 14219464833641688973002191116118057999070492196866979 [17, 71, 19, 31, 47, 211, 761, 139, 103, 311, 839, 2683, 37, 73, 101, 113, 79, 131, 3727, 307, 541, 379, 3533] else chooseDivisor n 467091755899577668537547587569942705218141484389716147777217628853 [19, 17, 29, 47, 23, 41, 173, 53, 59, 419, 397, 61, 73, 43, 7283, 4813, 167, 37, 5059, 67, 139, 14983, 211, 269, 35251, 1117, 191089]) else (if key < 195 then chooseDivisor n 25954482633149720339392007753897264572457344998413 [17, 19, 127, 593, 83, 181, 31, 1201, 769, 4861, 103, 109, 37, 1327, 77153, 157, 389, 41, 29, 149, 1109] else chooseDivisor n 1155058857830907231606911728192372090664014040757892137471326519 [17, 79, 23, 19, 211, 89, 277, 199, 353, 223, 113, 50599, 347, 101, 2239, 2381, 41, 167, 5333, 467, 1163, 853, 122041, 47, 233])) else (if key < 198 then (if key < 197 then chooseDivisor n 366624421474469968614199771670291120950479931389690251 [23, 107, 29, 43, 61, 137, 101, 269, 241, 233, 3067, 15619, 251, 89, 239, 6121, 638933, 47, 1223, 162973] else chooseDivisor n 1365188723824580451389871081692843091201619 [37, 139, 467, 173, 19, 907, 241, 47, 89, 79, 43, 2927, 17, 761, 373, 757, 23, 31, 109, 67]) else (if key < 199 then chooseDivisor n 2251565647097646474368698055406891859699002671625131023767533421337 [859, 23, 19, 29, 61, 853, 2267, 127, 223, 1493, 71, 113, 1951, 7457, 14633, 47, 149, 4987, 463, 83, 89, 211, 1217, 331, 23677, 101] else chooseDivisor n 13994057635140267704452529445562255813577640653073598991 [17, 23, 19, 101, 31, 43, 83, 47, 37, 229, 14591, 6301, 269, 61, 181, 41, 1559, 5639, 89, 2551, 317, 433, 29, 4759]))) else (if key < 204 then (if key < 202 then (if key < 201 then chooseDivisor n 736877416487144860288155017425884445934057527844979935564278097 [17, 23, 43, 89, 67, 29, 349, 293, 3067, 317, 151, 3719, 61, 401, 47, 19, 1409, 2267, 3209, 5981, 181, 59, 155777, 2037757] else chooseDivisor n 79905752181723917377771401360882128357 [17, 83, 23, 307, 19, 79, 43, 1297, 191, 431, 113, 61, 47, 131, 137, 41, 4882061]) else (if key < 203 then chooseDivisor n 2218559471377324077114652734495618606834629080037438601307399 [31, 59, 29, 17, 47, 19, 43, 137, 127, 67, 317, 1723, 4729, 103, 863, 23, 53, 577, 3041, 101, 61, 139, 41, 349, 89, 19801, 71, 73] else chooseDivisor n 10185064755834135712900954178347310331369741938361726399409294938973 [211, 17, 71, 31, 227, 23, 3701, 53, 97, 41, 19, 3967, 1129, 47, 36187, 20107, 139, 283, 503, 103, 217859, 277, 167, 59, 3097223, 29])) else (if key < 206 then (if key < 205 then chooseDivisor n 156500482315068573811084039867189694665765027163 [17, 23, 43, 67, 953, 1523, 401, 3931, 3323, 127, 54377, 653, 53, 19, 2029, 135571, 14629] else chooseDivisor n 12378016282092522181163696788114754334198072775543340767567 [23, 31, 19, 29, 383, 109, 271, 14639, 6079, 17, 251, 3079, 223, 1499, 33479, 79, 41, 571, 71, 401, 29567, 136711]) else (if key < 207 then chooseDivisor n 4998270836289325093214805138999010606999 [53, 19, 89, 17, 43, 929, 103, 23, 1283, 31, 263, 4877, 101, 73, 229, 5581, 37, 1949] else chooseDivisor n 890740016287897075685770930674150399917649636551 [23, 17, 19, 29, 113, 61, 67, 1069, 73, 239, 503, 761, 71, 68521, 2347, 79, 1429, 148727, 31, 211]))))

private def bucket208 (n key : ℕ) : ℕ :=
  (if key < 216 then (if key < 212 then (if key < 210 then (if key < 209 then chooseDivisor n 145359778226140528881894707525742374422659573201502129591666299613264733 [19, 37, 89, 31, 29, 67, 79, 61, 23, 523, 71, 3673, 149, 739, 131, 17, 5987, 1103, 47, 229, 13009, 631, 179, 203569, 3137, 83, 107, 223, 78779] else chooseDivisor n 91052994556317779882665042726517594024426128751932067841272697809427029 [17, 41, 173, 389, 19, 193, 1201, 857, 1987, 919, 73, 103, 113, 79, 37, 4919, 27241, 28597, 1356877, 6229, 23, 58173937, 2617067]) else (if key < 211 then chooseDivisor n 30859682765337520426887692620167158668080074147304566707711634362001 [19, 37, 83, 23, 59, 29, 47, 89, 1879, 1951, 6131, 107, 977, 8923, 79, 5449, 1361, 5867, 41, 8353, 479, 31, 97, 113, 771289, 17, 61] else chooseDivisor n 77366807728464105541472997638845501832964577151 [17, 29, 61, 331, 241, 23, 307, 19, 31, 41, 283, 1405361, 1801, 73, 33809, 37, 1699, 1701881])) else (if key < 214 then (if key < 213 then chooseDivisor n 246209237500721240099832874138662847401127552875702928787571343029036965131408897 [31, 29, 59, 71, 643, 17, 41, 401, 419, 179, 19, 10691, 127, 1548761, 53, 37, 23, 977, 647, 109, 47, 38047, 2609, 19427, 971, 6857, 67923881, 3797, 251] else chooseDivisor n 8435693937649230145953779532417442367119056240968947 [17, 37, 47, 23, 53, 29, 19, 41, 137, 271, 109, 821, 541, 31, 431, 79, 193, 113, 3371, 613, 199, 73, 61, 163, 839]) else (if key < 215 then chooseDivisor n 485564827333177711846430018387394590592573915428142327224185581227959 [19, 787, 43, 797, 47, 179, 6607, 17, 2333, 107, 113, 271, 101, 1879, 317, 2963, 1019, 683, 37, 6373, 19961, 1163, 127, 3792731, 401] else chooseDivisor n 1515026145319128388030337873071655933126296740711474025109801 [19, 17, 47, 101, 43, 4943, 173, 193, 61717, 9613, 36643, 83, 145007, 12037, 31, 281, 269, 73, 127, 90679, 22441]))) else (if key < 220 then (if key < 218 then (if key < 217 then chooseDivisor n 1441640946120503926525563056803744099475130170630713313628662136509441 [17, 43, 41, 23, 29, 47, 19, 977, 739, 113, 37, 67, 5527, 229, 419, 733, 283, 431, 337, 82219, 73, 569, 344653, 367, 89, 31, 71, 295313] else chooseDivisor n 3197021442402669128569853065233231052572416572905104080429 [19, 17, 23, 139, 53, 167, 113, 157, 2297, 5407, 29, 11549, 41299, 43, 47, 67, 4651, 50740717, 659, 3067, 1777]) else (if key < 219 then chooseDivisor n 2227886963547305977950614928432323941435873349189 [19, 17, 41, 29, 89, 653, 61, 1097, 107, 24821, 4519, 3067, 271, 4292027, 67, 109, 4770643] else chooseDivisor n 2951785257304471804470549858547016788813060339635029844836831338903718016320556871 [41, 47, 997, 53, 149, 67, 9433, 83, 269, 563, 89, 241, 1811, 1217, 1361, 29, 617, 303469, 15101, 16451, 751, 1427, 103, 307, 44711, 683, 37, 61, 120811])) else (if key < 222 then (if key < 221 then chooseDivisor n 72090585781819314680710023673953295769863128784938366713070037 [23, 19, 67, 43, 17, 769, 2239, 2137, 97, 1291, 29, 5197, 421, 31, 631, 359, 647, 79, 1553, 1447, 13003, 617, 59, 301753] else chooseDivisor n 564097311165415215945647053645812865188785142577 [191, 17, 349, 19, 61, 53, 83, 3361, 79, 43, 67, 59, 34883, 41, 317, 7333, 47161, 167, 82619]) else (if key < 223 then chooseDivisor n 556762764081710042842268193417315425939137739331449947 [23, 17, 19, 1607, 2089, 67, 1523, 223, 179, 139, 431, 53, 97, 61, 31, 29, 7027, 79, 137, 839, 41, 131, 157, 37, 163] else chooseDivisor n 1471380860380975718007979513043643640403514065351731803513481 [17, 41, 199, 127, 809, 461, 239, 23, 229, 41539, 19, 83477, 3673, 6229, 137, 61, 37, 251, 24203, 6311, 1867, 5333]))))

private def bucket224 (n key : ℕ) : ℕ :=
  (if key < 232 then (if key < 228 then (if key < 226 then (if key < 225 then chooseDivisor n 5160873502992672942639453121043202487343951112482925271386947 [17, 23, 29, 139, 97, 41, 3491, 181, 3907, 22441, 40759, 47, 71, 1020157, 2141, 2099, 997, 2459, 37, 641, 409897] else chooseDivisor n 14288053758033380279816364784423964663804980336442711068423 [37, 19, 17, 239, 373, 23, 643, 2617, 1051, 179, 31, 331, 7369, 61, 2333, 263, 83, 50053, 151, 29, 89237, 4133, 97]) else (if key < 227 then chooseDivisor n 357527519860823924380242702430417614059173343090567476927100085439787 [17, 43, 61, 41, 113, 13147, 461, 149, 293, 19, 131, 1019, 2659, 18671, 1453, 809, 23, 47387, 73, 1523, 113089, 1609, 31, 37, 557, 3137] else chooseDivisor n 58491390314015294547291481941080043045836322825843044685719 [97, 23, 17, 31, 167, 179, 3389, 151, 29, 89, 43, 9343, 26597, 19, 81971, 421, 171923, 64901, 2207017, 67, 109])) else (if key < 230 then (if key < 229 then chooseDivisor n 859891181142883425749164492098133287593189137231867609595623135614889223681384128477998049 [29, 23, 241, 2543, 523, 863, 2129, 293, 54979, 419, 41, 151, 16417, 449, 54941, 6247, 139, 283, 107, 47, 1429, 346873, 43, 353, 490559, 71699, 79, 1787, 191, 14669] else chooseDivisor n 428396025983980412105308447886985915905432334389160948105951788279123 [17, 43, 23, 79, 19, 29, 37, 431, 101, 59, 1483, 31, 907, 761, 71, 457, 151, 283, 73, 47, 20341, 3235409, 229, 97, 67, 89393, 41243, 113]) else (if key < 231 then chooseDivisor n 1659005802030881469093845598714632900561135468232744324501360978473657 [37, 71, 41, 19, 457, 53, 17, 73, 1129, 89, 151, 433, 16657, 199, 241, 113, 547, 179, 1171, 8117, 99721, 281, 1549, 1217, 398213, 23, 101] else chooseDivisor n 50140903077757077339489251614630437486056178998868034571 [17, 47, 19, 31, 701, 1381, 2399, 71, 73, 223, 113, 10289, 101, 257, 991, 1097, 37, 6379, 2861, 88261, 53, 383]))) else (if key < 236 then (if key < 234 then (if key < 233 then chooseDivisor n 1186228834778506240742932204393836309562389356566771014548376737 [379, 41, 71, 17, 67, 31, 23, 19, 443, 599, 47, 1103, 1123, 1031, 181, 97, 32261, 29, 88993, 37, 269, 1553, 4363, 338777, 131] else chooseDivisor n 107544640647027682759311103382470423638772007 [29, 31, 23, 43, 67, 71, 17, 19, 37, 5849, 467, 83, 41, 101, 577, 59, 127, 181, 9901, 797, 367]) else (if key < 235 then chooseDivisor n 49796573874955643086974252657184126604087059 [17, 23, 19, 41, 67, 59, 47, 1627, 31, 587, 37, 709, 373, 79, 337, 9689, 632447, 433, 43] else chooseDivisor n 12239244132663880777270332850721855103826725289241394327911331571 [23, 31, 17, 37, 1061, 43, 61, 41, 2459, 571, 1171, 113, 29, 593, 19571, 761, 101, 139, 340657, 127, 953, 79, 125743, 53, 16493])) else (if key < 238 then (if key < 237 then chooseDivisor n 3587805927609733006732386365015989442434958325586259681 [19, 29, 17, 47, 23, 37, 19717, 61, 39371, 29311, 6709, 241, 59, 293, 181, 6121, 43, 113, 3671, 97, 131, 983] else chooseDivisor n 555520250232412981690962608296808444505016904054226550854130753921440994333860714664411708249 [19, 41, 31, 23, 29, 179, 191, 1103, 109, 97, 2063, 1301, 131, 1009, 53, 14557, 110567, 43, 83, 4421, 227, 8009, 9349, 4937, 2777, 73, 557, 251, 613, 59, 337, 20981, 71, 30181, 139]) else (if key < 239 then chooseDivisor n 65595696030277155965034025778059531273557266770503880145954609 [19, 193, 17, 53, 149, 137, 36691, 277, 73, 23, 251, 83, 4457, 2203, 41, 1597, 3629123, 8039, 113, 29, 331, 31, 59, 73523] else chooseDivisor n 334151874402061821795916172290662814320663221207928893796883276769909710549997548319 [17, 19, 43, 107, 23, 439, 41, 421, 157, 73, 31, 9323, 283, 883, 11783, 1277, 37, 29, 1033, 2549, 2729, 865231, 1018411, 4633021, 479, 317, 642701, 33721]))))

private def bucket240 (n key : ℕ) : ℕ :=
  (if key < 248 then (if key < 244 then (if key < 242 then (if key < 241 then chooseDivisor n 23647057314439715562805378537330039354876568165670589 [17, 23, 59, 41, 1049, 19753, 2689, 107, 2887, 109, 5189, 61843, 19, 79, 643, 311, 593, 71, 523, 103, 61] else chooseDivisor n 19380085264496151094929630153523053912187478924759982111193150380884191 [19, 43, 41, 617, 109, 3001, 61, 3343, 59011, 173, 229, 23, 89, 59663, 349, 71293, 647891, 1579, 17, 28961, 233, 31, 103, 293, 67, 269]) else (if key < 243 then chooseDivisor n 37820571379152623048366647302249006313085789669641 [17, 109, 19, 53, 103, 23, 83, 5471, 367, 313, 131, 97, 43, 31, 227869, 37, 449, 10937, 479, 149, 29, 113] else chooseDivisor n 939825658554777329855336280541668798084362508832929217916803 [19, 131, 67, 29, 73, 103, 41, 127, 17, 3881, 31, 7541, 97, 23081, 89, 23531, 98893, 8081, 179, 53, 8117, 683, 23, 71])) else (if key < 246 then (if key < 245 then chooseDivisor n 253909709332168658073061111009014874736130850985164031 [17, 19, 23, 29, 67, 9227, 71, 109, 20297, 2243, 349, 74353, 37, 43, 8581, 1201, 62047, 199, 25121, 41] else chooseDivisor n 109152667028675800574969150186573402520866958713978361163880416027333157406241352788609615160016433411 [23, 19, 47, 181, 29, 3583, 349, 89, 109, 43, 26683, 12239, 263, 97, 173, 419, 34963, 221209, 11681, 1451, 293, 81869, 406037, 137, 37, 18719, 2209853, 3109, 479951, 221891, 359, 101]) else (if key < 247 then chooseDivisor n 9585889569987324126867009876365732216936994304092393024044502252752179 [17, 59, 19, 71, 89, 61, 37, 2017, 41, 193, 53, 10259, 613, 10159, 14071, 103, 8329, 55331, 4019, 223, 28052377, 23, 2447, 457, 1511] else chooseDivisor n 6476986840339196319568079403407985051147905310101057455389257 [29, 47, 17, 19, 487, 719, 773, 109, 7949, 137, 79, 31, 191, 43, 13799, 643, 43133, 10181, 1091, 28603, 571, 53, 23, 269]))) else (if key < 252 then (if key < 250 then (if key < 249 then chooseDivisor n 66201179706062236827657237459442460481125565969232267473997777262435832361485392474389 [17, 47, 79, 61, 269, 139, 3319, 137, 9629, 1697, 6763, 10099, 619, 43, 199, 1669, 193, 739, 1283, 1129, 277, 2089, 2699, 2969, 41, 26561, 48121, 1439, 53, 19, 1409] else chooseDivisor n 10924548589334854510027388392207349183469539199710721858143 [17, 43, 23, 19, 83, 101, 569, 37, 137, 773, 491, 233, 1087, 5407, 23629, 283, 67, 149, 1523, 97, 31, 43973, 2851, 71]) else (if key < 251 then chooseDivisor n 6784824207974511635289227844132013886185787172474737 [29, 17, 19, 127, 523, 103, 311, 15161, 1619, 61, 18803, 333581, 337, 5749, 157, 263, 23, 1031, 197, 97] else chooseDivisor n 13491574098634127373162540406598287074404005211965276116644648666695278630867130805090569537 [29, 17, 61, 97, 107, 53, 31, 457, 367, 467, 20809, 7963, 487, 367357, 4201, 81071, 83, 131, 37, 195731, 32423, 3251, 19843, 71, 1483, 67, 19, 631, 173, 72251, 191071])) else (if key < 254 then (if key < 253 then chooseDivisor n 195298672262956120746965441200698461745277391134031254593342247 [19, 431, 23, 139, 197, 1823, 17909, 41, 37, 4861, 15809, 181, 211297, 53, 6101, 29921, 229, 17, 23279, 43, 853, 8089] else chooseDivisor n 10095940123793465073448034447811684534066195950858478617 [19, 17, 23, 61, 29, 83, 967, 751, 173, 59, 349, 199, 619, 41, 37, 14767, 31, 9883, 181, 27107, 47, 189199, 97]) else (if key < 255 then chooseDivisor n 63929424391164382132002663265698752255787159469060015753 [103, 17, 29, 53, 61, 2039, 19, 139, 23, 7589, 281, 223, 67, 6217, 31, 2797, 37, 109, 113, 20144549, 19940117] else chooseDivisor n 71639502943958192745328318640594797448262252087514030217256254472023 [31, 19, 17, 23, 43, 73, 487, 131, 3671, 109, 251, 409, 41, 12757, 139, 3923, 34031, 23827, 67, 34607, 9606301, 347, 21155681]))))

private def bucket256 (n key : ℕ) : ℕ :=
  (if key < 264 then (if key < 260 then (if key < 258 then (if key < 257 then chooseDivisor n 24871033993889862038017868849276032320385658690679416426600046189710604896160080527 [19, 29, 23, 71, 41, 313, 937, 2971, 4297, 151, 139, 43, 5927, 18049, 179833, 107, 28447, 683, 220861, 31, 383, 15131, 15053, 1843783, 223, 67, 137, 2213] else chooseDivisor n 3937917012023246165636535691824298254379 [23, 79, 83, 19, 29, 2551, 6389, 41, 131, 167, 4933, 67, 23053, 17, 233, 37, 2903]) else (if key < 259 then chooseDivisor n 217330299718842431982678782623457739920002395456291713669 [29, 257, 19, 17, 23, 173, 461, 1063, 83, 47, 337, 139, 31883, 443, 281, 467, 2351, 2887, 109, 41, 54493, 191, 433] else chooseDivisor n 75127629514802020511314117067339 [37, 19, 31, 17, 271, 47, 59, 23, 2141, 79, 1283873, 151, 53, 43, 157])) else (if key < 262 then (if key < 261 then chooseDivisor n 1972124740589573350973034085273246421638580884383168030438637 [19, 23, 17, 29, 823, 487, 1933, 45779, 4363, 122971, 547, 59, 2393, 719, 37, 67, 47, 71, 458449, 13553, 31, 5437] else chooseDivisor n 537741653152635860097772190207338937560083557431501 [41, 29, 17, 37, 229, 101, 419, 211, 23, 5879, 26497, 67, 163, 74887, 173, 1097, 45893, 149, 1039, 89]) else (if key < 263 then chooseDivisor n 1277392198711337415567268338995846537593 [17, 19, 23, 499, 331, 599, 7213, 43, 947, 151, 73, 53, 127, 37, 79, 71, 149, 2579] else chooseDivisor n 30488324288508983908736101822544881543587137952885491529293 [17, 19, 23, 71, 1663, 53, 503, 157, 127, 67, 3203, 191, 47, 1783, 7883, 673, 5807, 43, 109819, 41, 89, 31, 353, 113, 29]))) else (if key < 268 then (if key < 266 then (if key < 265 then chooseDivisor n 1709080805762728600218144749923222233651041041322184916820007391259410051480181 [23, 17, 97, 83, 691, 31, 73, 2161, 41, 1031, 613, 401, 53, 3623, 3631, 61, 9371, 877, 47, 5099, 43, 367, 9283, 59, 449, 71, 56671, 1049, 19, 317, 1871] else chooseDivisor n 29943376469226366824904933569269070246292401854636962935167183873087 [17, 61, 293, 59, 43, 10889, 53, 239, 10333, 29, 1753, 174169, 223, 149, 463, 33797, 19, 1789, 1482541, 47, 3259, 31, 103, 2699, 89]) else (if key < 267 then chooseDivisor n 178993848609243581980019512607937497020858125663415282717641554267 [47, 17, 31, 41, 103, 547, 1129, 149, 797, 367, 29, 23, 40993, 4789, 257, 43, 67, 2963, 21433, 39761, 127, 470161, 113, 61, 631] else chooseDivisor n 45054242319949961906826661564233848697874908204720521 [61, 17, 41, 89, 983, 47, 23, 211, 2341, 313, 43, 2137, 1873, 71, 59, 29, 257, 67, 31, 541, 19, 100483, 6287])) else (if key < 270 then (if key < 269 then chooseDivisor n 9691222304139946782991079977076478847896407 [17, 73, 53, 29, 1303, 37, 263, 109, 41, 83, 1367, 9791, 61, 59, 757, 94847, 312353] else chooseDivisor n 6309604228687837388355305588247459675672838643254894704623455847 [19, 47, 37, 17, 1217, 349, 107, 7477, 397, 23, 17989, 241, 937, 109, 40709, 29, 9007, 30389, 233, 20483, 163, 193, 168533]) else (if key < 271 then chooseDivisor n 221493567206793976306296539028810917009967573969109698321876649565063 [23, 19, 17, 37, 113, 499, 47, 67, 109, 11969, 71, 359, 21323, 389, 1753, 271, 257, 783023, 3067, 137, 34019, 1837867, 97, 67537] else chooseDivisor n 2684275604720331739012913032644271453498392990102314936597 [17, 107, 19, 71, 137, 3067, 29, 151, 43, 83, 47, 191, 349, 11597, 4231, 139, 89563, 79, 37, 887, 487, 367, 8167, 23]))))

private def bucket272 (n key : ℕ) : ℕ :=
  (if key < 280 then (if key < 276 then (if key < 274 then (if key < 273 then chooseDivisor n 609669787121675730528167731496006462351955685665013557068942507 [101, 167, 29, 43, 127, 41, 47, 31, 19, 157, 491, 17, 97, 367, 67, 3389, 55889, 719, 61, 174071, 877, 457, 201911, 503, 1093] else chooseDivisor n 18715990167919213292940170965970224530898871854634294115266339074493 [43, 31, 37, 251, 677, 593, 1021, 23, 6043, 211, 7577, 173, 331, 131, 277, 101, 53, 1279, 88867, 219647, 8951, 449, 2579, 79, 73]) else (if key < 275 then chooseDivisor n 535424511804966802317572126697404098146407084719026079562971 [17, 19, 29, 31, 149, 139, 3361, 23873, 67, 4463, 3253, 37, 61, 79, 461, 53, 220543, 41, 71, 17027, 857, 59, 23, 43, 479] else chooseDivisor n 4997338183647817279937679014037389878370723968194985839149809 [19, 23, 47, 53, 257, 101, 17, 67, 191, 163, 43, 4637, 83, 6871, 541, 29, 1531, 179, 149531, 72091, 661, 107, 13380113])) else (if key < 278 then (if key < 277 then chooseDivisor n 125809754979736379367856628309008610860121997252998179719673 [37, 17, 19, 139, 29, 97, 953, 181, 149, 10531, 131, 9181, 547, 491, 23, 443, 2729, 47, 137, 2467, 67, 73, 179, 223, 3571] else chooseDivisor n 12425873565911870385801977030201342682224009299808738321647599233 [47, 17, 293, 181, 1297, 1063, 263, 73, 167, 2239, 11807, 1949, 1429, 79, 31643, 89, 281, 37, 71, 211, 484243, 37313, 1439]) else (if key < 279 then chooseDivisor n 3068562494048462529547035146720830954517291879493136835440457233270735786714451 [31, 23, 29, 373, 1553, 487, 139, 89, 101, 71, 19, 433, 461, 41, 227, 6577, 269, 2381, 23053, 5527, 479, 29311, 114769, 103, 56659, 3631, 155371, 59] else chooseDivisor n 155947427032626915833509535743733001247 [17, 53, 43, 127, 11617, 89, 23, 101, 79, 29, 41, 61, 19, 167, 103, 59, 163, 732761]))) else (if key < 284 then (if key < 282 then (if key < 281 then chooseDivisor n 47173230735058691715456807608167597473774016430613181900269074669 [31, 17, 19, 61, 1021, 23, 233, 67, 419, 2137, 194309, 541, 1447, 277, 137, 29, 24169, 168550097, 62591, 92641, 157, 379] else chooseDivisor n 29617549903846600168696734228075512551619906051611366058723 [17, 19, 271, 541, 1117, 593, 101, 79, 499, 3499, 43, 347, 73, 61, 21121, 131, 137, 29, 34183, 977, 23, 37, 3265051]) else (if key < 283 then chooseDivisor n 311221063516808706453764307062525587068475195249524551623171155509 [37, 17, 19, 29, 3373, 6571, 61, 2029, 3461, 3109, 11909, 71, 43, 79, 23, 3089, 1741, 31, 2389, 89, 197, 1697, 269, 684637, 211] else chooseDivisor n 6309886476429891951094550668215849195264790884306068683919357603077 [23, 97, 19, 47, 599, 89, 1931, 157, 307, 109, 37, 5897, 83, 12409, 647, 2437, 257, 73, 10181, 71, 8807, 2111, 173, 181, 2093407])) else (if key < 286 then (if key < 285 then chooseDivisor n 1747177040694409486102346841512831219350119544946169660868093692584425097 [19, 17, 37, 277, 739, 829, 139, 157, 193, 3967, 7873, 101, 3691, 213119, 433, 11813033, 31, 1021, 173, 223, 311, 163, 13697, 53, 358637] else chooseDivisor n 2422705605443399217036797776968170070680252556957664328329643 [31, 23, 17, 19, 419, 211, 173, 937, 331, 29, 3259, 139, 67, 373, 53, 199, 401, 79, 599, 71, 197, 1097, 157, 5984917, 2341]) else (if key < 287 then chooseDivisor n 177654904547606539215394865328590780987 [17, 19, 71, 151, 73, 199, 163, 4603, 137, 607, 2579, 29, 23, 61, 6060781, 89] else chooseDivisor n 11384677470454978490367150519614425236043042706546843 [17, 29, 19, 47, 103, 37, 73, 23, 197, 41, 43, 157, 113, 257, 11701, 31, 3541, 149, 30674981, 151, 34687, 83]))))

private def bucket288 (n key : ℕ) : ℕ :=
  (if key < 296 then (if key < 292 then (if key < 290 then (if key < 289 then chooseDivisor n 58685978352343645529553482194579814140266579503921 [19, 17, 43, 47, 41, 2003, 29, 113, 587, 109, 313, 199, 937, 89, 677, 487, 22573, 37, 73, 971, 2239, 23] else chooseDivisor n 4147945765442424379996346472292321376377673941331 [17, 31, 19, 157, 97, 131, 127, 307, 8537, 137, 167, 1584437, 43, 59, 1889, 193, 14321, 1299223]) else (if key < 291 then chooseDivisor n 15525625690790292081883667237119897311126227471 [17, 23, 181, 59, 587, 281, 31, 37, 191, 709, 67, 71, 4507, 61, 653, 29, 35797, 47, 107, 757, 43] else chooseDivisor n 25795287391263135593161409201379065667331859803 [17, 29, 19, 41, 103, 1307, 137, 35747, 359, 563, 77863, 37, 4153, 971, 919, 163, 289643])) else (if key < 294 then (if key < 293 then chooseDivisor n 3754241533272500124162165502207956104093 [19, 173, 17, 41, 61, 461, 23, 47, 113, 683, 163, 31, 57193, 379, 197, 71, 79, 199, 29] else chooseDivisor n 1654957757638154418220761454444070571805360877827307721154208532939451255711 [19, 31, 23, 61, 83, 157, 59, 53, 41, 283, 647, 7229, 199, 337, 136993, 43, 3733, 37, 227, 39451, 3106757, 911, 15359, 379, 317, 101, 17, 29, 7127]) else (if key < 295 then chooseDivisor n 11581983848278734849057238086825597726948198630375239 [23, 31, 17, 47, 2741, 79, 61, 193, 101, 73, 311, 29, 3221, 3491, 263, 41, 251, 67, 19, 51197, 83, 728477] else chooseDivisor n 4920343268071048494617088831155151481641870280374868329715554001 [29, 43, 17, 67, 71, 53, 1759, 4073, 23, 3037, 3343, 1433, 19, 495361, 19381, 31, 83, 4727867, 112807, 239, 108791, 59]))) else (if key < 300 then (if key < 298 then (if key < 297 then chooseDivisor n 1619853249781214550617415487464772493244890235569 [23, 277, 31, 29, 47, 113, 19, 43, 269, 1289, 241, 53, 191, 2081, 313, 97, 107, 17, 67, 179, 59, 103, 9199] else chooseDivisor n 17310621464629200565023727587513036129895054844343961 [23, 17, 107, 2399, 211, 41051, 307, 19, 1693, 12923, 53, 47, 541, 37, 173, 199, 609709, 197, 281, 2693]) else (if key < 299 then chooseDivisor n 452528741241988039813176871239391737645340880832220618053845012983379 [17, 73, 23, 79, 101, 727, 71, 131, 139, 367, 9697, 22727, 59, 29, 19, 383, 53, 421, 47, 107, 124513, 463, 631, 2459, 24793, 8435659] else chooseDivisor n 34257665862298676989768185283301673053302744106724399026033 [41, 29, 59, 173, 47, 233, 46747, 229, 19, 1283, 401, 103, 522623, 89, 572879, 1093, 529649, 91195681, 17])) else (if key < 302 then (if key < 301 then chooseDivisor n 4435566566951369687066873816579949571933251313986962361552497293 [17, 53, 89, 107, 2131, 29, 463, 269, 52301, 41, 1117, 43, 21407, 337, 97, 37, 73, 57781, 4787, 1600201, 439, 23, 77201] else chooseDivisor n 957756412699344906721420486976108343009433067946478128522191558799000498126317 [19, 31, 17, 23, 331, 311, 383, 283, 103, 1187, 29207, 53693, 233, 241, 181, 439, 29, 44257, 41, 149, 647, 571, 73, 251, 353, 83, 151, 2699, 661, 22129, 47]) else (if key < 303 then chooseDivisor n 3184668652576826325887840954450504425522971771760736899781406228581 [17, 97, 83, 227, 43, 103, 1559, 37, 1303, 59, 89, 53, 31, 2801, 23, 27509, 5333, 15329, 41, 29, 4889, 191, 6343, 349, 7321, 13691] else chooseDivisor n 1060095925743141464351565902883483018011981 [17, 37, 47, 23, 31, 599, 29, 487, 19, 919, 83, 233, 2293, 33181, 109, 43, 59, 727, 1151]))))

private def bucket304 (n key : ℕ) : ℕ :=
  (if key < 312 then (if key < 308 then (if key < 306 then (if key < 305 then chooseDivisor n 8519658671316688338408329291693841097553843544721756088442187813 [19, 41, 17, 23, 31, 1321, 53, 29, 1123, 7841, 19211, 83, 43, 37, 17957, 353, 2707, 2531, 5651, 773, 47, 727, 3738101, 821] else chooseDivisor n 1705688606518387756400064270892447341190616728552925131280351908809299 [17, 23, 29, 349, 19, 167, 43, 2207, 2473, 15797, 12227, 31, 50647, 271, 7547, 383, 8563, 3323, 821, 11239, 983, 12377, 173, 4409]) else (if key < 307 then chooseDivisor n 12704779394349823309447602304084424888069846830186577432958832843 [17, 23, 19, 41, 43, 691, 59, 33353, 31, 91807, 149, 9041, 103, 401, 127, 37, 163, 2503, 5861, 673, 29, 53, 6619, 10133, 5779] else chooseDivisor n 38807257480640455191491844252857422876967870455369253875370797 [17, 73, 67, 53, 19, 337, 619, 1187, 2411, 4651, 8429, 4423, 8081, 607, 79, 163, 47, 347, 223, 31, 4128827, 59, 89, 29])) else (if key < 310 then (if key < 309 then chooseDivisor n 1667278951045640096530572016687312968142444596371478244909153 [19, 23, 71, 1451, 887, 29, 31, 14543, 977, 1619, 137, 53, 1951, 457, 7411, 197, 41, 17, 149, 43, 2203, 59, 79, 67, 251, 277] else chooseDivisor n 54644035985260201350249686716630354467293118136686093373415407638107 [19, 17, 29, 149, 41, 47, 59, 521, 317, 271, 107, 113, 347, 61, 353, 629351, 43, 1009, 79, 23609, 2273, 22921, 1387691, 1201, 19259]) else (if key < 311 then chooseDivisor n 75766581032936861441926539034279982733406326198138322443645660549087945653087 [17, 31, 83, 103, 47, 997, 97, 13613, 293, 19, 137, 73, 251, 22993, 58549, 67, 71, 1523, 41, 1439, 6763, 1129, 1039, 8479057, 194609, 2581919] else chooseDivisor n 3309893623735696390067381282315431980365249469913879762951 [19, 23, 29, 17, 101, 2089, 251, 647, 233, 449, 41, 461, 1637, 383, 47, 2791, 53, 157, 137, 3847, 883, 997, 37, 19301]))) else (if key < 316 then (if key < 314 then (if key < 313 then chooseDivisor n 1786133749348597711345379358618154838603063385804092835007362982073 [17, 23, 19, 337, 103, 439, 67, 599, 2003, 911, 47297, 6733, 107, 43, 15271, 31, 97, 41, 6607, 61, 701, 3371, 101, 199, 10939, 373] else chooseDivisor n 14327718706232124382301041954196118003200238214544450168799190552088569004400871 [17, 43, 97, 29, 23, 71, 47, 131, 41, 18869, 151, 54011, 70457, 4049, 6113, 390097, 379, 45673, 103, 113, 155377, 149, 241, 349, 2309, 59, 3020911]) else (if key < 315 then chooseDivisor n 3256262369387185810837994059967290493288941 [19, 17, 113, 37, 173, 59, 29, 53, 4943, 1021, 197, 77041, 23, 47, 107, 479, 230683, 157] else chooseDivisor n 3823798268906264645675535789798911690337601699394363274506191 [19, 23, 17, 211, 167, 127, 157, 103, 29, 37, 313, 97, 19709, 48473, 677, 373, 227, 71, 149, 2274257, 233, 269, 64483, 41])) else (if key < 318 then (if key < 317 then chooseDivisor n 106093703787389731936197332125374297514254824250587707061205872833 [19, 59, 113, 29, 17, 109, 83, 2161, 163, 1381, 3637, 607, 1973, 313, 317, 307, 173, 47, 139, 223, 467, 79, 23159, 3719, 117193, 31] else chooseDivisor n 92156097007118970965771346601613 [19, 17, 23, 73, 61, 281, 59, 37, 8191, 41, 659, 89, 15527, 31, 479]) else (if key < 319 then chooseDivisor n 587951255582756923241589923067271701712427593306719578097584767596301091 [17, 37, 29, 19, 113, 23, 491, 59, 571, 2683, 83, 73, 2437, 1019, 157, 149, 72497, 41, 103, 30029, 10859, 401, 89, 28559, 95723, 1039, 4129] else chooseDivisor n 20330945856327724746760402066075184176916208174277399 [17, 29, 23, 37, 61, 569, 839, 433, 19, 53, 17321, 10159, 1451, 43, 1097, 541, 971, 1381, 2309, 101, 1873]))))

private def bucket320 (n key : ℕ) : ℕ :=
  (if key < 328 then (if key < 324 then (if key < 322 then (if key < 321 then chooseDivisor n 444990998249831782950988298925848651 [17, 19, 29, 149, 157, 83, 23, 59, 137, 43, 43037, 197, 53, 55667, 37, 3307] else chooseDivisor n 1452513431166705625489661971548632553080076160180298522732954765577997207 [47, 17, 331, 41, 1087, 2803, 191, 11057, 223, 439, 773, 26737, 283, 62869, 137, 643, 149, 31, 29, 43969, 15217, 103, 19, 53, 263, 13913, 193]) else (if key < 323 then chooseDivisor n 6527962634228378583496378778828291073175313432356035759577811 [31, 17, 43, 19, 37, 131, 1259, 7349, 4177, 677, 59, 13711, 83, 23, 26951, 599, 3637, 31799, 53, 9377, 1493, 29, 47, 41] else chooseDivisor n 1237022873272783477881941569611898544908991278727 [19, 17, 53, 31, 29, 1453, 751, 79, 23, 3469, 15971, 2129, 691, 1069, 569, 2347, 1823, 383, 499])) else (if key < 326 then (if key < 325 then chooseDivisor n 1495781604748190862192976246238616841786352558013671 [19, 23, 17, 53, 3257, 2539, 193, 3463, 26399, 991, 83, 36473, 11987, 191297, 107, 4157, 127, 67] else chooseDivisor n 225661740479436667912860342784162442743693771 [43, 17, 19, 23, 29, 641, 10141, 41, 103, 59, 419, 193, 2777, 2131, 137, 829, 47, 227, 37, 701]) else (if key < 327 then chooseDivisor n 6366440530804010975174223504742192487727185477015928904907080513 [19, 17, 29, 53, 59, 727, 6121, 2111, 919, 103, 79, 83, 8179, 137, 23, 3547, 349, 197, 195781, 61, 47, 14897, 41, 124471, 139] else chooseDivisor n 13693231295247828248882328112444153190537229071123969 [67, 83, 17, 1399, 137, 53, 47, 23, 31, 887, 8753, 79, 107, 25609, 61, 223, 19, 1039, 647, 283, 5149013]))) else (if key < 332 then (if key < 330 then (if key < 329 then chooseDivisor n 14310957235863586902994566284951727421691821307177309349051297969105688239493 [17, 29, 827, 137, 8731, 113, 661, 19927, 271, 733, 616459, 23, 599, 59, 47, 85087, 197, 79, 60397, 8627, 6716539, 560929, 487, 3329] else chooseDivisor n 55748061935501639839335378896321094770084994837394575513117862053779911 [19, 29, 31, 2269, 821, 1459, 1013, 73, 647, 109, 17, 419, 3769, 9059, 6367, 34919, 37, 23, 163, 2591, 491, 47, 12781, 373, 67, 233, 6899]) else (if key < 331 then chooseDivisor n 1506175270829183658846039977785381726024409354135389 [19, 23, 17, 127, 467, 1171, 163, 1439, 43, 263, 3271, 67, 20897, 5281, 409, 53, 31, 173, 397, 985921] else chooseDivisor n 8356114952675520175906529186972687836388112009551457384673477759 [17, 61, 19, 149, 89, 389, 109, 6269, 257, 9277, 18289, 3271, 241, 223, 191, 199, 16361, 103, 79, 197, 239, 26227, 10781, 233])) else (if key < 334 then (if key < 333 then chooseDivisor n 38321461933586350912764493383071692729819556460977 [19, 29, 31, 53, 17, 151, 139, 6899, 761, 1399, 193, 18301, 23, 13001, 401, 181, 22303, 127, 1019, 73] else chooseDivisor n 4175862677137578266901480115884963175032343422941 [23, 19, 149, 17, 211, 53, 14533, 199, 54503, 743, 59, 71, 29, 31, 37, 47, 1036163, 16127, 26321]) else (if key < 335 then chooseDivisor n 335965739048679830177505108311226656021479411006737611 [17, 19, 23, 257, 181, 113, 43, 743, 157, 5119, 47, 37, 199, 4157, 347, 12953, 163, 61, 4783, 210233, 73, 71] else chooseDivisor n 771909188750842962248882220459940919299966487 [19, 41, 29, 31, 373, 67, 401, 17, 23, 569, 61, 1499, 37, 151, 800287, 353, 823, 4162187]))))

private def bucket336 (n key : ℕ) : ℕ :=
  (if key < 344 then (if key < 340 then (if key < 338 then (if key < 337 then chooseDivisor n 3991859416380073335802934118238239139095113 [17, 29, 23, 37, 41, 89, 83, 31, 997, 6917, 379, 33601, 59, 19, 173, 22367, 1789, 1487] else chooseDivisor n 75310081279840111916129021986900610389608354481758081961321031191939543 [19, 17, 151, 1429, 47, 41, 37, 4363, 199, 76387, 9043, 14149, 29, 659, 4889, 137, 24077, 227, 2543, 79, 1049, 60607, 8761, 228131]) else (if key < 339 then chooseDivisor n 103866364139722936788573475588126576118370025452919 [19, 23, 29, 31, 89, 47, 71, 107, 173, 137, 97, 79, 83, 5527, 17, 263, 373, 967, 113, 227, 751, 37, 109, 797] else chooseDivisor n 9371213478679823934266281346120773510670779 [17, 19, 23, 37, 101, 137, 227, 907, 47, 10789, 61, 18013, 5147, 43, 159571, 313, 29, 67])) else (if key < 342 then (if key < 341 then chooseDivisor n 17034061898038750923816550585407530912110251344875528951487489121223519 [47, 61, 19, 67, 29, 17, 197, 2617, 941, 6871, 7151, 2027, 59, 7297, 139, 4253, 1319, 97, 53, 193, 16661, 151, 127033, 337, 131, 241, 173] else chooseDivisor n 1348198916971729735984853728484662698202919535777101 [17, 29, 47, 37, 19, 41, 23, 59, 71, 12101, 983, 193, 41491, 61, 9857, 53, 26759, 42293, 6098977]) else (if key < 343 then chooseDivisor n 88537180181190136810758894759182095935132600992050661817179 [53, 17, 37, 163, 337, 379, 23, 157, 3917, 47, 751, 991, 787, 3011, 251, 439, 97, 107101, 106397, 419, 31, 109, 631] else chooseDivisor n 59695985258521562997041956945097008471125407167907062211 [19, 17, 499, 409, 61, 293, 5519, 4451, 151, 941, 29, 347, 5101, 47, 628363, 167, 1663, 23, 41, 349, 104761]))) else (if key < 348 then (if key < 346 then (if key < 345 then chooseDivisor n 1361909130579327402659663748227681780122869967428758269407637523816973280063 [17, 29, 23, 19, 127, 97, 67, 223, 59, 37, 53, 4271, 16301, 65269, 54979, 181, 379, 137, 47, 173, 8693, 542071, 743, 4219, 2459, 499507, 857] else chooseDivisor n 433340105048517438968275530743582721970788719 [29, 37, 113, 83, 769, 89, 101, 19, 229, 2273, 21179, 11959, 14621, 290141, 13633, 43]) else (if key < 347 then chooseDivisor n 21088218067163439849623542499488520031091005627252762667 [23, 17, 19, 89, 449, 179, 1093, 29, 1987, 229, 1447, 41, 431, 43, 373, 1523, 857, 137, 31, 103, 367, 397, 53, 15217] else chooseDivisor n 328354587494386528476455254563825550559801139466879465305015726533244586433 [41, 29, 47, 17, 23, 107, 751, 59, 631, 71, 661, 419, 191, 277, 8093, 53, 89, 421, 347, 13859, 37, 35437, 223, 173, 103, 929, 31, 19, 10370467, 2113])) else (if key < 350 then (if key < 349 then chooseDivisor n 43648949622910286004223190516173899872836996021031041424751716679976736055131 [67, 37, 311, 127, 307, 2311, 59, 31, 109, 53, 1117, 191, 5399, 223, 4871, 587, 317, 41, 1051, 2293, 17, 727, 97987, 1097, 269, 883, 571, 5563, 2579] else chooseDivisor n 6327034825563177910332626125345106716558760692636297717 [23, 41, 71, 67, 31, 181, 1451, 17, 29, 14723, 19, 47, 313, 41023, 213589, 1327, 757, 257, 89, 953, 719, 619]) else (if key < 351 then chooseDivisor n 3014091031717932307407680684198074702272919 [359, 53, 23, 37, 229, 97, 47, 31, 137, 617, 67, 43, 311, 71, 29, 17, 14109877, 153763] else chooseDivisor n 9726735220990360148267861356572876255070084274071622433379 [71, 541, 109, 967, 1031, 233, 1019, 29, 137, 53, 701, 31, 23, 59, 719, 26489, 983, 113, 17, 193451, 1504501, 151]))))

private def bucket352 (n key : ℕ) : ℕ :=
  (if key < 360 then (if key < 356 then (if key < 354 then (if key < 353 then chooseDivisor n 1460203099107412361390622082738249013327978519485972525466350998922051639 [17, 19, 23, 29, 31, 251, 1753, 151, 211, 67, 887, 9241, 937, 1109, 73, 4001, 137, 3023, 1481, 21967541, 61, 181, 1579, 1979, 2053, 98041] else chooseDivisor n 101182259132930988398393614060993947781528220199388398660624726591974734463 [17, 19, 31, 37, 43, 71, 73, 139, 2693, 14929, 1543, 443, 59, 23, 1361, 5651, 223, 199, 269, 29, 47, 41, 3779, 2441, 138071, 2741, 691, 360391, 53]) else (if key < 355 then chooseDivisor n 247382169506710023627196433425421481755417171318050269677457473969 [17, 19, 37, 29, 41, 127, 61, 223, 89, 887, 8243, 1423, 349, 523, 53, 347, 1033, 27449, 68389, 167, 811, 67, 1049, 5059, 233, 149] else chooseDivisor n 19090337717352924317525740381 [43, 19, 31, 17, 149, 251, 41, 53897, 89, 61, 23, 809, 113, 47])) else (if key < 358 then (if key < 357 then chooseDivisor n 1330792126878181307551015983090619597395779774936782331 [71, 17, 41, 569, 313, 79, 127, 607, 5507, 29, 347, 59, 991, 1451, 317, 43, 61, 89, 19, 2741, 389, 173, 20333] else chooseDivisor n 116072828642073278704151376046829403689852332211238872476346431 [61, 17, 541, 41, 8017, 11161, 59, 53, 2767, 173, 43, 167, 641, 331, 15641, 101, 48527, 227, 31, 97, 177761, 19, 139921]) else (if key < 359 then chooseDivisor n 21313272731535029619156549532775413767870495881606056435241908637 [17, 19, 37, 1511, 107, 43, 29, 157, 337, 2803, 1759, 10667, 59, 307, 3257, 41, 953, 103, 52021, 31, 71, 79, 25469, 2526869, 23] else chooseDivisor n 18288916043342290133836384579319051907737015752903282335031799540741 [17, 97, 31, 53, 19, 127, 331, 137, 1543, 1327, 1741, 22697, 293, 107, 48857, 2251, 367, 8431, 20021, 59, 23, 1453, 410629, 4409]))) else (if key < 364 then (if key < 362 then (if key < 361 then chooseDivisor n 18992849886152350538851975747682887690508990698657 [17, 53, 59, 29, 283, 239, 47, 19, 79, 149, 73, 41, 463, 1459, 7283, 43, 215143, 121577, 37, 28279] else chooseDivisor n 3255378405064059826822374748634975289482090719578619427078431433 [17, 41, 29, 47, 19, 23, 211, 89, 1039, 73, 101, 2141, 2267, 3919, 2687, 7949, 83, 61, 103, 911, 814747, 367, 433, 20011, 109]) else (if key < 363 then chooseDivisor n 136718132399396147898379984141841913235416181373 [31, 17, 37, 53, 41, 277, 207041, 313, 89, 12743, 66499, 79, 127, 167, 32353, 487, 659, 137] else chooseDivisor n 7219023184179762524007292535310742486692496229855302571907518607965143693 [101, 59, 17, 23, 19, 311, 283, 37, 439, 373, 47, 157, 229, 2423, 13729, 34297, 2383, 139, 1759, 71, 41, 6449, 31, 83, 43, 271, 823, 21481, 251, 109])) else (if key < 366 then (if key < 365 then chooseDivisor n 128530418911500824183264435608317744140043730115193943 [17, 101, 23, 47, 73, 19, 61, 41, 7867, 67, 89, 349, 15797, 66089, 1553, 163, 43, 53, 151, 1367, 338197, 29] else chooseDivisor n 6452073452925333598175152218980210560690636727870171538289 [17, 31, 19, 23, 1069, 101, 197, 1367, 53, 3709, 1487, 433, 3877901, 181, 2700917, 83, 179, 379, 2774929, 257]) else (if key < 367 then chooseDivisor n 83299729021167192085952651470561115867541597562763088559202836021 [17, 23, 1367, 2113, 1667, 487, 20147, 937, 131, 14717, 19, 37, 29, 1217, 127, 89, 4507, 239, 173, 53, 743, 523, 83, 73, 1423, 269] else chooseDivisor n 3078505788263142488405861211248209513755238361 [23, 17, 19, 61, 37, 751, 229, 599, 251, 149, 577, 1801, 2017, 41, 83, 157, 2099, 79, 947, 271]))))

private def bucket368 (n key : ℕ) : ℕ :=
  (if key < 376 then (if key < 372 then (if key < 370 then (if key < 369 then chooseDivisor n 3578593181559371643215993964809165265023125245072732871940117 [17, 271, 659, 53, 1307, 8123, 1213, 151, 17477, 113, 3457, 29, 173, 1151, 79, 23, 5393, 19, 139, 2791, 21027709, 191] else chooseDivisor n 604292253973206401039855209690532629979461276899768769292632940881 [23, 19, 29, 83, 31, 137, 59, 1429, 6277, 409, 139, 3671, 347, 191, 17, 101, 37, 1039, 47, 61, 4337, 1721, 1451, 223, 693437, 199, 293]) else (if key < 371 then chooseDivisor n 32893426686047671095737493889787896798122895368844253542352681 [23, 53, 37, 107, 43, 103, 2731, 1601, 359, 593, 41, 180773, 5927, 61, 29, 47, 349, 3299, 113, 2081, 1021, 19, 17, 5069761] else chooseDivisor n 82377082871404176946209386973041006840828442102065111086735418434969 [37, 19, 263, 29, 283, 887, 61, 73, 83, 131, 1153, 337, 23, 43, 41659, 593, 14887, 97, 197, 223, 79, 181, 41, 44631101, 67, 179, 6689])) else (if key < 374 then (if key < 373 then chooseDivisor n 520820909605800995590445833866906049506112837191044566396885412998058189782818671 [17, 41, 131, 19, 47, 73, 269, 881, 641, 6869, 33851, 17077, 709, 2861, 151, 61, 14221, 103, 49103, 67, 4253, 109, 59, 89, 191, 3733, 619, 443, 3385139] else chooseDivisor n 6867066174772604552980004263702740430064088644675446582116573175171 [53, 19, 1327, 31, 83, 1151, 587, 251, 23, 61, 379, 4663, 80683, 877, 41, 1171, 71713, 619, 4871, 4931, 73, 67, 37, 102061, 71]) else (if key < 375 then chooseDivisor n 25475933629917228844399059112393253305410875209574346305101551512729 [19, 31, 23, 71, 67, 197, 2753, 1229, 3323, 727, 317, 79, 127, 971, 157, 59, 2017, 113, 277, 61, 2237, 229, 154619, 17, 255361, 6481] else chooseDivisor n 29419238133910407863718926258918256173336017051489 [17, 211, 607, 863, 673, 829, 257, 61, 43, 719, 19889, 269, 223, 29, 1289, 127, 23, 79, 397, 37, 383]))) else (if key < 380 then (if key < 378 then (if key < 377 then chooseDivisor n 170453924351942662635018812212936149696995191421604924561300985142631423553 [19, 17, 37, 2557, 1063, 359, 163, 167, 2251, 3167, 47, 53, 73, 29, 137, 61, 269, 421559, 43, 18143, 5088617, 431, 1861, 59, 863, 6257, 179, 83] else chooseDivisor n 252270850016506531353546061581840877871698422868268002777697 [17, 163, 23, 59, 41, 37, 1193, 739, 101, 467, 109, 54251, 16249, 43, 53, 11579, 2719, 157, 683, 383, 31, 30497, 29, 137]) else (if key < 379 then chooseDivisor n 59724625211939699471436146861894806116240763245219560611009119479461 [17, 19, 73, 71, 677, 1531, 67, 37, 41, 89, 6781, 569, 61, 1112011, 277, 1571, 10313, 318023, 149, 163, 563, 53, 5737, 43, 251, 227] else chooseDivisor n 1504925606127837880693609571987132460715388629013168616516510180046451171 [17, 29, 107, 23, 31, 59, 257, 751, 3389, 181, 139, 1291, 16103, 64891, 563, 3919, 43, 71, 16417, 227, 53, 647, 23549, 467, 360509, 8951])) else (if key < 382 then (if key < 381 then chooseDivisor n 1107170336830164031566670243605198633579353102308276846810261453 [47, 31, 23, 227, 239, 461, 67, 43, 863, 61, 71, 3709, 229, 14851, 15511, 283, 149, 59, 29, 97, 17, 179, 1402309, 4493, 4673] else chooseDivisor n 104452902510354028867996116575324610516328140050579437601339 [17, 19, 211, 41, 61, 179, 13337, 29, 197, 701, 149, 23, 613, 157, 2917, 59, 743, 383, 73, 181, 13901, 263, 47, 997, 1753]) else (if key < 383 then chooseDivisor n 103022828948652498668737014115596609619533266631677270805057911702910631 [23, 29, 59, 1699, 17, 431, 2549, 683, 83, 43, 107, 653, 14347, 317, 7283, 433, 349, 58427, 73, 36913, 127, 3823, 53, 37, 276011, 2339] else chooseDivisor n 13058278876183298467651348043298602249787711539 [17, 23, 79, 59, 103, 41, 211, 479, 29, 5581, 19, 31, 37, 47, 307, 1171, 1759, 1129741, 619, 229]))))

private def bucket384 (n key : ℕ) : ℕ :=
  (if key < 392 then (if key < 388 then (if key < 386 then (if key < 385 then chooseDivisor n 14089181418989463654787649448646598775607129068030338855082814524992861 [19, 23, 29, 43, 17, 109, 47, 71, 173, 2579, 1709, 739, 41, 72461, 139, 186469, 3539, 101, 5741, 2153, 97, 2371, 544171, 709, 659, 373] else chooseDivisor n 50437827272961617883657138472409031542881 [19, 17, 23, 29, 317, 991, 127, 197, 673, 61, 251, 83, 88747, 288851, 211, 137, 47]) else (if key < 387 then chooseDivisor n 1319261119856192991385809709232171992676802407300987653436761 [17, 59, 31, 61, 233, 463, 2053, 23, 41, 2131, 29, 79, 499, 149, 2161, 167, 383, 337, 5839, 1117, 271, 43, 83207, 31147] else chooseDivisor n 29134447783503113941642517350701563702993 [29, 71, 17, 67, 137, 179, 103, 1447, 1321, 31, 701, 23, 1187, 2273, 43, 5783, 7673])) else (if key < 390 then (if key < 389 then chooseDivisor n 143196799067780628832438548192561396784111 [17, 19, 101, 23, 37, 317, 67, 577, 43, 131, 177761, 503, 1811, 53, 60943, 373, 383] else chooseDivisor n 15860975875690369811914339615659584201684578586520173 [31, 19, 101, 71, 863, 631, 83, 23, 353, 617, 20297, 41, 3623, 3709, 47, 2683, 22409, 109, 113, 43, 991]) else (if key < 391 then chooseDivisor n 3181847159193407916334398158585671899399131951 [23, 19, 17, 227, 41, 349, 71, 1559, 229, 1607, 89, 2917, 877, 53, 131, 97, 1511, 1451, 9629] else chooseDivisor n 2229195835966601560463195258105726921549614634471297 [17, 53, 31, 29, 89, 191, 113, 1381, 67, 19, 41, 6101, 137, 227, 379, 161453, 443, 37, 3719, 107, 3697, 71]))) else (if key < 396 then (if key < 394 then (if key < 393 then chooseDivisor n 59360276484922974153350982366129162010931321301119797 [23, 17, 67, 19, 29, 109, 59, 3559, 599, 769, 101, 89, 3541, 281, 677, 2377, 157, 37, 2383, 4373, 179, 61, 41] else chooseDivisor n 412722051188867333640661417519700793295301912995231417982183 [17, 23, 53, 73, 37, 1567, 151, 1123, 139, 1321, 97, 67, 89, 4799, 43, 6073, 19, 997, 8731, 157, 39341, 107, 1907377]) else (if key < 395 then chooseDivisor n 26084942524526124054754325445729689122237237791199 [107, 19, 17, 109, 349, 29, 67, 1013, 163, 16061, 59, 8377, 4999, 37, 521, 23, 6112721, 73, 7877] else chooseDivisor n 3294673598847536275252688983418403191367520917984132470814825172368883981207 [17, 97, 23, 19, 659, 433, 47, 233, 3989, 349, 127, 1609, 3697, 19069, 3769, 37, 54101, 229, 61, 401, 109, 211, 31, 109229, 239, 79, 15331, 76579])) else (if key < 398 then (if key < 397 then chooseDivisor n 12251686343284995262024948465359286927193772170331793 [17, 41, 19, 43, 83, 137, 239, 757, 823, 2377, 67, 769, 61, 7877, 179, 79229, 107, 659, 127, 1700269] else chooseDivisor n 96319205848165418187141507818204376894327145691993 [17, 19, 29, 83, 163, 12373, 23, 61, 41, 3299, 107, 128153, 149, 1297, 619, 53, 19319, 4861, 31, 1279]) else (if key < 399 then chooseDivisor n 50832598097183671843262072977195671856029192552888129044599 [23, 67, 17, 193, 61, 29, 41, 317, 109, 16927, 43, 15053, 449, 31, 101, 379, 223, 8614901, 2256739, 61991, 2557] else chooseDivisor n 36602970694860962015894383145178662231459198508666085961 [17, 37, 19, 61, 139, 47, 577, 3187, 23, 43, 82141, 293, 131437, 313, 31, 523, 9479, 1657, 353, 73, 263, 2473]))))

private def bucket400 (n key : ℕ) : ℕ :=
  (if key < 408 then (if key < 404 then (if key < 402 then (if key < 401 then chooseDivisor n 30255238495851583161503483518013899083714019994748466930851179 [31, 17, 19, 43, 23, 47, 67, 127, 523, 41, 491, 59, 409, 569, 15451, 38833, 2503, 827, 113, 131, 443, 29, 2351, 241, 394879] else chooseDivisor n 2778286737406475375477793912891460872089112149426558831 [17, 47, 23, 61, 1171, 29, 6113, 313, 31, 52081, 79, 3079, 1847, 2731, 2351, 2269, 19, 137, 167, 30869, 269]) else (if key < 403 then chooseDivisor n 77773783241350889835180646813174876231321824899429252914222040947316523247 [17, 31, 167, 47, 29, 179, 317, 41, 1307, 139, 587, 199, 149, 97, 13297, 4409, 37, 337, 107, 53, 59, 3923, 22259, 1796351, 66499, 67, 61, 79, 1103] else chooseDivisor n 38497178179342058002736944876862843545805803194577750426751033023009 [23, 17, 37, 61, 163, 127, 919, 59, 47, 997, 1039, 1867, 137, 3067, 157, 4931, 563, 643, 397, 3671, 41, 349, 19, 264133, 152839, 227])) else (if key < 406 then (if key < 405 then chooseDivisor n 47498372035997819528019094873934101364102781943846157 [17, 37, 19, 23, 1103, 1429, 41, 83, 39157, 9199, 941, 151, 29, 431, 739, 193, 20219, 61, 79, 3623821] else chooseDivisor n 9591436277385365530617574336044578327 [17, 23, 29, 151, 709, 107, 37, 2749, 19, 79, 59, 12487, 71, 101, 43, 467, 97, 47]) else (if key < 407 then chooseDivisor n 1258371777387856299692784832032483547160700362724336158474474997114264721 [17, 43, 37, 131, 937, 2687, 163, 311, 89, 31, 7283, 1409, 67, 2069, 857, 3677, 173, 337, 5843, 23, 1831, 19, 503, 53, 2309, 42643, 107, 2939] else chooseDivisor n 37058065713518795192917204431401656409890342384408675038804309612949297210704059207 [17, 71, 37, 61, 107, 101, 367, 137, 277, 181, 67, 18149, 3767, 167, 47, 3251, 83, 233, 19, 1811, 13859, 151, 43, 73, 439, 23, 33773, 317, 2039, 389911, 392131, 29]))) else (if key < 412 then (if key < 410 then (if key < 409 then chooseDivisor n 2035131969412421765015219369858954000419192147221798934555424077 [19, 17, 31, 43, 37, 41, 199, 181, 2777, 8779, 823, 71, 20173, 383, 22877, 29, 1609, 317, 162839, 1999, 839, 673, 107, 1181] else chooseDivisor n 8431982832956515499211768926083204514468849412613839953 [47, 17, 37, 19, 41, 23, 31, 29, 211, 1327, 9511, 61, 277, 193, 14723, 73, 43, 971, 13085561, 103, 31013, 1087]) else (if key < 411 then chooseDivisor n 25353533957883047076755718594787068587551802097169452560939 [17, 31, 47, 19, 1699, 7109, 167, 11399, 37, 839, 53, 23687, 307, 859, 29, 131, 113, 41, 89, 1109, 2801, 6863, 6827] else chooseDivisor n 702639609777415638218177898195124731257044305384997616058394345886501591976251 [19, 17, 67, 953, 41, 97, 2287, 37, 113, 139, 463, 34261, 715373, 251, 3347, 4001, 59, 157, 52021, 9283, 29867, 89, 31, 2797, 487, 263, 1279661])) else (if key < 414 then (if key < 413 then chooseDivisor n 832914900065628296759788848166722605567828552749799794708154048219713364597 [23, 29, 37, 67, 59, 1319, 239, 31, 811, 631, 503, 4789, 491, 271, 79, 12829, 53, 61, 139, 8273, 41, 17, 11003, 8831, 228521, 496079, 184117] else chooseDivisor n 3110290345260227149958693381787726130418734284451804879306644199202523470941 [19, 17, 211, 2719, 61, 4211, 101, 503, 571, 2243, 1823, 37, 43, 257, 3863, 719, 1987, 383, 1747, 85303, 31, 139, 30577, 11923, 1931, 107, 13177]) else (if key < 415 then chooseDivisor n 228749376013366597954693990534970670438180388949821 [43, 61, 53, 773, 37, 17, 2389, 271, 33857, 479, 367, 151, 24889, 3911, 67, 137, 59, 659, 167423] else chooseDivisor n 145079058008263434224656731747409101289 [23, 103, 37, 17, 19, 29, 61, 313, 53, 271, 1889, 233, 26723, 13627, 31, 41, 3163]))))

private def bucket416 (n key : ℕ) : ℕ :=
  (if key < 424 then (if key < 420 then (if key < 418 then (if key < 417 then chooseDivisor n 271837681836472938977737113058655290763326732613617 [17, 19, 2333, 23, 89, 3389, 37, 887, 197, 4261, 1759, 29, 43, 113, 173, 103, 17257, 789377, 229, 137] else chooseDivisor n 74458883344484295591599546452609099516678005284064659546132330896463059039958079282275437 [19, 31, 167, 181, 1171, 37, 1619, 2063, 449, 1289, 41, 23873, 17, 863, 29, 2939, 59, 397, 149711, 109, 47, 131, 13309, 101, 1987, 313, 93997, 89, 180751, 165230563, 83]) else (if key < 419 then chooseDivisor n 3000809902177191335814268146599698511355667 [19, 37, 223, 199, 181, 599, 1381, 1013, 59, 103, 1987, 17, 29, 4903, 463, 151, 1861, 167] else chooseDivisor n 5400421257525467973533484349693481538544746505076664315168217 [19, 79, 29, 89, 1319, 37, 347, 15959, 311, 449, 43, 353897, 97, 20693, 13451, 1663, 2687, 1009, 17, 167, 107, 41, 1601])) else (if key < 422 then (if key < 421 then chooseDivisor n 222097303648504828904345923478529838039800177055471646121508984416814199464380659 [19, 79, 23, 67, 17, 307, 53, 883, 47, 271, 127, 61, 7523, 6101, 179, 281, 32141, 317, 14951, 59, 16333, 211, 43, 7127, 366683, 71, 73, 877, 259099, 421] else chooseDivisor n 341443166817709665422469767324091409029281384082089595723836976129021354214059409 [17, 41, 53, 37, 19, 71, 163, 151, 109, 257, 73, 83, 547, 47, 271, 2557, 953, 43, 23, 523, 877, 8963, 307, 439, 12253, 157, 40699, 16417, 181, 173, 167, 193, 3673]) else (if key < 423 then chooseDivisor n 353276279876133883171072364802802743484446859 [17, 53, 29, 269, 3541, 31, 12547, 21841, 127, 379, 23, 179, 6373, 2957, 41, 4591, 2377] else chooseDivisor n 30055306937335536506829363505463795116069979226013989702571073 [17, 31, 37, 53, 541, 373, 47, 239, 97, 83, 43, 1301, 29, 4861, 67, 313, 67939, 23, 201833, 73, 19, 11939, 311, 349, 89, 191]))) else (if key < 428 then (if key < 426 then (if key < 425 then chooseDivisor n 2223776004843394987945904305131817 [23, 467, 29, 101, 4597, 4327, 71, 349, 17, 541, 55103, 6581, 43] else chooseDivisor n 149885756423932215712891026900525512022187166289361261105316099 [23, 19, 17, 29, 409, 101, 59, 31, 37, 41, 47, 73, 397, 2579, 3121, 619, 2286197, 1259, 53, 1453, 2143, 1301, 43, 33658307]) else (if key < 427 then chooseDivisor n 6346457777900034360461474648159023818044133983 [83, 23, 269, 47, 19, 239, 29, 223, 173, 353, 17, 37, 251, 4831, 97, 1103, 4111, 61, 5021, 1427] else chooseDivisor n 1263626188597886152258606741115223256175198672543713565682905867017 [29, 19, 67, 43, 37, 619, 257, 109, 23, 433, 683, 179, 3821, 2609, 10531, 1723, 73, 79, 677, 59, 373, 71, 113, 17257, 270451, 17, 103])) else (if key < 430 then (if key < 429 then chooseDivisor n 91083764181247122881137469520557396866260418465474650540611 [29, 23, 17, 127, 19, 31, 47, 61, 2609, 397, 389, 227, 9277, 953, 43, 107641, 3499, 2423, 37, 1294277, 2531, 9739] else chooseDivisor n 1420048140516147381907237233682347663426864463 [17, 43, 31, 23, 19, 37, 41, 101, 131, 167, 3877, 443, 383, 3251, 66697, 107, 2333, 79, 67, 227]) else (if key < 431 then chooseDivisor n 184836041751165681577396585593535536521 [19, 17, 331, 29, 23, 157, 1039, 83, 167, 1801, 103, 47, 41, 27539, 37, 43, 1381, 53] else chooseDivisor n 123112147354607737749746989207034625776176350189607043 [17, 19, 23, 31, 29, 269, 1249, 59, 1669, 2017, 5641, 233, 157, 41, 659, 11551, 11587, 1301, 173, 191, 79, 109]))))

private def bucket432 (n key : ℕ) : ℕ :=
  (if key < 440 then (if key < 436 then (if key < 434 then (if key < 433 then chooseDivisor n 23936751859520639243121988724791736634833915876377570559817068913221501 [37, 17, 241, 97, 19, 23, 53, 61, 1051, 41, 2393, 38219, 73, 443, 137, 223, 29, 1951, 48341, 55987, 193, 839, 57451241, 38039, 127, 43] else chooseDivisor n 142696737187048636905734276767254440103673812306921739429 [19, 29, 241, 23, 17, 127, 89, 31, 257, 3499, 25579, 41, 6947, 593, 37, 34123, 479, 131, 193, 14411, 709, 12923]) else (if key < 435 then chooseDivisor n 166120509285978470457833620397716535635550670876276660533 [17, 19, 23, 37, 59, 257, 29, 239, 25219, 47, 983, 233, 163, 31, 181, 113, 8089, 1229, 89, 2964601, 43, 1817177] else chooseDivisor n 2628595442976686919548061066316639597082941666499973893907407993 [19, 17, 61, 73, 97, 1289, 3691, 23, 79, 5881, 137, 6007, 41, 31, 152563, 619, 6079, 233, 1217, 60449, 1667, 21598657])) else (if key < 438 then (if key < 437 then chooseDivisor n 502996251028287475118836825957764756201852452876916857837437079 [31, 41, 47, 157, 19, 17, 199, 43, 293, 179, 61, 53, 2579, 113, 29, 311, 1009, 23, 929, 79, 73, 163, 59, 16069, 2281, 127, 7822417] else chooseDivisor n 935708917071269450452800192654830689 [19, 23, 17, 71, 857, 101, 11597, 223, 6581, 43, 47, 157, 607, 29, 149, 1447]) else (if key < 439 then chooseDivisor n 3533495611116838694636815083001980691277264464866823051916812371742830959152489843 [227, 53, 17, 41, 47, 31, 7213, 2153, 89, 2719, 2063, 23, 43, 2851, 19, 12601, 119233, 1223, 197, 37, 9629, 5689, 131, 1201, 1873, 73, 29, 308801, 28477, 173] else chooseDivisor n 230888466775054802359585375747113379530915265865902703 [17, 19, 23, 47, 71, 43, 1181, 379, 9689, 89, 149, 22343, 223, 13313, 1867, 366001, 1277, 37, 7297, 241]))) else (if key < 444 then (if key < 442 then (if key < 441 then chooseDivisor n 239168384166094792659190466778335834449451353577 [17, 23, 19, 31, 557, 79, 113, 107, 29, 179, 101, 59, 5393, 97, 38861, 167, 877, 4733, 149, 733, 41] else chooseDivisor n 19104670873179065614452616465191400515708389786948342288561754746805286882357 [23, 29, 73, 557, 5059, 109, 241, 127, 14633, 51869, 3583, 317, 41, 1193, 1621, 3593, 89, 17, 91867, 9851, 19, 461, 197, 30699241, 151, 59, 263]) else (if key < 443 then chooseDivisor n 42584014678006233321822866241694453846961994342540223952102080871 [23, 41, 173, 379, 83, 127, 103, 643, 101, 2593, 2819, 148249, 79, 19, 43, 1933, 1213, 2447, 431, 619, 31, 1279, 17, 71, 12143, 157] else chooseDivisor n 85912372963193812805266136006863063 [29, 19, 59, 17, 31, 37, 421, 463, 431, 1063, 79, 2833, 277, 11959, 89, 23])) else (if key < 446 then (if key < 445 then chooseDivisor n 1558146237898415776474400378977734646591131538869340781639317 [23, 19, 47, 29, 41, 139, 127, 89, 113, 79, 5521, 67, 31, 4159, 71, 97, 32059, 2269, 118973, 1933, 271, 1373, 3011, 739] else chooseDivisor n 8073090714919752631351558625523705915235456768386686743 [19, 29, 139, 109, 37, 61, 587, 4457, 151, 97, 2671, 49801, 8539, 167, 67, 17, 47, 31, 277, 163, 33629, 157, 149]) else (if key < 447 then chooseDivisor n 414483508367676462903580468774060169601142590011879413 [17, 23, 269, 2887, 149, 617, 2293, 137, 40949, 67, 44917, 41, 10837, 31, 59, 431, 89, 19, 3833, 168943] else chooseDivisor n 748038907992368286146521306897164428534517428661430786784693429 [17, 31, 19, 71, 337, 43, 107, 1097, 1913, 193, 4027, 37, 1747, 5171, 236293, 433, 5503, 173, 1997, 53, 83, 23, 2293, 27583]))))

private def bucket448 (n key : ℕ) : ℕ :=
  (if key < 456 then (if key < 452 then (if key < 450 then (if key < 449 then chooseDivisor n 123358451897571574764504373729058591529118797227281426981864163 [19, 47, 17, 2591, 107, 521, 283, 281, 3347, 31, 9137, 34469, 23, 103, 3779, 991, 43, 311, 97, 83, 113, 613, 223, 359, 61, 67] else chooseDivisor n 9292457411195468131223165111669575163599462101290704719186103315949 [17, 151, 47, 53, 29, 61, 1487, 739, 19, 43, 193, 271, 1307, 71, 457, 23, 67, 29581, 109, 977, 79, 180361, 1153, 5651141, 2593, 353]) else (if key < 451 then chooseDivisor n 1257859404580568609955027756470458776165459835368319162652090304749832703 [19, 29, 17, 47, 23, 67, 383, 239, 709, 37, 6659, 739, 89, 6397, 11057, 75781, 43, 197, 2447, 1393027, 787, 103, 59, 671557, 3546451] else chooseDivisor n 41906606677276803358970847823731125121595533720139737146208353 [19, 17, 67, 29, 23, 263, 401, 313, 181, 107, 22453, 839, 79, 21179, 5903, 179, 9127, 71, 139, 2089, 199, 43, 3229, 26227])) else (if key < 454 then (if key < 453 then chooseDivisor n 817589031196729719168678948343940431510001917452438443023242000798155367427 [31, 19, 17, 59, 569, 43, 809, 223, 29, 367, 883, 271, 197, 83, 1987, 227, 28211, 6469, 109, 1117, 709, 41, 16103, 1291, 23, 1431413, 64327, 587] else chooseDivisor n 53177709352273624540438732256996324061887306066343758099794865147019196832981 [23, 31, 211, 17, 419, 127, 89, 131, 18913, 467, 100999, 29, 8731, 181, 223, 22727, 2389, 41, 137, 2521, 941, 584849, 49739, 677, 1087, 97, 2447]) else (if key < 455 then chooseDivisor n 624814239338907318802528052111803314703239769888950395760078648747922338673095092653 [19, 349, 17, 23, 29, 47, 73, 37, 157, 25013, 4421, 9857, 137, 50047, 1657, 1033, 769, 2633, 379, 1163, 433, 9803, 601, 89, 283837, 243077, 103, 73727, 307] else chooseDivisor n 61526606204773942668012589225144857610560307548812447919776813663 [29, 149, 19, 17, 43, 257, 739, 67, 71, 37, 31, 491, 337, 233, 199, 71081, 83, 179, 18583, 41, 283, 263, 227, 23, 215447, 1277, 1499]))) else (if key < 460 then (if key < 458 then (if key < 457 then chooseDivisor n 208318125798537438410877142329788494008011961852710393 [41, 19, 31, 17, 43, 179, 53, 107, 37, 491, 823, 61, 541, 929, 28439, 229, 5309, 367, 26627, 149, 103, 73, 67] else chooseDivisor n 642616800802605439653258241324245704528992197341608427060858723 [19, 17, 37, 47, 193, 239, 89, 379, 109, 29, 73, 24109, 1823, 5813, 23, 1213, 79, 71, 317, 5861, 211, 271, 1657, 1977139, 229]) else (if key < 459 then chooseDivisor n 136418232338866837434270802389214411522904858917470559535566467273561157 [29, 239, 59, 17, 971, 43, 41, 409, 4297, 467, 167, 89, 47, 1427, 25463, 563, 37, 49927, 5647, 311, 113, 109537, 1759, 145177, 499, 191] else chooseDivisor n 45278082715771533875660648998857101257523544606416233991774547477671649149283817867987 [17, 23, 19, 1867, 7759, 89, 31, 269, 5501, 6569, 2287, 229, 29, 151, 293, 13327, 83, 673, 61, 53, 498791, 37, 73, 313, 1217, 571, 1621, 43, 491, 40127, 67, 97, 3709])) else (if key < 462 then (if key < 461 then chooseDivisor n 2845581561357211453030314651159404986823464301 [17, 19, 29, 67, 31, 311, 179, 11251, 11807, 151, 293, 337, 97, 14923, 3449, 349, 419, 23, 79] else chooseDivisor n 1091482866210665275639627830576995011922804528950111 [17, 29, 37, 461, 877, 2477, 79, 1721, 73, 233, 19, 43, 23, 271, 3583, 25453, 5209, 199, 97, 89, 6217]) else (if key < 463 then chooseDivisor n 7444156245895795134384672088120229245064887596347998792608173933993813473 [41, 31, 17, 29, 19, 109, 761, 131, 2693, 3361, 1429, 211, 1129, 83, 331, 10993, 55823, 148933, 151273, 67, 181, 31147, 4877, 11353, 2351] else chooseDivisor n 2646986373335059536041910413589497887798934809636996878447835721 [67, 2131, 1409, 7669, 59, 16481, 263, 31, 379, 36877, 229, 101, 739, 23, 3089, 149, 181, 2667439, 29, 107, 73, 782501]))))

private def bucket464 (n key : ℕ) : ℕ :=
  (if key < 472 then (if key < 468 then (if key < 466 then (if key < 465 then chooseDivisor n 494495447553411819662205004266199214160288272487203 [19, 17, 47, 311, 523, 277, 211, 6361, 129457, 331, 349, 1237, 229, 1789, 3347, 41, 78203, 37, 179] else chooseDivisor n 164212060727457452295173064120124596459364580306723747 [29, 17, 43, 19, 331, 47, 103, 37, 89, 23, 2089, 1867, 6529, 59, 7829, 97859, 199, 41, 1399, 593, 541, 797]) else (if key < 467 then chooseDivisor n 267838007682892721522958310842558211457091647315064239490567439909 [19, 17, 149, 1217, 47, 37, 23, 127, 137, 227, 61, 757, 373, 2053, 353, 607, 541, 11311, 107, 185077, 349, 330887, 29, 31, 303689] else chooseDivisor n 62180453331318130018095429917386985796592112474650280101 [41, 17, 31, 19, 107, 1447, 1307, 29, 12539, 2543, 7333, 239, 43, 11027, 821, 88169, 191, 179, 233, 433, 47, 83])) else (if key < 470 then (if key < 469 then chooseDivisor n 32555065253349027772227789130986119726999163191 [23, 1429, 313, 29, 19, 83, 17, 41, 769, 89, 53, 1913, 223, 233, 292577, 8011, 311, 499, 757] else chooseDivisor n 379816023750773896154184729724152277021064351633101884569621746792529123869700177 [23, 17, 19, 73, 89, 1069, 149, 101, 28541, 1721, 41809, 140761, 4549, 1361, 131, 313, 9629, 29, 990037, 193, 907, 191089, 571, 317, 479, 8313637]) else (if key < 471 then chooseDivisor n 958139241577292560779027632129054843836620108457 [17, 31, 479, 59, 739, 23, 4603, 1567, 103, 61, 37, 83, 31153, 5123201, 29, 3557, 227, 19, 383] else chooseDivisor n 1787561893338203541831761175576517072616175781463171174281002793002902918891148817398901 [41, 47, 31, 523, 211, 251, 23, 421, 347, 163, 17, 37, 43, 227, 231607, 659, 67, 503, 439, 165479, 1291, 109, 2383, 867553, 1409, 29, 8539, 2837, 5120491, 9883, 59]))) else (if key < 476 then (if key < 474 then (if key < 473 then chooseDivisor n 1032174324637206665427192183089732541899068267231141 [41, 37, 17, 19, 829, 43, 307, 47, 23, 347, 487, 69383, 31, 6337, 79, 17387, 543187, 5407, 19163] else chooseDivisor n 1427766893865848000006961378229300736879 [19, 31, 61, 37, 79, 211, 191, 139, 83, 197, 1987, 41, 409, 619, 757, 559201, 17]) else (if key < 475 then chooseDivisor n 12813874739637152741391724729123796190131754949 [31, 17, 23, 29, 53, 181, 47, 883, 157, 7523, 193, 71, 83, 59, 1031, 41, 3467, 2803, 20233, 139] else chooseDivisor n 6858493861836257333518841154238993462813178208011257067 [17, 29, 179, 19, 59, 229, 67, 337, 2339, 3313, 157, 31, 3571, 269, 9013, 87553, 61, 43, 613, 97, 7177, 419])) else (if key < 478 then (if key < 477 then chooseDivisor n 3277926143228162342604857625870205928381817842606399684306263232990927 [17, 23, 53, 149, 59, 61, 29, 3109, 251, 1361, 19, 37, 547, 157, 3853, 193, 14561, 967, 277, 71, 31, 1009, 229, 137, 97, 2659, 47, 4933, 13127] else chooseDivisor n 337998783313266266457057785772066795763395569 [17, 179, 661, 283, 23, 257, 47, 37, 83, 647, 41, 2267, 271, 223, 137, 19, 1061, 11251, 6163]) else (if key < 479 then chooseDivisor n 1119414362890950520785606371315671547337536822972714639260125035063111137986842530363 [23, 17, 61, 97, 277, 613, 19, 2281, 1459, 1063, 1321, 863, 113, 4271, 11467, 491, 3313, 673, 149, 227, 429521, 59, 2683, 18461, 79, 13103, 821, 41, 37, 127, 883] else chooseDivisor n 231067310210822176228449458765028421318408531378216140353143780636619 [17, 73, 41, 479, 103, 29, 43, 10159, 31, 3343, 613, 67, 3271, 101, 19, 1129, 59, 353, 277, 53, 523, 939581, 2729, 12239, 179, 23, 131, 89]))))

private def bucket480 (n key : ℕ) : ℕ :=
  (if key < 488 then (if key < 484 then (if key < 482 then (if key < 481 then chooseDivisor n 189428243646430642521455545659670867030505252107908266018647 [17, 41, 47, 239, 67, 31, 163, 5657, 3469, 269, 409, 29, 73, 173, 37, 1009, 23, 264553, 307, 151, 1451, 2917, 2027713] else chooseDivisor n 28775689116491681791234288856574663914791084013439229587181813 [23, 19, 59, 1607, 3823, 51803, 3797, 50647, 12143, 47, 277, 29, 3617, 97, 653, 17, 233, 35603, 5452933, 211, 107]) else (if key < 483 then chooseDivisor n 1481699363415201558691235920502370242825970682873 [17, 29, 19, 47, 439, 37, 1531, 193, 103, 1217, 877, 13913, 188311, 5653, 73, 157, 197, 190753] else chooseDivisor n 10805882878621846272280681084900354654519647354102249739614254570185403 [17, 19, 23, 137, 73, 271, 683, 491, 89, 67, 29, 59, 197, 43, 10939, 127, 653, 41, 227, 97, 22952621, 53, 97423, 31, 12979, 9817, 48299])) else (if key < 486 then (if key < 485 then chooseDivisor n 785338778010731335324245855216496612764943864159289387 [17, 19, 29, 53, 521, 79, 337, 10247, 36637, 227, 31, 52889, 9151, 487, 109, 23, 449, 61333, 151, 17569] else chooseDivisor n 5576226286413182144623001752191731464048507123994265611130826513 [19, 29, 83, 23, 71, 193, 41, 61, 31, 941, 43, 15601, 137, 97, 2689, 127, 13049, 10601, 101, 67, 17, 1160429, 32713, 139, 20743]) else (if key < 487 then chooseDivisor n 1569125857876892474452952408432399883216457238373170413041029 [17, 23, 43, 31, 19, 521, 2141, 29, 53, 487, 17737, 41669, 353, 107, 21089, 821, 83, 187361, 223, 79, 2011, 712669] else chooseDivisor n 52374045147007429919584830181903218429469 [37, 97, 17, 47, 23, 397, 61, 853, 31391, 29, 157, 137, 349, 149, 5171, 257, 28409]))) else (if key < 492 then (if key < 490 then (if key < 489 then chooseDivisor n 17150746418496442189711390291970647337903053624349120953 [17, 67, 31, 101, 37, 23, 139, 29, 53, 1291, 1777, 353, 5651, 349, 41, 229, 14813, 443, 151, 103, 47, 2684233, 137] else chooseDivisor n 17458567548037602279711891720874003681010883481382336388624788085587 [17, 113, 37, 457, 2833, 23, 19, 1429, 241, 131, 2423, 863, 59, 34729, 47, 463, 263, 499, 157, 347, 357611, 503, 3331, 79, 163, 1871]) else (if key < 491 then chooseDivisor n 50312195381818634995148613133650519746882753757267417951641413486906068392496620606987 [541, 19, 37, 29, 17, 563, 31, 2129, 809, 71, 761, 83, 23, 829, 8161, 401, 47, 1129, 67, 347, 16033, 89, 461, 743, 211, 101, 53, 127, 1056719, 1033, 307, 431, 32323, 79] else chooseDivisor n 341884702069233795782816840664037482888570789161308272490138469 [23, 37, 31, 41, 19, 373, 211, 8419, 113, 47, 73, 67, 157, 3931, 1549, 1181, 5647, 2999, 17, 673, 307, 29, 197, 7017233, 359])) else (if key < 494 then (if key < 493 then chooseDivisor n 118862306479645244906109378127504617264921984556651843 [17, 29, 23, 101, 17491, 151, 173, 239, 61, 113, 171427, 71, 41, 8887, 1087, 2381, 107, 316321, 257, 1381] else chooseDivisor n 10028075361761610668817711561318606835374180403627098272225553146636463987856754756921437444775419 [17, 53, 37, 139, 157, 977, 3761, 8713, 3671, 31, 73, 9839, 29209, 2447, 191, 227, 83, 593, 19, 9137, 758617, 111217, 2198003, 5783, 64927, 22811, 31859, 209179, 18793]) else (if key < 495 then chooseDivisor n 2323623268015510564740829408162678704246432508958001230956198232640615008526162122504231 [19, 37, 29, 61, 1181, 179, 1889, 6113, 127, 97, 79, 9473, 17, 593, 2339, 7823, 1291, 131, 109, 161237, 311, 467, 293, 241, 43, 552283, 461, 95189, 1327, 503, 21227] else chooseDivisor n 655221043882775403814716682815059260014637209815877677964241711 [17, 59, 701, 877, 71, 5821, 317, 733, 109, 239, 29, 769, 809, 269, 97, 67, 821, 191, 443, 23, 43, 2663, 139123, 181, 79, 37]))))

private def bucket496 (n key : ℕ) : ℕ :=
  (if key < 502 then (if key < 499 then (if key < 497 then chooseDivisor n 680224590121222880729206621280239198278360896798767804061813646247004679431621 [17, 47, 19, 31, 151, 197, 37, 599, 811, 257, 1453, 4357, 293, 1297, 71, 223, 79, 23, 59, 83, 4759, 5849, 304961, 331, 12239, 929, 107, 109, 1937071, 43] else (if key < 498 then chooseDivisor n 69167964212045743224653908044375632310458327719875333262536845455019 [19, 73, 23, 29, 67, 37, 593, 229, 179, 269, 107, 307, 157, 19469, 149, 117731, 388277, 31, 71, 17, 97, 99251, 1171, 3371, 89491, 53] else chooseDivisor n 514874583653985466031527042890765653866614484187537171 [17, 19, 29, 23, 131, 1249, 113, 83, 43, 283, 4129, 349, 73, 281, 43867, 739, 37, 118253, 18439, 31, 797, 67])) else (if key < 500 then chooseDivisor n 1441510279593079330484926621705722194525553837685795043241136774528750028393 [17, 19, 47, 37, 107, 59, 43, 157, 127, 971, 29, 62987, 137, 659, 1061, 71, 96757, 2551, 859, 521, 25169, 113, 56081, 958777, 487, 4777819] else (if key < 501 then chooseDivisor n 5848881242818734918362229679419056023403216182054000276443453747379712918473 [17, 73, 137, 19, 31, 37, 83, 101, 53, 23, 6637, 421, 67, 55819, 18517, 4523, 6121, 397, 103, 151, 79, 89, 29, 185599, 12923, 43, 233, 953118227] else chooseDivisor n 19163581498675026727935309515907647140090543299412253 [17, 59, 19, 23, 103, 373, 2731, 157, 6827, 6427, 43, 293, 41, 107, 4201, 53, 241, 109, 61, 19727, 131, 1187]))) else (if key < 505 then (if key < 503 then chooseDivisor n 116406941581923392979499561375990150377546269697914250593700379746616416143 [41, 17, 23, 53, 367, 19, 2647, 113, 1013, 617, 1283, 2357, 29, 8059, 20441, 31, 390211, 67, 620663, 43, 61, 531581, 6681581, 83, 317, 59] else (if key < 504 then chooseDivisor n 352374833242372238427746165439137592112473573388677703 [19, 17, 53, 181, 1231, 3083, 2371, 43, 163, 9497, 23, 389, 8803, 1583, 83, 463, 239, 47, 653, 29, 599, 311] else chooseDivisor n 2383125134671428783108861880865442678513850875864697630995733550537 [17, 19, 101, 31, 41, 2531, 6421, 83, 53, 3229, 71, 277, 1889, 311, 59, 23, 11083, 43, 569, 2063, 79, 25391, 1459, 1663, 263, 67, 331])) else (if key < 507 then (if key < 506 then chooseDivisor n 42735969613756285500106438968397552760698714105193708553426397 [29, 223, 211, 1117, 239, 233, 3821, 19, 131, 877, 7417, 61, 17, 5273, 7691, 89, 313, 71, 41351, 37, 271, 197, 3779, 317] else chooseDivisor n 93468003679994634127284800143724874575747663964273869025047801851807443335557673732737363 [29, 103, 73, 139, 1151, 131, 31, 1109, 389, 97, 17, 2953, 10891, 20183, 173, 3229, 279047, 16061, 47, 8933, 61, 347, 7229, 467, 15661, 101, 19, 1867, 46457, 7297253]) else (if key < 508 then chooseDivisor n 318058190665154479176004371538360154141968358095301 [19, 23, 211, 83, 16141, 1481, 109, 157, 17, 13187, 53, 43, 29, 1117, 429281, 233, 479, 5717, 307, 73] else chooseDivisor n 1 []))))

def suggestedDivisor (n : ℕ) : ℕ :=
  if n % 3 = 0 then 3 else
  if n % 5 = 0 then 5 else
  if n % 7 = 0 then 7 else
  if n % 11 = 0 then 11 else
  if n % 13 = 0 then 13 else
  let key := n % 509
  (if key < 256 then (if key < 128 then (if key < 64 then (if key < 32 then (if key < 16 then bucket0 n key else bucket16 n key) else (if key < 48 then bucket32 n key else bucket48 n key)) else (if key < 96 then (if key < 80 then bucket64 n key else bucket80 n key) else (if key < 112 then bucket96 n key else bucket112 n key))) else (if key < 192 then (if key < 160 then (if key < 144 then bucket128 n key else bucket144 n key) else (if key < 176 then bucket160 n key else bucket176 n key)) else (if key < 224 then (if key < 208 then bucket192 n key else bucket208 n key) else (if key < 240 then bucket224 n key else bucket240 n key)))) else (if key < 384 then (if key < 320 then (if key < 288 then (if key < 272 then bucket256 n key else bucket272 n key) else (if key < 304 then bucket288 n key else bucket304 n key)) else (if key < 352 then (if key < 336 then bucket320 n key else bucket336 n key) else (if key < 368 then bucket352 n key else bucket368 n key))) else (if key < 448 then (if key < 416 then (if key < 400 then bucket384 n key else bucket400 n key) else (if key < 432 then bucket416 n key else bucket432 n key)) else (if key < 480 then (if key < 464 then bucket448 n key else bucket464 n key) else (if key < 496 then bucket480 n key else bucket496 n key)))))

end Unitary625Search

/-! A search state retains the prime-product and the list of unused factors. -/

namespace Unitary625Search

def downward (X : List ℕ) : Prop :=
  ∀ x ∈ X, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ x + 1 → c ∈ X

theorem down_cons {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {p : ℕ}
    (hx : downward X) (hp : p ∈ P) (hmin : ∀ q ∈ P, q < p → q ∈ X) : downward (p :: X) := by
  intro x hxm c hc hc2 hc5 hd
  rw [List.mem_cons] at hxm
  apply List.mem_cons_of_mem
  rcases hxm with rfl | hg
  · have hcP := C.s1 c hc hc2 hc5 x hp hd
    have hcp := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hc hc2
      (C.hP x hp).1 (C.hP x hp).2 hd
    exact hmin c hcP (by have := hc.two_le; omega)
  · exact hx x hg c hc hc2 hc5 hd

theorem opens_cons {X : List ℕ} {p : ℕ}
    (hdown : downward X) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hpin : p ∉ X) (h313 : 313 ∈ X) :
    opens (p :: X) = p :: (opens X).filter (fun c => (p + 1) % c != 0) := by
  have hp313 : p ≠ 313 := fun e => hpin (e.symm ▸ h313)
  have hself : (p + 1) % p ≠ 0 := by
    rw [Nat.add_mod_left]
    have := hp.two_le
    simpa [Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hrest : X.all (fun x => (x + 1) % p != 0) = true := by
    rw [List.all_eq_true]
    intro x hx
    exact bne_iff_ne.mpr fun he => hpin (hdown x hx p hp hp2 hp5 (Nat.dvd_of_mod_eq_zero he))
  simp [opens, List.filter_filter, hp313, hself, hrest, hp.ne_one,
    Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

structure Totals where
  num : ℕ
  den : ℕ
  free : List ℕ

def totals (X : List ℕ) : Totals := ⟨succProd X, X.prod, opens X⟩

def Totals.add (r : Totals) (p : ℕ) : Totals :=
  ⟨(p + 1) * r.num, p * r.den, p :: r.free.filter (fun c => (p + 1) % c != 0)⟩

def Totals.ledger (r : Totals) : ℕ :=
  if (5 * r.num) % 625 == 0 then 0 else
  if (25 * r.num) % 625 == 0 then 1 else
  if (125 * r.num) % 625 == 0 then 2 else 3

def tooLarge (r : Totals) : Bool := 1250 * r.den ≤ 626 * r.num

def smallTail (r : Totals) (t n : ℕ) : Bool :=
  5 ≤ n && ((2^128+1) * 626 * r.num) * (n+1)^(t+1)
    < (2^128 * 1250 * r.den) * (n-1)^t * (n-3)

def nextThreshold (r : Totals) (N : ℕ) : ℕ :=
  max N (626 * r.num / (1250 * r.den - 626 * r.num) + 1)

def lastThreshold (r : Totals) (t N : ℕ) : ℕ :=
  let a := 2^128 * 1250 * r.den
  max 5 (max N ((2*t+4) * a / (a - (2^128+1)*626*r.num) + 1))

theorem smallTail_eq (X : List ℕ) (n : ℕ) :
    smallTail (totals X) ((totals X).free.length + (totals X).ledger) n = lowOk X n := by
  simp only [lowOk, smallTail, totals, Totals.ledger, ledgerLeft]
  rfl

theorem tooLarge_eq (X : List ℕ) : tooLarge (totals X) = upOk X := rfl
theorem nextThreshold_eq (X : List ℕ) (N : ℕ) : nextThreshold (totals X) N = jump X N := rfl

theorem lastThreshold_eq (X : List ℕ) (N : ℕ) :
    lastThreshold (totals X) ((totals X).free.length + (totals X).ledger) N = cutoff X N := rfl

theorem totals_cons {X : List ℕ} {p : ℕ} (hdown : downward X)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpin : p ∉ X) (h313 : 313 ∈ X) :
    totals (p :: X) = (totals X).add p := by
  simp [totals, Totals.add, List.prod_cons, succProd, opens_cons hdown hp hp2 hp5 hpin h313]

def possibilities (r : Totals) (N B : ℕ) : List ℕ :=
  (subProds r.free).flatMap fun d =>
    if 2 * d > B then [] else
    (List.range (r.ledger + 1)).flatMap fun j =>
      (powerCandidates (5 ^ j * d) N B).filter fun p =>
        decide (N ≤ p ∧ p < B ∧ p ≠ 5 ∧ p ≠ 79 ∧ p ≠ 157 ∧ p ≠ 313) &&
          !composite suggestedDivisor p

theorem least_mem_possibilities {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N B p : ℕ}
    (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup) (hp : p ∈ P) (hpX : p ∉ X)
    (hmin : ∀ c ∈ P, c < p → c ∈ X) (hN : N ≤ p) (hB : p < B) (hp5 : p ≠ 5)
    (hc : 79 ∈ X ∧ 157 ∈ X ∧ 313 ∈ X) :
    p ∈ possibilities (totals X) N B := by
  obtain ⟨d, hd, j, hj, hledger, i, hi, h⟩ := least_shape C hXP hXn hp hpX hmin
  have hj' : j ≤ (totals X).ledger := by
    change j ≤ ledgerLeft X
    unfold ledgerLeft
    split_ifs with h1 h2 h3
    · by_contra! hbad
      exact hledger (pow_mul_dvd (by omega : 1 ≤ j) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)))
    · by_contra! hbad
      exact hledger (pow_mul_dvd (by omega : 2 ≤ j) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)))
    · by_contra! hbad
      exact hledger (pow_mul_dvd (by omega : 3 ≤ j) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3)))
    · omega
  have hdB : ¬ 2 * d > B := by
    have hi2 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    have hj1 : 1 ≤ 5 ^ j := Nat.one_le_pow _ _ (by decide)
    have := Nat.mul_le_mul hi2 (Nat.le_mul_of_pos_left d (by omega : 0 < 5 ^ j))
    omega
  have hn79 : p ≠ 79 := fun e => hpX (e.symm ▸ hc.1)
  have hn157 : p ≠ 157 := fun e => hpX (e.symm ▸ hc.2.1)
  have hn313 : p ≠ 313 := fun e => hpX (e.symm ▸ hc.2.2)
  apply List.mem_flatMap.mpr
  refine ⟨d, hd, ?_⟩
  simp only [hdB, if_false]
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    prime_passes (C.hP p hp).1, and_true]
  exact ⟨mem_powerCandidates (by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h; omega)
    hi hN hB h, hN, hB, hp5, hn79, hn157, hn313⟩

def fastAudit : ℕ → Totals → ℕ → Bool
  | 0, r, N => tooLarge r || smallTail r (r.free.length + r.ledger) N
  | k + 1, r, N =>
    let t := r.free.length + r.ledger
    let J := nextThreshold r N
    let B := lastThreshold r t J
    tooLarge r || smallTail r t J ||
      (smallTail r t B && (possibilities r J B).all
        (fun p => smallTail r t p || fastAudit k (r.add p) (p + 1)))

theorem fast_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (h5 : 5 ∉ P) :
    ∀ k X N, fastAudit k (totals X) N = true → St P X [] N → downward X →
      (79 ∈ X ∧ 157 ∈ X ∧ 313 ∈ X) → False
  | 0, X, N, hg, h, _, _ => by
    simp only [fastAudit, tooLarge_eq, smallTail_eq, nextThreshold_eq, lastThreshold_eq, Bool.or_eq_true] at hg
    rcases hg with hu | hl
    · exact up_kill C h hu
    · exact low_kill C h hl
  | k + 1, X, N, hg, h, hw, hbase => by
    simp only [fastAudit, tooLarge_eq, smallTail_eq, nextThreshold_eq, lastThreshold_eq, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at hg
    have hj := jump_sound C h
    rcases hg with (hu | hl) | ⟨hcut, hall⟩
    · exact up_kill C h hu
    · exact low_kill C hj hl
    let B := cutoff X (jump X N)
    by_cases hb : ∀ p ∈ P, p < B → p ∈ X
    · exact low_kill C ⟨h.1, h.2.1, h.2.2.1, hb⟩ hcut
    push Not at hb
    obtain ⟨q, hqP, hqB, hqX⟩ := hb
    let Q := P.filter (fun p => p ∉ X)
    have hq : q ∈ Q := Finset.mem_filter.mpr ⟨hqP, hqX⟩
    have hne : Q.Nonempty := ⟨q, hq⟩
    let p := Q.min' hne
    have hpQ : p ∈ Q := Finset.min'_mem Q hne
    obtain ⟨hpP, hpX⟩ := Finset.mem_filter.mp hpQ
    have hmin : ∀ c ∈ P, c < p → c ∈ X := by
      intro c hc hcp
      by_contra hcX
      exact (not_le_of_gt hcp) (Finset.min'_le Q c (Finset.mem_filter.mpr ⟨hc, hcX⟩))
    have hpB : p < B := (Finset.min'_le Q q hq).trans_lt hqB
    have hJ : jump X N ≤ p := by by_contra! hh; exact hpX (hj.2.2.2 p hpP hh)
    have hp5 : p ≠ 5 := fun he => h5 (he ▸ hpP)
    have hpIn := least_mem_possibilities C h.1 h.2.1 hpP hpX hmin hJ hpB hp5 hbase
    have hsp : St P X [] p := ⟨h.1, h.2.1, h.2.2.1, hmin⟩
    rcases hall p hpIn with hl | ht
    · exact low_kill C hsp hl
    · rw [← totals_cons hw (C.hP p hpP).1 (C.hP p hpP).2 hp5 hpX hbase.2.2] at ht
      refine fast_sound C h5 k (p :: X) (p + 1) ht ?_ (down_cons C hw hpP hmin) ?_
      swap
      · exact ⟨List.mem_cons_of_mem _ hbase.1, List.mem_cons_of_mem _ hbase.2.1,
          List.mem_cons_of_mem _ hbase.2.2⟩
      have hin := incl hsp hpP hpX
      refine ⟨hin.1, hin.2.1, hin.2.2.1, fun x hx hxp => ?_⟩
      by_cases hxp' : x = p
      · simp [hxp']
      · exact List.mem_cons_of_mem _ (hmin x hx (by omega))

def heavyCases (k : ℕ) (r : Totals) : List ℕ → Prop
  | [] => True
  | p :: ps => fastAudit k (r.add p) (p + 1) = true ∧ heavyCases k r ps

theorem heavy_mem {k : ℕ} {r : Totals} : ∀ {ps : List ℕ}, heavyCases k r ps →
    ∀ p ∈ ps, fastAudit k (r.add p) (p + 1) = true
  | [], _, _, h => (List.not_mem_nil h).elim
  | _ :: _, hs, p, hp => by
    rcases List.mem_cons.mp hp with rfl | h
    · exact hs.1
    · exact heavy_mem hs.2 p h

def cutAudit (k : ℕ) (r : Totals) (N : ℕ) (heavy : List ℕ) : Bool :=
  let t := r.free.length + r.ledger
  let J := nextThreshold r N
  let B := lastThreshold r t J
  tooLarge r || smallTail r t J ||
    (smallTail r t B && (possibilities r J B).all (fun p =>
      smallTail r t p || heavy.contains p || fastAudit k (r.add p) (p + 1)))

theorem combine {k N : ℕ} {r : Totals} {heavy : List ℕ}
    (h : cutAudit k r N heavy = true) (hh : heavyCases k r heavy) :
    fastAudit (k + 1) r N = true := by
  simp only [cutAudit, fastAudit, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
  rcases h with h | ⟨hc, ha⟩
  · exact Or.inl h
  · refine Or.inr ⟨hc, fun p hp => ?_⟩
    rcases ha p hp with (hl | hmem) | hn
    · exact Or.inl hl
    · exact Or.inr (heavy_mem hh p (List.contains_iff_mem.mp hmem))
    · exact Or.inr hn

end Unitary625Search

/-! A table names the roots of independently checkable subtrees. -/
namespace Unitary625Search

structure Row where
  parent : ℕ
  prime : ℕ
  firstChild : ℕ
  childCount : ℕ
  depth : ℕ

def snapshot (rows : ℕ → Row) : ℕ → ℕ → Totals × ℕ
  | 0, _ => (totals [79,157,313], 3)
  | k+1, i =>
    let v := rows i
    ((snapshot rows k v.parent).1.add v.prime, v.prime + 1)

def childIds (r : Row) : List ℕ := (List.range r.childCount).map (fun n => r.firstChild + n)

def blockOk (rows : ℕ → Row) (size i : ℕ) : Bool :=
  let v := rows i
  let s := snapshot rows v.depth i
  let ids := childIds v
  decide (v.depth < 42) &&
    (ids.all fun j => decide (j < size ∧ (rows j).parent = i ∧ (rows j).depth = v.depth + 1)) &&
    cutAudit (42 - v.depth - 1) s.1 s.2 (ids.map fun j => (rows j).prime)

theorem heavy_of_children {k : ℕ} {r : Totals} (primeAt : ℕ → ℕ) :
    ∀ (ids : List ℕ),
    (∀ j ∈ ids, fastAudit k (r.add (primeAt j)) (primeAt j + 1) = true) →
    heavyCases k r (ids.map primeAt)
  | [], _ => trivial
  | j :: js, h => ⟨h j List.mem_cons_self,
    heavy_of_children primeAt js (fun a ha => h a (List.mem_cons_of_mem j ha))⟩

theorem blocks_sound (rows : ℕ → Row) (size : ℕ) (allRows : ∀ i < size, blockOk rows size i = true)
    (hsize : 0 < size) (hroot : (rows 0).depth = 0) :
    fastAudit 42 (totals [79,157,313]) 3 = true := by
  have proof : ∀ k i, i < size → 42 - (rows i).depth = k →
      fastAudit k (snapshot rows (rows i).depth i).1 (snapshot rows (rows i).depth i).2 = true := by
    intro k
    induction k with
    | zero =>
      intro i hi he
      have h := allRows i hi
      have hd : (rows i).depth < 42 := of_decide_eq_true
        ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1)
      omega
    | succ k ih =>
      intro i hi he
      have h := allRows i hi
      simp only [blockOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨hd, hedges⟩, hcomp⟩ := h
      apply combine (heavy := (childIds (rows i)).map (fun j => (rows j).prime))
      · have hk : 42 - (rows i).depth - 1 = k := by omega
        rwa [hk] at hcomp
      · apply heavy_of_children
        intro j hj
        obtain ⟨hsizej, hparent, hdep⟩ := hedges j hj
        have hres := ih j hsizej (by omega)
        rw [hdep, snapshot, hparent] at hres
        exact hres
  have h := proof 42 0 hsize (by simp only [hroot, Nat.sub_zero])
  simpa only [hroot, snapshot] using h

end Unitary625Search

namespace Unitary625Search

private def decodePage (i parentBase childBase depthBase a b c d e blob : Nat) : Row :=
  let x := blob >>> ((i % 32) * (a+b+c+d+e))
  ⟨parentBase + x % (2^a), (x >>> a) % (2^b),
   childBase + (x >>> (a+b)) % (2^c), (x >>> (a+b+c)) % (2^d),
   depthBase + (x >>> (a+b+c+d)) % (2^e)⟩

def table (i : Nat) : Row :=
  (if i < 3520 then (if i < 1760 then (if i < 864 then (if i < 416 then (if i < 192 then (if i < 96 then (if i < 32 then decodePage i 0 1 0 5 6 6 3 3 326401990519848835033777089125834068483015279145153044867673515267033933954234057954407377581410189713527572562447747693160444843012734416191203432426353732144384373306326175328292712323435124138314083019028043688507998208 else (if i < 64 then decodePage i 20 52 7 4 11 7 4 1 63526465258804523489591249506124987221404749346761593552184168130582758394105064181425070663540699728769767972425164094738325591202255203637314333880274862402069773996833720814746545648280031155388261687926629004572704320808434984284436790882521181053763200496 else decodePage i 34 119 8 5 12 6 4 1 294850588246787144852416028365531197496708529166767274914926335355057811864487645243723155974272505702503393994436924948394199370551878569471849734373099218240451946286812806587436159932338663969946147913176221782440222143044265413908718321659753001079016656422200966112)) else (if i < 128 then decodePage i 52 175 9 5 13 6 3 0 25562320594445317079367966983796621357164118285705490191031664438950447573508820552267936326704417441822044133548972361000491632477298330627927985961408774642272452994266043282850882776376634035927547700662459299901924830441608592420585416533263468224095231968 else (if i < 160 then decodePage i 72 218 9 4 13 7 4 1 1174379827862390496110454831055734786487606377115578463432140503168269235529209901860604530075745065039510819299577294675533110118515626726664678825712069395744793349266100891448491104996032514853132671476102736123872336911804312075496717202881220663845360551806949400748062978704 else decodePage i 85 289 10 5 13 6 3 0 25217503494044403795833562366418101116575782696130210883961438219160934197817333405771127622837481159340912134503651613575236710271871213407117855725099381406202155311350154856517384578320189798603348811662818605980614292972121689834784752482660590180045446048))) else (if i < 288 then (if i < 224 then decodePage i 106 330 10 5 18 6 3 0 11588408203779456756997378626205362878819664409740281772864017466770857310757410911053567905169928280415766028161466140983920979934526686484968089790583605047184862784383202648650394644863912934778463974111029184167053200384676013468686134578498112619977400827602567546547003115521095191944186073775838649312 else (if i < 256 then decodePage i 134 363 10 4 15 7 4 1 23055760117467814941903389049647908088474779754936927068616948827835694885222107006929801094191767732860282378843774769345746145836181895018694503949568732569545011447934191913001624248061433020342307175932634974759128016601725366848189889894392652260211766099312351993182071804416680134238275659760 else decodePage i 148 444 11 4 17 7 4 0 5996119013881946534869209431281198432974653147741001737222587679603935286082401814476429658899818658732399626380576764433948384082688114776696759712895346346056773458279946840243267311142615013855694566277268178922613350191445374599881735357877048676208745172700358095161696511486879607109145835807776767984)) else (if i < 352 then (if i < 320 then decodePage i 158 512 11 5 14 6 2 0 49592710008941818537221807968193240764130687424712761313923084599918860386919470233328881430701917203588548096769148449756703735658617843284220790346309341719432157004298597386728467252199638457598504505058115089160096036184385143519270837863631500032533069792 else decodePage i 179 552 11 5 20 6 2 0 109330944273365700543816014885448098480728820774138910233402134091387762743980376100184657338223213179769432447823264134278941235650088291322236364820641369634695462113641594008946380105467550758131787952202337844098386813458291407759960696136549239167058637495573131893744346429940093092390871485326716256798231359456) else (if i < 384 then decodePage i 206 588 11 5 18 6 3 0 14047091932960541513491006217088095635808644163432693025488703250007863056368745567506801569458831255326977009548718127289360416918312455988990911867747824390325351500480749279158976852464941768152810437677161073844287408322706638139384258864573936688314080391166703372602729750612179388556788690313497541600 else decodePage i 235 628 11 4 17 7 4 1 617148916078275810679581230776473009201892670953089900828342978296975658853391971093651604097193316389784021259129812375762075218869979220628063752584483059107787637356303111054316947360169179344515602154513970599350758442370189906592179178860424375574328463783783036728891980838045234960114952722902412564956490763760)))) else (if i < 640 then (if i < 512 then (if i < 448 then decodePage i 250 710 12 4 19 6 3 0 153097223276566032547734157420651511645709382537172827350114615898362548781233037252680912969059512904666805331879048136873665938835052499104038643543457491375636756173409193265134008730266926909305610459145243204817770157758574382374965084357374313276553167410571639250157579838855570790249908530679918297072 else (if i < 480 then decodePage i 261 768 12 4 18 6 3 0 9568435033946482196781124496382699894317128816621137454210071009676212144930436221160608542520192219521661165899511741122852883176008148212148557520703105001099847219819644467521101999353543342699528062147377689438062520311143712730283605626520603228664035817035009758194321917816416495322649815536 else decodePage i 270 822 12 4 18 6 3 0 3622529977604624580031720290202729207029388319827173303431005969513472204225403761780848528753996190790161500971062683397401130765679753659265446741286010456662935333746917396011173040986581898349987853814307476010485461239326569472591100765238258142290377075193490314997151292890589769714312216560)) else (if i < 576 then (if i < 544 then decodePage i 288 866 12 5 17 6 3 0 8915462208868279855819359382516805801580113119201535686866399826551554310185252708192067779431134075041101419141678265723775547910344042078657383485714446187536310131137058193921500368491245835768285423240717219053478238811101699187244238827520377187013382318233029477476778436061535471560563359648 else decodePage i 315 912 12 5 18 6 3 0 60754599313194846712590085932157509463595076123109303131526963946251722920096067429066893661960566380502527284468607629566225498037137115186300407525713483136548538159679144359568326697249515329829078250490677185243406203380423622387974309758788200039007808689099316152909280170580846841631193505731950411744) else (if i < 608 then decodePage i 339 959 12 5 22 6 3 0 42653411979790675516614922622401130132025752245596441054947540534478816006780851732084724902687025072888050374177515561438487227934445002566494558483402254283605795044162374171842656003963903561462441473896670101131408511367037189652482363294399927333115040915211189795626940444774457224767771578780994127791023480114298406103750480183516109209504 else decodePage i 370 1001 12 5 14 6 4 1 5441642402889664713661817958027037792083535161079199128143825351907301101870359653202507240379249641686306260353814464370294870101256130973330640471422566308382078730089433026010050494817260377750929659983929091515600874371746543620955857173642006082772566063624323651732137655758525347424))) else (if i < 736 then (if i < 672 then decodePage i 388 1057 13 4 19 7 4 0 108511146904989444406361212234657706300637009331389967923428385891063328259944432772276757082077996049382604129841606779708516763445205242532535021828347774101208646654175745890583308481446039706295136727097348911712208519693106920393884003960747360795248179442979945541389715353941249427355420292146354601900151078423883808752 else (if i < 704 then decodePage i 401 1124 13 4 20 6 4 0 589857091431047215943485141322226568233363140491838158924857595841398445342143310340976813788411769609613407953427789006860863713634200893981563098575345020381992202008235216537286846544661059842420582723096998067500947676595705252778027471592428603499306827760316401614009286270623763385093414913298143491420508944632593379184 else decodePage i 415 1180 13 3 20 5 2 0 2227253918526179339819440206185594280608592288650140252933738501572433028793245825621148800575858641469390800861576693754214154421423393059230363884308119397707481337157164064687386249760536652465133334437183494088018282586193845257601517034361761660713098720478650592720633109620923039736)) else (if i < 800 then (if i < 768 then decodePage i 422 1209 13 5 20 6 4 0 601562825218470289791397237611350280133411634569808217869916650867632229235492727732726353307046610990233208356657647065512514600799913308314118636280969487505571713337879783491025651552475054692491663576105492475447387556872776590182975888406879457564254652717634460085663226837971312253545638282117872618056502169106558926641799626720 else decodePage i 448 1252 13 5 18 6 3 0 57972593214110527422011219027689457687064046966666918853759709552265826854147922405923122145271796020017115068376171428081928258258332463354538386158872674695915261754743580235524106750097149341480227269307565362159966722721642587489172251399222108925709354182022105711312088273785547485729541285903838586784) else (if i < 832 then decodePage i 470 1291 13 4 19 6 3 0 58334251849641818352923299041097809277861268984245305812708061057262907564942872552624888077096289595480050746817218599731551674892883400734446047409175803254347628916749872009434744176458117219347000882389330307413449879781159378405292937434357984377029244499238677076071314208910682679500427599677380750320 else decodePage i 485 1331 13 5 19 5 3 0 21808063182086838662336176208038541900261536579378340774270393861872293309356828295238552271726827192805642849768647108537899858234025775420226617522048676398847362752795843598650581885842153038746343917133866910363934777874577674315272086187360071966686607535462632744724318123265657526739434485855495307168))))) else (if i < 1312 then (if i < 1088 then (if i < 960 then (if i < 896 then decodePage i 503 1362 13 5 18 6 3 0 35112908415140841575956389017996362657745350806627099811015576762048405445703893161738174963241585166321252692276322529403442350078130688147698871004122711328586715428930790858625037304203829344295219928396704049426134917533738327379823555138568105852360558058258591032779476985007199471319862348876951257056 else (if i < 928 then decodePage i 534 1399 13 5 18 6 3 0 34068829884007014093164282683299438714033335251755399725297541010791265988737301761103497472440736274931561902626499731998502080172838977851026111000632476384723890225870203077970749884811556640161873120890260496084091408509367681393029470768065276226175389784231949292846294859769706984430216172651470173792 else decodePage i 553 1433 13 5 19 6 2 0 68141732306197798265467976258520132949214817424753193021338211210263367381150638140954955733261736015106595617383292429205490172913890567238393893307808686319582371374913911375778466692060042375176797897854186468847890678454905122149585372784256943627987447518609262325619346876966389761971322142414529101792)) else (if i < 1024 then (if i < 992 then decodePage i 577 1467 13 5 23 5 2 0 6898937027883196835640257573762433136496597617017382604735750149289708180458789344110243081253701996001521733354172671522182560249413752021850523081490498640749178618157210002684034482082107856262039713382527750287262869842302930793876341530278504728353203292381464171074989076897879636650068471564706499262300669762727344469467625782240 else decodePage i 604 1498 13 5 15 6 2 0 200765942412141377132220925210594183094460607406394931434595898676394772567556172464468794704963909724642331719238919515087473108553574922013360191192188512866816223151752263713483775716193747270616845966210347999179064565467531806087225270340779153090697192887347527648) else (if i < 1056 then decodePage i 625 1532 13 4 18 6 3 1 99740966079647523116569451323579958514751440326438030809569582334502753441372362140228550600893925617672507424451795289592118605115748348534684493682259873720484315912847643256187350333863074229200946435292629928952504509043009279294503192810491065540180315343056518801279674832768561790027190530352131236016 else decodePage i 639 1588 14 4 18 6 3 0 5217887332143897735114373306921162742228527823377836464400774413546993018507434969671149547713975315117170686359708999418374777871558807467847075494467793844586372787154809140218758275476501495823191198407836059947235673806818830693781649584213348553920327867286354358420804545431109890960355679728))) else (if i < 1184 then (if i < 1120 then decodePage i 648 1651 14 5 17 6 3 0 3195559647997226888500832392291668460343004751618122464846478855829968427781720049597862520913155699924784831058311758765189481668471656799373688546106890310694889241618073036914139620903722740333320978682283738306713018395501456212392163316927437751950836891373806422066796870373626431033223988768 else (if i < 1152 then decodePage i 669 1690 14 5 21 7 4 0 41383547375936088054184167616431435734278831439305070594086485831338588925973257330442136400868421229174609880067744272126769219084780907935962356849643756733977672780635865645148500879167447749206087214283590861124487228115533228251418368520620343768245534735209318710945945144383941527069199162574448042245658612941898408154282989918009782779229078188000 else decodePage i 691 1758 14 5 22 6 3 0 57602946067676464722653437912534378162804138444987236886469987599887028890565950572521677559844904481171579241577186425496420797532469588250489124458693528740652267759931315148265017248710959333879967835365832021644335003510702652481499355831394651133195423936267041478904354710647939331051626058699859301446497697300134160949715898016811175624672)) else (if i < 1248 then (if i < 1216 then decodePage i 710 1799 14 6 22 6 3 0 16443682890360124234610939843784115469166471394310329788753414027556106228685546649490312032721123028631433242156721775508094351245170141810490459593013080574668817376918820617800668211589530506025495746195868637716756098020020620229556944473843474644745975003092566266499503375246187012302976928348478439584592760965630254878368535738370531047347912175424 else decodePage i 745 1831 14 5 22 6 4 0 27469095964644465085524767626973791772540239591047766762379345521033401290774744811162278034099582300545227843818714000280832267453166153237200245448193905476114282527107258604230939710963460650961176524737775426585607945394445241758669470191860304364010344585066906081154436144726420120787822404784431322984366967943275231105104430503722790591726526708000) else (if i < 1280 then decodePage i 764 1875 14 5 20 6 2 0 293791080338870320998516996651315971529329284221875196085644958789152421338312677159694947433888312470696586489960189389881777826318373522693513630124796913238152937988140452529750419196517131745824163820593597193373402278959997352221957590929033810186242825841942681670809500132145607359087165313895674693997603847136 else decodePage i 787 1909 14 5 20 5 3 0 175306662092703047988913947650033877713933364206052820001031224571314846766278277577275134384527487146349365351052969317181327377621526741694216082666854453888808410184797404803187607652717029312992187920626684575676793943105787778840256319816475643641041162332895999276239180591937670370351075733529591755028431895520)))) else (if i < 1536 then (if i < 1408 then (if i < 1344 then decodePage i 815 1936 14 5 21 6 3 0 899777771725059565290582892006154401191983286780218195146943057991629357570975679017250127510826765780530882509108883634654047681908483718818937233809943759876585812565423291298295483679626357347970132683779785467503530370909834553463213744607283950543371925097754561976083056625860241853109690160623321373317220394051629273882636582880 else (if i < 1376 then decodePage i 841 1968 14 6 20 6 3 0 6595736984035409010701371513528865666072880868639068738483056373158398592325457430988621840861987471225492883913314893569154262967609058299405090939120455360799697628764398699115541481051842275129146124523417729804040243339252438383049912050826053313427835703912078884941312487955610456898386121601000375332248615499359304634642120826816 else decodePage i 876 2016 14 5 19 6 3 0 246019660772180430212058956328931130826147157167293092610483983600085541417657386114552745113831775326102332567072049690287495297923298314611052788599163767577965425823977823331102562447026504312563233445334246096314261730610402805147572866256949140641929281058903264180299638979981730159411650899246002284010326720480)) else (if i < 1472 then (if i < 1440 then decodePage i 903 2053 14 5 19 6 3 0 52388954098129290404643844777470569709893834763995550099246343293565365678453635817676704049993856690141085523357787502133680344731597537280971000196402995394870009508645698104356539847327866682575172919457940379432012758288058423767902019385924947274404647230622923400684420468299006408815281682808346754735562883040 else decodePage i 934 2087 14 5 21 5 2 0 344062697946191688801191433026583712153629530673966401070690223531706501110642966380015256450263977443319686860893124851273770430720128800990596818821291500178006869275924022550931868077277490385414831281284366576080846043286866067968473044759537492486109729671864878213829387737639983205684423999594749780041643589344) else (if i < 1504 then decodePage i 966 2113 14 5 23 6 3 0 118538118934614312247566617251169104677729950331707674856559426703812610564204698255335668823749638963026215174910592574261263530515270022858914337350565495222379322085656834754968309221988830178030104409139061652532180692057464748394413329516430352110812169907607042624125351475817051497831317333121703427643404194951910782777698166976174160588725226307552 else decodePage i 994 2155 14 6 19 5 3 0 93923544178181881175048789879503470674939757362438171861272128309028964603610132733622435324897468257134721216069316006674730668253285873779948646903082761332677276940215336481165308952519215887051490236189100459123794627406507035913993428401575899749786555256566532279260952277636041275884393855913042241396127808960))) else (if i < 1632 then (if i < 1568 then decodePage i 1028 2186 14 4 19 6 3 1 471036709327443722493530737531042720040516673385865431762478865542587014602170512369806118570239928839825894209460899565406395690089947567236254121161109872251414076606380129632867184254719865632375724626198602869536896137475398155406272415702300637313373974844568904026722499675711536443352959604055793793819448705008 else (if i < 1600 then decodePage i 1042 2235 15 5 19 6 3 0 163101170610472390265996459555964844732333643625892541121829496238714803525176693702313914021497771401596395963512481982440494756295280299457118193891893612813769413319829981342784343019425514577257450567007460870833220206992432980996134230368826541337548617582276293749600021561312455063840974469158826392934199726304 else decodePage i 1061 2280 15 4 20 6 3 0 258235667647654166663963368649183527051018916390456268433510557381024967407653631745730819066192967290450321172876883714035325741476821064677424685562258919900387208564602156462955992325077390831077138667683947651352646418178748324304700157164712032753259900309944415341848141759672239790568478468392641096097735689744)) else (if i < 1696 then (if i < 1664 then decodePage i 1076 2325 15 5 19 5 3 0 155909431085904148005206658079665954266115792150484338839733266979280614677436407153454245033702146684668742944879386163044301970853005517613487530390492096999824542126292868478906434838795537585634162659136369726047295390086962887725896146832053560070798885282055441966125756358708719824797038523473943592928 else decodePage i 1103 2361 15 5 19 6 3 0 162865543375724160825117769890524434477305660911076632663168216027058465407602201702260312427349000143351297501129451328482381185615563554041693260426829313354337913250311187899658859232938185681213597723823350417417798061731554569318789873178957750458312034771600920994660934687938403743218020016046231613150318597792) else (if i < 1728 then decodePage i 1124 2405 15 5 21 6 4 0 2461526419372045080063364333299161685581211600921844580245040612999363458015361198956290689607628360531465787137607143670929626588950753697479091073701389894230458028273198178157165412469864971600310287313572712216976056525984856621129584036213960704965169803549480928901369929303729143684098059548834032772997767431661154552427614677389040532448 else decodePage i 1143 2446 15 4 25 6 3 0 493821652539167717669651093227774775518619598318514719345534132077315949453629654571370043639561380172849656988570099905969143476092323991482990331049867076664087698838641137978679953162998400374477862608697736088418355958110693002009735993635909228381680202123946470974585797731637999659251970466993862301439923169997522916964731021747199079079871396346737529446384)))))) else (if i < 2624 then (if i < 2176 then (if i < 1952 then (if i < 1856 then (if i < 1792 then decodePage i 1154 2481 15 5 25 5 2 0 59589614388275886436426394000236116183513410124766621052949013564662862571472501630653327528872904873416014007648574973862264028923798917645125156233984661733876135463518171489007836448149102906601342468194587039715349225745111568957431500277586284087220365073305095931926474568873198991995941012947332357532470389441121108562735334067111107561831793983456 else (if i < 1824 then decodePage i 1183 2510 15 5 26 6 3 0 1479611785854900021761412575689957333154069380194038707759612142592536551788651535453361901383795244519001681393793411859376368809483315918646275730957972769300730073099097068784522338407212584889008351882037056680630046776078512374420601362434674515687314219548480095111226673088758021719398908125521553144799563087542200021403510456167554987614787514027920397048326552140251077278688 else decodePage i 1206 2546 15 5 24 6 3 0 238136682590530513133026966989530062307796498098128692903069948008490003987633431078510389081703924499861146035080096064702542673219225355210755778095297914504823237076259742425176558824595527236160726960315654582872902264836386706596022729672893425750504123133703779651763421676956817844097286794491835237155227053628202418547778814587672244491488778191911876820896)) else (if i < 1888 then decodePage i 1231 2591 15 5 22 6 3 0 12559574106214164920240642879110924870206433328143351998754392451423837782969972937980662665075142004190866138782962871702977474146417556248711587150547413977353031976580924913406918677179011709575049736938158895129339280375201201150785236369113503516738508521557004294244018892369134251001675344417513121478761808538506525101195432122339454615456 else (if i < 1920 then decodePage i 1260 2633 15 6 22 5 2 0 3456163428332614504326273881058250636334825572508772997574268908806925020136045071032445039321936217521542815549268341051320693594332616565335408361223092583800058281559234877496858293443074333374652040511861113050354113628568778281498872543269066086904154938145554694710857830882200733149867886306040379377657161434594838963339252465600 else decodePage i 1293 2664 15 6 24 5 2 0 45175550441213308509798294190904704356586940208653274423570923937539749837285660835469059984934619198552821786004145915814593111246662259326419132039395471566270573707663436704747002140931572848222239517193074407379008074329437309473079259381410832316550302508955548268099920887770315133933144620830172337981704418573117670788134799903267419551750909067200))) else (if i < 2048 then (if i < 1984 then decodePage i 1335 2686 15 5 31 5 3 0 498393737307050944923884222667264781637926814604462535465149977089478070595336548835908749540659288458938645075975967067334351667281364265931935319769685201241594367635306177913313209577301249653156366398354841170344847075517107665754253562911988643342636310494394022185627426525331547346519136142824506548703982699530137285365041595281461171751379880990652793906956170380853021831737564688466759185197020302114308544331744 else (if i < 2016 then decodePage i 1363 2704 15 4 19 6 3 0 35813417761877811543340173184052124760140016002043847052820159490905931856396696803131551581998624952451493889639793686679147046133618785202727054026571273870698798300233031721505043481431925465306068378725954522872942196905588332001488280922881385180786577920004859289778052657653570575747756218250000596976 else decodePage i 1376 2742 15 5 22 6 2 0 5897450019921120075369128505252437526974422391107074348193632014285990080805595297477937747101919885528362124616012634525392091304697625644881629744236175423954500590144493710324446497372554154607596567681952924454211120378420283106907991311255082726637499322600050096234132368033493285350626200100048964940456475941335360034484038664160)) else (if i < 2112 then (if i < 2080 then decodePage i 1404 2785 15 5 23 5 2 0 6455449163632912256264856150076979895622309809341005881507569744808857446644561613955191152855537112972781139489792762280171920351581648967057489000793407795663455425498208224536082329130166044488570236702409157907603349985171246638630792837473199699056412260272749639644619300255841540322954179790134404871314517665107651354224236855072 else decodePage i 1434 2812 15 6 22 5 2 0 2896544435806079984353256728562702370419938491315383589037486122739494454002207748068253763356888717996250121137274995987527876235456710531676075489693393458132817381406095205990249437367839329399254510096071178461214592964396600294502773866715518707820975299336065831798271740915495324067780092072204122140112788635709689625702186438592) else (if i < 2144 then decodePage i 1471 2838 15 5 23 5 2 0 2785272205368050329177324718459899210641072585840044991203700389280519440605806965311098033818626791197102127938390102937680453419304810414390795170567741342645919078153630017131793639271700628319970459443136650020678499790010175502992036910220883847025751095119155145063880568854561032622933828248464698712467853669430466778443223662560 else decodePage i 1500 2863 15 5 17 6 2 0 1600688238950542039419265492668319016388274660378752960621805958725385229601772279445993797268433462895664473876539655501243788425972499665771503768158881120036651527127366408301166218786803351387737142331961725517243586013921810828351351868230866767597465257298771450943461337603034840992)))) else (if i < 2400 then (if i < 2272 then (if i < 2208 then decodePage i 1524 2905 15 5 20 6 3 1 7736867993102531259141755236914890948470365777548752525011778621291439680612404444460200748830643773175929926160596123205624236265741526094230076051950170135668739475911645237624015303794330256584388457169180569154627849397296104831132576906275633809647872413334048466742996430590460323091519560835969425630399679250095510205087225130976 else (if i < 2240 then decodePage i 1548 2949 16 5 22 5 3 0 1682546456188152099214029934046317522847919818492114571605737989651358174429856692993675707333776752330312791727010543532099416422674577284631808384461618459274526386565876004385826705215134944222777728083094419451216286399157327540141783425121690179426042630639061384093990281268415363099624667855290303086527596669281029396493749976032 else decodePage i 1571 2979 16 5 20 6 2 0 99710104353423702677090560362697080751493811032559858815554888094095967318731386992811076892724881449413788336731019054906155404105970693994459955867566449188116599183602064834657043454238345828024460110872410209915601692713285762927752145667634944706680816670250017388667064012622691024967887228652862439031080222688)) else (if i < 2336 then (if i < 2304 then decodePage i 1594 3012 16 5 19 6 3 0 73008752584913751309287842988433159414997368031835667132587794731593075158754721592292800688201209131214757901489040159581817535331949900832709716299250707487432558889096766961774469740786622886780872222387622756063065020001150039823908411839283470872328067366653167885442435959736010627218050834733346565881189629920 else decodePage i 1616 3060 16 5 20 5 2 0 129294228696056508664496394133437315423763178672401398964991907029986054399068625941785663415775529845594764394315315634033512338987338495634759009018520482899504371167217702969677572225986703451142929127293035354932374353546716652239452959598900800783071079616496844555804691545906176720009635881328423468000) else (if i < 2368 then decodePage i 1640 3090 16 5 20 6 3 0 654973690388999530901402398618698063790933429931296022586992872321466607418654489744894584852643996642380829882986850899659427548484069932524801349766156284309081204742545572978100141515490244491847914997850237599362364917081641594544332883405770726615932524481904614744012903229834119103350513384575159117210777812683978440672 else decodePage i 1666 3128 16 5 19 6 2 0 68115716108532085915969216701883555660101294901472950772946889614319424983012759021362675838590839408729506882299272173771060185853455790165086788681047774886102591228229361421503670767139533790336705687631863462576194191468936175875369483681189460367728945322498489068344183622449854690016451997396479662816))) else (if i < 2496 then (if i < 2432 then decodePage i 1690 3161 16 5 25 6 5 0 2581044578431381675487474353487801928205262065924434808497905324401564598133399876463507091898031246334998442190259961741846606922662681356364380897848928212631050129954477408200046728866715819961350111073837297401866137016258341164385422701939887488730394270556712166434326439404841899807308040709690209468435979264059278371438892367046821379117187738601695226154379955007011976793748362145760 else (if i < 2464 then decodePage i 1712 3220 16 6 26 5 2 0 2084198058066548465682178838751468535482411635678288166598212822883067874511448163262095171240542660553876636601250701356041073154564217025060397730132206769850077314884482016029198838833684780668517949311707610243164419343964353173813332759159229189670021470255484358883421547647704338893045708986428152690616383502675295126804398696798180225074845215903802045112811070463424 else decodePage i 1744 3244 16 5 24 5 3 0 94483860343351449059605721173829977705265360986338725409410502797863206079449805590487853440784319359377566038316776736937725288165792215841481292708582301005663731742112409605016495853434374864247050176760721900721877132540431229018688718653115186183706152017632947474587624111210611717728151397182510663441209030190730036015150615750429258367583758090208)) else (if i < 2560 then (if i < 2528 then decodePage i 1775 3274 16 6 29 5 3 0 335057206958931561132061362049786385017382194024165936490876030821342816383212698685324501612033598142152695677679934299040679874809581021696264622372076378293293026074289944048879035965589619802400864528717306117631492328538625296463038758141309129848926233560389716971905847679423495682420206510388006268807466323223293645900743440831378405970723400551067632014192272191504507555547416545088895495051965506780992 else decodePage i 1811 3295 16 5 31 5 3 0 1687827699699373868651169536006723721569363400406699558960496440514750436152361987712492105398089548043091411896117796703257910578862349574542414416358132233128809322632835147164039625214549902794378466316252784809975555166594832143624043846233690779695018667005433772735951041915862526627428602704136990540938032032354261852630552367867741426913755618592172885598735305951220322723073361527524814622378491215322977316894432) else (if i < 2592 then decodePage i 1833 3325 16 5 25 6 3 0 956407376124165420416139489875520834299260002337187372087014743964508158496932407505205084327592321682214227420026901887410803070305814601542886177579064678158111370625493931975284214467130981393740408987134302169301808185101380853644405894935164432493517149488867211132705375688349294359281206096158449885006711062973775481675760138616987951048351578020546429795960037343200 else decodePage i 1856 3363 16 5 25 5 3 0 273326138655073870066714555526394173408117839264043923912043592585488310165285135207386050489219994476330885486635340004951811654121690781316654029339457073376943582034871588524882294420905447386497569019090431836035011602859810748753539639541280231556891865811550358649224695279561674706184830673880043349668455398174909728199510125666736659178190214270455375708128))))) else (if i < 3072 then (if i < 2848 then (if i < 2720 then (if i < 2656 then decodePage i 1881 3394 16 5 22 6 3 0 4399129348576342011326141952359343128650682830340564611631973219549421800366876887716368022272160232337996682966850226720310358391735395038082467869993329250649039879486625064183237039562006976975465715498764576464623604805229161439016785220340109027599600530761145657855118911115663563732726055915502506160543084835623251639553085938501075074016 else (if i < 2688 then decodePage i 1910 3430 16 6 26 5 2 0 3143881549409990811097519400331394068436887286819714680087013508596915607483865031240888880725372546893622307146007947310501535204186089326689166021667756513695663402885862791753511697682543177367910147257888361242523041504327974017091719415676629880108167140244496950606960326609581604592338760431231634093644528828441800925919281610304178577962278996459309347556209545183168 else decodePage i 1956 3451 16 6 27 6 3 0 73498509586828008140017297127913248930506596003735358487024546929293145170529102406066592277238913450336352985484144252550113080773114891507859387265080817734202387085554442544679810271441952333448829924313863936481334970271505019542885136427665912371115078471685740967803659272284617590109763294976655245583836064936731359474965972913693673195988734200322773213272253048030848969008593577871768905842496)) else (if i < 2784 then (if i < 2752 then decodePage i 1993 3486 16 5 24 5 2 0 28200809190792423964850670594312388884856822730832154052130014678908438634516650884705584471610613676217084718901680909503195895712636395122607320445804924579129171900908777695033708553779685155065756978843027921805243789517847334168646926093151850273911125557380881331678978159697106195654922282535285893394256387327900199414584013893560303218912 else decodePage i 2023 3514 16 5 18 6 2 0 16517170081042541682799973375207757002470617218756160817613838373962399300718268606976164865357132739690294416479519804107978683304904424551975877540893927060926263588767496516470943364418199476445793132407227464508595890249027694020908127038270821800657669440350039044146683667116524168648778248864) else (if i < 2816 then decodePage i 2047 3552 16 6 25 6 3 0 1341806321402781204129266013660232161763757539814986192102261470684554156775928798153031376640222817627747060072253307993541791311633228140050696294680138100527836739147397899797426099470313586856573148683374596297128495444820237138607478636813066770262254479946930756691122645992738209088674797424149292813887596683037867834425652453435010928773729502973177206052021136578984355888704 else decodePage i 2084 3585 16 6 31 5 2 0 2932930658750465285851105732178086501758619018908189496834945746665501163251159021773064005392586921756166783967953379172965134155210040316209779878163590316246223439791487436513378801662405416872650459297176761304018590928895588434380234210487995637751845301260845587901358695141237834472572925931713477527528054003767489935920844017692760451284181203233276781628674562713710791901849905862552345285538391392460017933082304))) else (if i < 2944 then (if i < 2880 then decodePage i 2123 3607 16 5 21 5 3 0 751775286807308551412924080423468659895901385240756582726783345986996689698781592834489624198716713478715461744223032154823378453342366107812870316952582481220236652746246036135429239074753970269292691866467157489991650026620306899984775473022389605201415973247526155118886011168278758580057246823202964035353308739172166528992 else (if i < 2912 then decodePage i 2153 3634 16 5 18 5 2 0 6932842234975539383776713905015614327030346672783808826308527805243568080383164889039803608127099680823697107745601141868793621624777819912104721484959790144541752323261610027085249766716914482645263350135558400257490566302355213642965154030393288850009813380884236067914132090211875944672 else decodePage i 2182 3663 16 5 21 6 3 1 37118914149674617137286158213341304796577619983935606447842968057872381585079153080254938668362113410518449825245558112907520499627054840351783351973976036852274890321566775813107010399988919947687443707971589251627034116479170865877602152589662247566763581784468467010800874635631469292072950999945673084110363086531960548886540185696836765876128)) else (if i < 3008 then (if i < 2976 then decodePage i 2203 3709 17 5 29 5 2 0 88706313341870728041130071831326973746648262532259489848303341342199615387379280391426811663005321673021313903268479913315808688074764624812921942007867465810767869497939954219549519621904722702269727603975129788821703204170447173211463025859161787802670179945347540001960177432942276898223203259229264596647745548708373804762133406491174079564722349669659448456767582061679151467179717127307232 else decodePage i 2232 3743 17 6 25 6 2 0 3104982500789603769174493117694297084944730613546100521660279699446953278147957765166656325226882790471222376305857491580734800640106229942673301119489732276340909595213664593231632767334199753406391095686883278833571421181443795517350778272064447566871116626758481852605311124297495373615991358091620494937078097867281932118384659915351279321818178497352918621961336370757440) else (if i < 3040 then decodePage i 2267 3781 17 5 21 6 3 0 2844168425303591268916473276350961222030081102737204255872322189535430329137531080389584847004425817078229528368089243528468300026086695020316526210347216414526060522454119441990637711462479537053725019065716937113636371101453436858018411970663892164787922968709264492462955721692265917789184325535844928115841243030367742636452405575648 else decodePage i 2290 3820 17 5 24 6 3 0 374740834288219982744514646399914595536474490153645618787555902725242972267028113065579292666134948286912658005257356199970033059168961404944783617229431803081774734452905383271339739119105680521496876420577177475296044446356523063868736721115414534868347122341711156157914238095924960691341673440503204568411932082503491232888115022698130322897822286835657011072992)))) else (if i < 3296 then (if i < 3168 then (if i < 3104 then decodePage i 2316 3864 17 6 29 5 3 0 566915954781523108897801062302421185052078068972358122445421476104380423400705886937362364175403502515185423863656925663466440043317374240012054766233999830204880498135578520508881364888635830023964277889967534957211942024889551855267690254498994535668131724205907694973339998749792398883941099953978335985420832686793189512984039693815888985683909134724862992834712515385173991162253678557618831105062241117929408 else (if i < 3136 then decodePage i 2355 3890 17 4 18 6 2 0 1313333330172652725827459762441749322994218953497946106441908708015465183069635281756075674269965349725382275980822493414465091974989117804402130055770280422491641157959672447071228235526686685281786772450246883857882221019314048701843566508207005819215094007005235773719666220589349994480 else decodePage i 2370 3924 17 6 20 5 2 0 368709494274602187052367477693343148503225315061448717417725128791609893679107839877110164229225675846568548902128608543875410064353310110318804073917330195952697729833946991172797635286304663517807385646122539913484421731809390254543124157622015495359228746160176388503971511600330458966575411674990961153536127604672)) else (if i < 3232 then (if i < 3200 then decodePage i 2408 3954 17 4 28 6 3 0 5768655702436499741320839473687141774623614872689949405861809258389856307645305036069019793262969288798598196390948217216539179881643208024897527600318833996378003228307950673217396611682939450813209510645342040834548431600071162070929864288067648324614724141889020278881783356562900743077238533927077949349175880509150959991382652187266136414483027279935414167848536986545271208216943621016048 else decodePage i 2423 3987 17 5 26 5 3 0 379821603264257036175034331487868794865427471740009629424218372176396540328237531498280129338709370423589557902794589334593840244116911993567003478478169628320981994987646265224971249103745185737484353188315128876615578310635973682983619003179980884105908262753982161309536693021802521304014409555754435601051346375273354515152725562405276316759512101680044732644574560649184) else (if i < 3264 then decodePage i 2444 4007 17 6 31 5 3 0 2614499241759318529114839161121574517810193559026167110596339878324033856178156241860999203153544087211589000198718815249259114042570630090750896559260650535109367043297175005272849869081057252377376411282828934022519731972706681104765217935362911520557023685432006476409847670831997558823496177620257773049322205662471822166938986440418145011046734480572150445895213048459061228395382639668865896309224473143214970315269635907041216 else decodePage i 2485 4029 17 6 31 4 2 0 392771186199994152816437252413981354778918758616178172271435273477795608048975354125850288859671419439502125273581532240763861244869080173871373699627349695570806460157414420677359492751180743099943892584606029392139302262291683895291893964346940337307013452808588031755835432737107819145515645045820840012023391014524605439227303250554090529820250926752765787320636613567174179084946120931061610623111859658069824))) else (if i < 3392 then (if i < 3328 then decodePage i 2530 4044 17 6 31 5 2 0 1106869269420178383653748384247637947798425077487773608327185102652758783531307618787035433256727349223868928737348274637786263359465031039685189645145845048967340391575340350390725640815568898547309478068733192331187982767106427858509824821122561984791895972969310740540163113876939565890795693884083458674661634622519603177133844513711136073911086997528371693064133700349889051624224730949873545826966542664732930013200320 else (if i < 3360 then decodePage i 2563 4064 17 5 29 5 3 0 81005176428084088478662818473170302256555285677282931949395169245488767136952081381298073374315280006889782928646038491887801471263565276815167847207937212856978856394122991988916490807462234720522349711021845113474982602237229510662813590600396223339112343461554653304931532241186122268729717470006321474347742983089062338205749353105573237253247626259998915715407460801693555696958764966840291725147104 else decodePage i 2590 4087 17 5 25 5 3 0 392443566951816494360666811447697098959436604825385220004083579844887676112442304290831032209438653113264953544498435829750596025419610381125474747731099099594749077574509445396964724321889129029074479494038059463552872269549637749727099133080610622987771680392250295088782237417398621037269275426594820231961655230295364665738162763327035485354181777630360430967776)) else (if i < 3456 then (if i < 3424 then decodePage i 2622 4114 17 5 25 5 2 0 32873715152893129482093356499767807825673446298747363536966977196166045084783109624159348680412770936603851481864932949278380596891651271885766060851380470340584699614885725927553148900175652597284599157228754772238064498302000928000101412317013389732678085033317450593356067523581239064211769453833007871839300445201249081005136524217037393994465757097952 else decodePage i 2647 4130 17 6 26 5 2 0 775473747159161889559222912682207517096617157588633428007515516937310298340889550347201915742003964055576107351312140394869135891255886342390594712491118395759144195543247049089433123191615862613389349439016762961643254536899790951880792049216799254212716028827759790254737672653093831118538417905485952102880521174704684989609063268569415675687581677034247887448738510141376) else (if i < 3488 then decodePage i 2688 4150 17 6 31 6 3 0 8166470786579001268524006661357046580744104325536465597580819264574931639489337649818367403569775097151086536641019815214987866348793277184113358325544400172459123757882573383621695788913692531155237172074975506594504270757820109081314717211252596930557947382130262273675690410129129235216824921268659736622796848242951516520100420488824267350506077160339170804258293091777020636881071451373776060787530357758527241726131367402049412827964864 else decodePage i 2723 4182 17 6 23 5 2 0 28675416324898907055037252036293143678104857095782529914971252905491219478331349231062282620983807171355287869631624625542093934858356442820028213646679356330128253183716808559355013527517571291096099939602327788340234091299549692876110440050095979076413192014247989793135641853229321190216412021858636318057034092295146117286797594260911501082432))))))) else (if i < 5280 then (if i < 4384 then (if i < 3936 then (if i < 3712 then (if i < 3616 then (if i < 3552 then decodePage i 2758 4211 17 5 21 6 3 0 4478799234973374372968578590926723947470520017732697082161372592648922756799313980982674373750383670021833301932468207977059731559561074349408684975167473509055478821611929439620437354488534529814922711677050723488910536913836933960392702115872565775799851518945243931363867922414387410050718714018250546099240480922473707025824496484320 else (if i < 3584 then decodePage i 2784 4246 17 5 24 6 3 0 83934099125016690649195777071154412421958538770448396520989156762923431655507458274669738822164015796569243560067437623042127713085329531649845296206014714976731504323703667987114584655709610440158757034085654556469757257751135386281363352798853285741510434829242807965202889749696870775621239274520901131321965915745077002904419467387341336781468281064449628106464 else decodePage i 2814 4284 17 6 29 5 3 0 367206491039261099107986631024837837015586706585347302735187673397752134769230352544669201155806337233499655819082903130722355103170157673937816835681961981568923593467518109523210967836372627001777998307264189246345882797987170582405594237459574054073109928365436202620846472652975375429416943128386069499423155144449421800636497103792366507821768864814463967714632798471209466122762044864817836783134545046140864)) else (if i < 3648 then decodePage i 2863 4310 17 5 21 6 2 0 1283344136730744131012979949466152268571800342606004217353386961267850840867548217556955683709632440540803855796310514971663854227484296764100219643355436348107322207153979525847491982897876929302013118673271357701603839080293128013182885698811213870694709760103922459094906055380142705424662770858794311012703547748935625094880 else (if i < 3680 then decodePage i 2893 4346 17 5 22 6 3 1 157399898540519816631734378702579208767500987163762797055858664566419327966152893584990055854370714359192763979122159581451017435653335103512936722388884141884688480267147519453334539199857690667205239006706222547338637179542063960083423592510493932471211071986943215541840015302074777875404953803766917276900186599817474297570287995011144800325184858577888 else decodePage i 2919 4384 18 5 21 6 3 0 1098807478248021081881038007352283297854048208409484357319557880864271305292513888366769819452605676918617272975028576090473239136738152414841908578963239472358010077772245289467513308406932742764733854687066131046509808420643626621247426836600532183903924114711036728119720231198816329896903402494715527488098647521390865905995235704800))) else (if i < 3808 then (if i < 3744 then decodePage i 2949 4423 18 5 31 4 2 0 185994780605579371091422127713918894643414617809994035474522030420264326606137239810933456124607011963653347917622463854050638868244015746829995803420092587735591984626434762387624029361785358678240206211879341039385124229971370489374555359025784753337977073266414517327676006700634023618270666830725491075806417337349276880522280447131708840568682087575366497310289614004752351544417278288956038269894560 else (if i < 3776 then decodePage i 2979 4439 18 5 22 6 3 0 11843177652067243622446264863772361487129868710667276453219511208253682326761346770213881306000305863339954483316755678633996715111221916294929102259513661465559957490349548961938147234068205698310122705274118591158271624500294024765828837785503629309322143491138067679788670052303174208046669781896172898330935465422287604033184241707498887708384 else decodePage i 3002 4475 18 5 25 6 2 0 153388739154671026066407393339211109903400198210851346262685486713141287811521786050171414968418398868357019191443023803336401991897046853317799152644504354513733193751991160095681209463435362924336698175105283670634061550072203064813975010174705381360861254083170084177622575267816873094809192071077439483371452150354844352863364978001292780493380362530460182511520)) else (if i < 3872 then (if i < 3840 then decodePage i 3027 4509 18 5 25 6 3 0 369468183358061052328850281060063740171141014648622684681460704309560698281173614136680560747600835134961208309370022660243523141073829486842599572461124322520883863822425995855357140997369983450526349208815546699396773109734103552292469098319516588298557821495845604565080471884828888653984353538923582656360824984638897612355101675277496299325083184584498569928022611722208 else decodePage i 3052 4548 18 6 26 5 2 0 2385708280968230008064840807315626202575357159237803642677967464848051644133113347850354130718025868538240397116936071442854342459097076385518976693029551387337579234929930405842999549427739200205352174760923625546274180729742222267182221460063857622978717812860848074444965656149752672463805688094429062347349431943429466043664411529308028287847156895652450251874464864140736) else (if i < 3904 then decodePage i 3086 4580 18 5 22 6 2 0 5459273447283518526656904508161545016842414852268939784083336224044024517464958463692098368069342608411254826420258585004097942536333288792075502179865771995197720922316936268975167827778279244212979320176467691867652119233545654322664688883725057672279309017202288696492701290010505328515816767106643574907540133820451194757852874670048 else decodePage i 3116 4615 18 6 21 5 2 0 1530161029586575155162184627466702876849298918699625283595942502724059163572611712518953246170091289217925655152794355042513244703323531479893837804194630412262073951161766458725936238734353852504485788782777933494465878391086086798913562029672733732685003695828647650881181678035964333471652658356643604861747673997287349551040)))) else (if i < 4160 then (if i < 4032 then (if i < 3968 then decodePage i 3152 4643 18 5 24 6 3 0 376791990141466470447913909834574980141144250724742436072614055191974099053494966983678837331975475345040409109557948248542482928905406399152938834236654003143214992483792731272309745388872974874540520477768312715236253440194247943276992182522036022606154978849432840999044908842605003349878205909296673401279194113404790335325498289087318483451517343189855916523488 else (if i < 4000 then decodePage i 3182 4687 18 6 26 5 3 0 1876327746912913805299254381887207015037215644072276737915063810901681035788155946339557108377244036722533166288857735487147380907870373806955026269397787711614640329956210481002785673652838418484575654572085179681697679080411510502666721237112903589965590582304772830872253378657776031635935758190542040058327579732472923332208671370564229527718164071686637872582025479616891656861632 else decodePage i 3219 4710 18 6 37 4 2 0 4852603385933596365797432048972517767480023300391935461780057524290305339560357607333687741046998459125685187976248319839908871354486493127599303566780700529359487369051862769773251208860200933514578837443605876941091362804500368994067797326491557440003402763403468364618628339755104737682957301123999440721881613147828326197145029916214143344570971816790245487345752387165682215936077323118327882770722909370661629081328534853296952613855288971291983393040786428048179008)) else (if i < 4096 then (if i < 4064 then decodePage i 3267 4725 18 6 31 6 3 0 8168449915008411201959272461314493081791386395815292969256906738337449709416489805660769013138740317608763067763638147835506690807423098262379308511774901521574931609092343588788551511983216370607734333896017813617783946608135442782911997580707426548606216164873649033034777486262745923898287502099042707367768296917570690440910063189526442421659612377781487894291607701378547841590501547932159279666287137385491894557892252681829800540176320 else decodePage i 3328 4757 18 6 31 5 2 0 2822308567822261682457291006112849878774860598784307728945636807225195949881306642838456432844926234617965031526051842927565089563286236196629504509241847732737590441547095923721520506662312359584277969356325287499940209810049307927062622507707617370173690924430345189835937094174191211284070442817594224227040508636484976591320858881556894797883036644151936634509143176528444392614980100801619444763489985655482613759999424) else (if i < 4128 then decodePage i 3373 4777 18 6 28 5 2 0 13314479564993068208405048015195692267969957451487509627742801039746703664811244135993748050128215303296868626906162158040854251308144475402913021450559903590694697240900651824746225382917084470343154446574624792098899912363256097147413843390650711963328815660527272959992944188904628093135569671777094413994038059108476678490235977738936338365308479477093672286917590854628631344137172250785728 else decodePage i 3421 4796 18 6 28 4 2 0 14962672873966453884854050831877335314158640958690515657267194221388709780611252958117525896719195699732672531391739232920820715234344668266559526292358719390495014731403009419417361143355286852471249707873360454480825374749194966563784836886533300188616520975304446887077080470291006312802724540545103125729613126077880910021960388939199007399359021283646582821732871530979387924021056))) else (if i < 4256 then (if i < 4192 then decodePage i 3468 4812 18 6 24 5 2 0 39243482883886971864210473766180993537461738594177626018335659356851888859240093501991035310190582501943339432784540816500369824055263365625053729456586024818319131462701980100881486375830227336975904014540652944937617015717995643752508251344345986123078707575514084750447639388962264927196907418963300317574260247328116228157898493787023682993166049338816 else (if i < 4224 then decodePage i 3503 4831 18 5 24 5 3 0 25670437713423432885361338209784140311123738372794525967510493429743332970712000616311829062517048687349351925756441001183968404477611435299851626916021177284190223220907788598583759962400131302734435354576830199091041723863129040800498971492728284997125152195976009929406197808826494914563268368453471881529373237414487381343547891898130922273297024416736 else decodePage i 3529 4856 18 6 26 6 2 0 2606668015099734595878199018723941102262812124177784609715744688788498324713737116039553767295912404968197764425765249094190861765117656433762721866046319893452304432821575606070228338994251991226506013269751334038631584560803513561499892241598002986291430803094175126083883495848659159601243134515544695256003784896426823097191505564888410029611977117944087886578054694553034157979584)) else (if i < 4320 then (if i < 4288 then decodePage i 3562 4888 18 6 27 5 2 0 8457080157353255687315472771787016293210465286168964188197658827078147649168869321505810933671503782568496727485131369739554935112303176367312654222593706742924889262452510665351363197793458741840067921096816318557545860669833714905391390911787828345014887565161292275138948181286118762557409158655954423927885111099192438288414370564286902887073228531463494717327750253304324361813824 else decodePage i 3596 4909 18 5 28 5 2 0 8131246615912390666583230491333837375999561588643188548119494397608898215670866579300372842564768188445883636665572902154421835132721805995946987587072734540496843542351310303401553073983308591693297841622378554363635580724752233396390532804526612067566856358829827787292938581414624900613114038857717752853153382857522116143250496882078780785224297788441124643260579054083303532134368) else (if i < 4352 then decodePage i 3625 4928 18 6 19 5 2 0 39434108475199113673483238908838307422773723234617862679544552449608950876373615406891357207066932816363167360895316257513524462549732011074061487210251384810652216446196336779060754076352611339194474422993425549837056777080758406674125385994035003166681497018057707994880291776775341158515680501341326598080 else decodePage i 3658 4956 18 5 23 6 3 1 601949365252864891790117907126705416762798110942924219014241670833356695783560152030034554586404841764190437751415677795414746939926590562928871132834880342563155314459481092330268784365418923849051252789384174569847204862463542375189292967795554339634445675247022348095555261499558857198797807715498168273144908287746031775482804321109097431546606088599229899471840))))) else (if i < 4832 then (if i < 4608 then (if i < 4480 then (if i < 4416 then decodePage i 3683 4990 19 5 23 6 2 0 38501524734437900148574252913429728252360873402564885854519571929921831589960275305383006629169951297395406099165312308984284700856367066020276003640923051463413299687556135771383838334127129149863003534662175805314793518998051347707565032955914935531096339939845520506644003583078652618684286391492447000127516638167050731632511590281680059890656 else (if i < 4448 then decodePage i 3706 5025 19 6 24 5 2 0 164240284217826101020847558344480731504273134852279319899254987950054937108682871137091120538623757957432492945016748309714614512574752699275138194947027137546403614272979580508203779443861848301088127672980981765098930757454171241249111219703294993192142390572148505949761796031233297711519396563912146358195840389354358131431531803182054088210491245592384 else decodePage i 3751 5043 19 5 23 5 3 0 6481634567953921264176196173864186641526932885623769382310559058821559637599859449815121918968466263503531241092388988985368827913629103198404229503112482769685344597914178145614734265948389394344224403259602120767879901116471093469996936926568027145850360032191495989803580487309536940036908370696417511237145004737305316749473100766014355275680)) else (if i < 4544 then (if i < 4512 then decodePage i 3782 5070 19 5 26 5 3 0 530833104847628456153635451000930592678752260016013930378128911343675732855523193640980317876545206575673390223175347563353212519088398317162808988614912041439382937275934724555135240962596102904001063272208957591922255529725091426837563976163864091389843051225269437159523011473741576177298311577922609490997753001363812845120516144529726639968935943658221115652074719215584 else decodePage i 3811 5098 19 5 26 5 2 0 511388839827748958816751946622519990840785114056051051149851470700555611959560850607288786388601385069568531561855223971022318513168316703540952312689977177083542906271292726565817133953579857671448853883223670702392886475792467189838046450525695593780487502157117350165344721141876019226530950131465051539229600165474478746317310599040173856664418958412280401756064) else (if i < 4576 then decodePage i 3836 5125 19 6 28 5 2 0 16042856624906710790791896688279596545121772935248621378843336063621236574689316808502143961830801287752859686208538205376117339731780242055540574506516206818514145821305812561750326332739464702180761143655585020339639136460446483787079708783879463666082081904465565860837029444272187539676853118363734716237364172518832222065868241811179929289550730778739575025496883750449688398861701940112320 else decodePage i 3869 5147 19 5 29 6 3 0 322116190945060360808860924681162785522949795019928052834517037302396222542784295811028209157489975764348731571278771561568611419381323680054954315701711809574836934511610735358775312053144079448318994477787495304211086769379088907248376319409761295603067383189224751315418738934256647049022355712489490429321364471677472752147636421482206963000764433452164545274352470085582240484445131539548701189645874365464544))) else (if i < 4704 then (if i < 4640 then decodePage i 3899 5184 19 6 23 6 3 0 222738250129557153875435232138469110892321482658630775548925109021683255841450686066925211263282850295157895774980886230353084123846638799102833027251257257206689994139683510828392285614253338857497788705891145320840060459837982668105573729793770525574396972222987713224011119518784986372038524779787397181737589002344140809199336117506469350157924797398554324762560 else (if i < 4672 then decodePage i 3934 5222 19 5 23 6 3 0 84216319090347432964942301059648612300480434550237261949095758273478685142679534386019629521087406394889130879423138516012117939554345900813516889752079756555904821001002364369552523766137960538676601334640419916971827682784106590256108590608580324789259124930120025595951406934741296042280734164488722866248101774190588491398259679726813734696202889789408 else decodePage i 3959 5260 19 6 29 5 3 0 361165721919965690725030244219539919930689417614485483840970311972020572441237301825620195787912307304871672393326647914289469105736575899336520944417931531477471242386897785830777688802469002589639034379851019607334752442396150683182424657855774330545503238602074705123015058291240239255675088398611397524123415336506376771625222976342039537104828470943059163731997577256149390555428229559749363013484162476539840)) else (if i < 4768 then (if i < 4736 then decodePage i 3996 5285 19 6 31 4 2 0 312345132433685165954091646641186233785294624322695419315774614177455219760637943956221262033988168685242108627854118956686037962628442559634759775466881647504990782424958366472786495851269471968055933064457630800151359531360381562543381975816109904742212310282952373346301333583851247353994536376700299274801386031643268013769642449654361216856841330676325355268306593634282033525472092120839113095213829792464832 else decodePage i 4046 5297 19 6 32 5 3 0 26043133460031155128670287689730577766978632726974391444762696695768422244049512170664271891413627879483243983218812517782489569703277162384319448630012127902335766126462716832973029147496294240504990935529041508676731843417273623161932020744541215317509382438312649534123921682596739273570961574439732188030822160016668079802917050798938306334081343396345916395154262562142671359951919659002313794825864524175011331340038281683334866582265792) else (if i < 4800 then decodePage i 4087 5317 19 6 30 5 2 0 1102464285647180687005742393464055080711433270631492693864924246357625960447586078574446514181049021155566730511124153451011271582893221014176939088805830301957597375080370084571415491926988344841861248881666613089719295726242364522621885046286450822327715470605648678263643574118989074479388668634974549999140455359278698279663227012508529718422721896911593149388799893148702722328775953342926230126810611687489472 else decodePage i 4137 5340 19 6 28 5 2 0 42693626952921970183008553344770832671206902448918888021570277958804029156004947854266542967003521648194858307637996355138364716647304800418497304950653402472839352235706271462178551504221648178924120065166704811786601619100071789583755635672520283627869398953700001732072509141230179195892142705063806386862598646573030072933435472781743850613700235337134825017218692125061988473085909499115456)))) else (if i < 5056 then (if i < 4928 then (if i < 4864 then decodePage i 4196 5370 19 6 24 6 3 0 910543382700190628625464941759842026862675863271874114319278460007701328572763996769073395794377221482044774060939652228371321497463876052576167149933241217734837575588971036078180477687625985569890315507078273088745295247210636968900735388942081119520809665193115535412486093187190887519607876634659653100233440916422048042641949866104541201027886825699397965899838099816384 else (if i < 4896 then decodePage i 4232 5403 19 6 29 5 2 0 165012552403843823647520522717793372840578662728552161388562444082323635536629154634004340093944146318149020299888987318323292674808549944104138522878973507921147864790294501645449301221148970786078054580854160792875164758001936372746361689547554527975455866833024059225576410652924105738869235540494062987578622486629742649642031689157876025683567828345695798112988722690973770997511002979633602597224384 else decodePage i 4270 5427 19 6 30 5 3 0 3458632090405873475253391164170440144562446514222823025905042545529497476281078167428743360764113516473392186303776791869095563976259078243313450293466477610360186836930704136268275280082948382133255877406541022105833587025908495301403074115627862500916212147038429108168792313066136820220499774463792465996717546027683119311784151485664847588128410031744022525987983803531537914993156379433911715388561764263400946488309696)) else (if i < 4992 then (if i < 4960 then decodePage i 4320 5459 19 6 26 6 3 1 255394268568156814882012531495186443032802630436614332357992828169313026216689796734516650313289874192220979065255083755123422575983517376840221120137823190233480206719637248361334032433670618601530954025128912385399146777083518841487529335370192806101005367974835269634684361002435072759447253157280760314369007226161528408398989791220331017599645318488100815741850104509517088374680444317634358534275136 else decodePage i 4358 5502 20 5 28 5 3 0 64629793795030773698646284736543693519085638356094608188583145659115368596203112214074617538953313793355418661559553678429251038835761834131015795918720098912664274450248087173348600000017528897919541394005908746622751606297537721987910912047054110973805399942814094576205652515055600970184556468067438177680258903892633186916540849145724658485032952200167550644451138956281019369182504775078432) else (if i < 5024 then decodePage i 4386 5532 20 5 31 6 3 0 10041804327438925636712543610267307471929356280055586129090345200009715589407986299563837768259806919079183510150620305907340616533534194376111425615664625245970944929392791392943457093614421130511152883435025676491330277959082710450172728186380770971942887109216132343598225738212003986461460128742250474349467738021106391519452854715108081276827310415131296145267946734396430754326377338340039473602832212281116149181414595205394400 else decodePage i 4415 5575 20 6 28 5 2 0 18161441176459545131195216187120975872977457353840711620781479015091031013405956398404605464198760881465224427972123076020845261386128722612222435048282374930363888590854651762766215638744413121936411948009240188075065381953941805089763646927130491249809520425736703893488258792642934909941876099689384638275426380585122512951605108827174917128431608212970205140359206903067980694465823247433664))) else (if i < 5152 then (if i < 5088 then decodePage i 4460 5601 20 6 26 6 2 0 2688376977816487719460167960925669534598803721734510869405521423804418254673757387440626334907586733205813941679273765990390766159731967710157098143328655202525964309918139006731516711753437679188115568970655219835460616125321836339649424360570139159307248533684044970263100967172961197009218154472191095672821838410066026308265549052959215378567231743953265809277388544774889753542592 else (if i < 5120 then decodePage i 4499 5634 20 6 28 5 2 0 18166684947286998219044841980269980441317969496789919611634770693803915859298555114976879609767918390349940533815994705839987977862967693313954552241947344059817992705782232594697010656748452202314832410465563513569700223575416534869364676177855225427596913121077972358657763188316593750136162208980892134667174366940203465573915385020741679573173387650026056524075130304415915884367881510584128 else decodePage i 4536 5660 20 6 26 5 2 0 795732121801378067673763538254609103082511743078900365477297663437068659701539648433971748625516179823922963890930636510173829211250596009882124824104777876506283829091535978265291470148635128322252214466885075419319850479055386226130703211990631329915197447406217830390064183396873258012815155760072325867740914304753566318615499394443680705142590358986093978174031827658688)) else (if i < 5216 then (if i < 5184 then decodePage i 4582 5681 20 5 26 6 3 0 1748940181628809460611617604735482245683298785679232314904900732553869408817054435742448828780326463046864699515165354813803095031089386027206971322805470931902824789738821000258031950353488761763588353279156579039820395806367823849046679872379742603098025039071062684706728668948845242831575223116889249244969185025523954995458432779882918369166816106023091375929547494919215172642720 else decodePage i 4608 5724 20 5 24 5 2 0 13844303885564852043857605738924735297070150601285991112055681275511852132358511053243805285437901635737567234069442037810347885239951897632672070876764094824279786998440705492012013469618326905081160570823431170951527164585764484948045935284517372935610612076907354756967076711653656626432493011138301921695540923011893425376477771477083068821472) else (if i < 5248 then decodePage i 4633 5752 20 6 30 5 3 0 2545604767067904633996243133653903454855179709644553036312650345743937433739249843693724033609160595470358746495834893715714964303471459968589561957889210704155775081479079940414420302035452480074507647128020741293351473468335580454758398348772597889893619369901717769985341045589961534633329535816019129035522767232625420685405995891491610811658262483873649501372587043229718101360338034826280154743760206686854015652724544 else decodePage i 4669 5782 20 5 29 5 2 0 85256323441089365982624183484537311445960788072167778306918439078751026465720505242022836015160074397974296514187285993524534925935292077696602943769843180754132804930313523370045434782777334820889708823948869261131701742599727495800173904042967309012965326675111108494630903849600776385213167445880990310070596039096100960592256179201028297786990037111013994910050428183222506484412600843972576)))))) else (if i < 6176 then (if i < 5728 then (if i < 5504 then (if i < 5376 then (if i < 5312 then decodePage i 4701 5811 20 6 31 4 2 0 1134286105369158975540885407594185415481538356160100096073687530380309387890885420050531909760772625951511149948873859793479659790187086454295304685111832827973806270743499621451776713498956222580408950766236065821253027461023154093548092184390372621650472732275905025331883767321091360468330669463385547024553456964828220606408605898490648424088979229115066888994279759475920627511643926031621308956970162459770816 else (if i < 5344 then decodePage i 4759 5825 20 6 31 4 2 0 257738249082978662208841301328363885966040569770055667014647595545409848118825080827270752115781343516501471002706664586125916558297750521891939505254804981167211058378904151802934964099569303283056365195436231806963060168196824652434733290321196594023130900732537171983420416926990308911366827005582938848079028940255549892669119843153029780071164047811915109615597878636267183729833374890385827790176527630972864 else decodePage i 4804 5835 20 6 30 5 2 0 1146717534308312123432108984282728168909429339421738902875574303587828407209546731805811388138729272112473080983940626034174087566013961974808195049528151259859531002819392482956331123145157975472197689293918668595863180556607393095639667258066202071249892599856985681292619229251220637474937889775953875222291520215151388059507458844703655176146453423718464870075770130420318009447944975895722008916122801039456192)) else (if i < 5440 then (if i < 5408 then decodePage i 4839 5862 20 5 26 6 2 0 1855332403866954778101452584901985419027591841498195959885373027597025139207523827151278185005092303096934932970743099987224961887307555563473306910537882812213476943392266224896922414509393451949115608343307279649430505163078689756063226802082966464675569911176894259023665508487318285884813575630200963310234849424663221394382911094424008132052265738111037810808504543344544 else decodePage i 4870 5897 20 6 28 5 3 0 36061080266690206794044337073138513236095932572418024521728747440816352776209446403126095966891739072769180738592644256241155988373696117706864044378818405839369177717046572402134474256238895339516491105185899849744527492953712303471557026529366499133319738548782104675967501226821983400762231617964909671465860267040111965867315034645702756777641666748399678258601468714095041215986517238271515742958016) else (if i < 5472 then decodePage i 4911 5921 20 5 33 5 2 0 7130258797750629080202555749533759732771401729574355388914349351931999041550739793298610915623239025114650820881333765153167236906872694012740587582729477645472225277916589690803928922973243141604174064154679019106544968074000668484508802100004490967618653512709243420528259578893105689227205253457997181069276485936932458340247375350851930689985555359110115978938431211629269823203056776148074713893977349482970228544913975971872736 else decodePage i 4940 5951 20 5 29 5 2 1 238583649024109289384368169531107196686832079628056015184027764192107412833419877552979066002543280241675752424898662966283797634498119262325742314400541372505349511162356741288474970362591707483248748101136721495147155721023820873226855416787711334947385770388268838852558977356207559596595114267780870179996233637876828693768645133223222530422388415585639565593132471505742112673618690396608284447473632))) else (if i < 5600 then (if i < 5536 then decodePage i 4962 5982 21 5 32 5 3 0 3683036489670930311366278940184558752139573879090392917316123873405610772293965648767957420195270582898772074266656187136664246799306631535382746989953254726281465839518422792775677898276347460604648057497799234752140303747389832442499770305562932982272841252626323240306983076159057125570668737230302637687137020453510280383434429344087540296233745908816428727695323058096127633858019216241159063118291013751417354405558978416606176 else (if i < 5568 then decodePage i 4995 6012 21 5 31 5 3 0 2517906812857950690069521782488141947542199884033148767306049737949065499477300188583369487561783343193575430377295665154274071395897909556247103005661189716207824701208985874433785710834466302723092528572295656938696339342226011601138942073262157562612967655643558146682758307826896686821734893969300948658303729565405030045117370912943955169164332798866027581949364967943240139150510039705226217933058601325490584339152864 else decodePage i 5020 6041 21 6 31 5 2 0 1549496656602002103595731074260123187073659013879434641426121367567558671306310271586597807348777773363614843634079117159318790762476253525864261580631989767463531295449655376801069159596032016307906950879184732052124269062013322361028814432967761820871050087315562912929946848084285010619326634509277739333394541594161899460295071168177255588191738255108153384488059162698176582056557572695009571334532300144861487789244352)) else (if i < 5664 then (if i < 5632 then decodePage i 5054 6069 21 5 25 6 2 0 145460907319522264875983328637726272636759524662389263807913447020688149948604256465401605974253417350953210937451543623965446412175935009761010129284264052747937201319297404081771548117840580196173878634720414901891885620419008601485572404337320613573632222697564461080760058541002249375678326392483422677993757791499275865320997085294036411760134173413186633463712 else decodePage i 5083 6101 21 6 26 5 3 0 1957317284645906260971129444753243646013485076428731708403493773597790373322981538879952797351115398841794798861035484922009760305868131235591839704691445139161652651401202053896728386723427937741945671070708555732732568956740548910955477022255793494141878247941888440859806945253760824911611952126131873098833942239663852574357193172603380534452172120436843154859558550510695714930624) else (if i < 5696 then decodePage i 5127 6125 21 6 37 5 2 0 30220939989957915464172347588688365468426904195942851794294014576485392927285886165141984910307191970713597457469240173804200499708445477383208956004587419739100981465172851474621992312222199325720295849943530656541116468829783067751072506157811943029537339177498189261872223337900729988356132024199937020854522588031336387383698604732829513011403025004551830866060992493215975944897265191667901972132323739450754609646994398692145348086140903978065036727412443153025705172342405056 else decodePage i 5162 6150 21 5 35 5 2 0 359515821824720861303436479941920960255344108707172554787077733313259768769481438265353332240482381448496333167173935595901385383664810402918111238170747179416121694175604003005395315397919337533985163590814960856653425638303967615492429908224974019558613655231045398179836424105939944747889728887144047268279145366580713038949307585946265540372652800506583963656059216455254197043722562795408193855689569036987323335300651005528172468339330712824025056)))) else (if i < 5952 then (if i < 5824 then (if i < 5760 then decodePage i 5190 6170 21 6 26 5 2 0 871459795213030601164763978002542015943348841083794966858953456794629503578101485901758781755723053140670235144236460326499744388840527020694057759001350110208419116873699122177829900919389630043850126584533540489269122758898613168724085255444160602935958841639194484451908960552507664902070445917294332379359658149767225328007612120520251943870371541266629598858420529299392 else (if i < 5792 then decodePage i 5226 6193 21 5 27 5 2 0 2237365886275713152432605382861975631287036947484467835401338024394748645222314615586962745045818922493919183173245501496916920323560477334163647945606393733774523632654727687930158535572295901588142552224339024257679934660661071477055554507338548012245022007222931941941097743960526911734613580253799574885227789466357992016644397219302959739325753566027515476216757500235744 else decodePage i 5256 6221 21 6 32 5 2 0 4095544466626360410183815236674985625991508895493798360460144630401164680881942286984075279992950354136575507919523517097088116335758171306505196594851460149163644228645401408315738377840071908685540313905821300318805728095921898457615738288261085214250922427983571296039402175992514415844380979937910993428443727320648952335156172084102594794089713845262147561564329667767233651139447857491606342755936878917814559607762879375736768)) else (if i < 5888 then (if i < 5856 then decodePage i 5311 6238 21 6 31 5 2 0 4427058262707746161847821482210745597045264036091576692005059409716381201076790569169674281944382030356054556208901789551270784864410126183174735972028009199891584622822143825032382349595466814606030718297883686224713114658680993162907931523487280211710767091877324398970379486564776724054868501708541560205463261872071468929125870058766923281654599527183766742229013291977556708881358168441430402785550628195944777087694784 else decodePage i 5370 6256 21 5 28 5 2 0 13664499926649730549828457835829097046282347552458431198922220043386584939704824832705527484907934838345970857656344618045804467849480412870002549148637587902151627045956010368696686676476421192398433753208466903869535160541967735669118526191989742099402584032845659551942215616614680514626968495443021800435797887600571871670030317983680869493799600473095604562963128427538573632206752) else (if i < 5920 then decodePage i 5400 6278 21 6 28 5 2 0 16140694185183977311593340143739947457426919836229478766043919926515954239060749349903168579311915683454714922127405837304447675433872124705032068218460997923153861515230851874363152357897030475569946912375728262782036145689322561408787355321907991190388475280785523222475838488189022584684297635619461768953388276713778770339545688584903090837451862914402020049720905845780077882627918019935680 else decodePage i 5438 6301 21 6 35 5 2 0 1675920484419520335547680272657401356095715517665849523889723773076178580743014383304804925340722044611564487420890464594104011869780754295697863373717182568235644842824571614527297588787089428325742911966831609814954675669875538601032665400488991046594019886486277518610714504954445252685536363924973523102989079224639073965706144452920532522159283819253270257430583188505897903259491437605956296119703312103895296467833717429095400759969467172307439129130934208))) else (if i < 6048 then (if i < 5984 then decodePage i 5473 6328 21 6 29 5 2 1 1024510799497920444059117639344233050317311617841842931427116074519924852891459306330792973288693709164436264262611964383507648446884643118249732278585064150735685672218266105025776169768250073053921106111797887635106690703755504859142149250406877781423294881004147255491427051835609900491134935696136680712963116484708272428822139265054365439847570946852718230130135204064310944049747000123065065716238941971021760 else (if i < 6016 then decodePage i 5506 6359 22 6 33 5 3 0 475717310605084460696246148972291424332973925510160940608151314270090067097102531597409245574006634276881426846434465816581536971368905050707425722338623261215054344831397957536720994391866706446490536302334610085356148872240072369036391791955327713966651863572367069112597998047908048643496793503342445851660726690653777664874218914795196338297752506152852616193618518195472461328080959927189896453565301612584982344725538686627946940437170053445582784 else decodePage i 5544 6390 22 5 28 5 2 0 9597173815241162776794537770487556987571901038363523781895159174023501152711546129836257950971328728538060927215390305902216299656781121086435694746388971494636199324264666492026371875157278856708030285983146510078673138733612649572916621982185732017531245976572727344609165714698704466264228785555675699144188404871707891510441619599451219186524039907689874530502618952032278670196704)) else (if i < 6112 then (if i < 6080 then decodePage i 5573 6418 22 6 31 5 2 0 1383519023275832238008262663428780315116481122528847362492805333629330659652988594619211968773215226922825487406458586988768260293095457146380234109545758251977800576026793165702016475576096060586107396536990563513764143647303169477422832932484065401530183659921290433509426799525153277575058359662207847333026824795273163698041739359916928691677829425235595759515306418833513116598065421897861537703584179310284359327530816 else decodePage i 5611 6443 22 6 29 5 2 0 78927031293152339315440143103927965856893264920971587247779817343070094919078389529715726041143542481767052362403433439374194396130302422439513042390633915947799347993721113098355879364128289129010370634587316791845915390584683955889745022810532584210731744179972656341383393060126784271847758747087293308635025492907480296495461831708613640236239960120784252848342790808418483660161563381592642757326784) else (if i < 6144 then decodePage i 5650 6469 22 6 30 5 2 0 209874262704291554677075754684752066948926718669705267426473295464547870935102028511368757275508736491213329428930837063787926311794134131607549256142804766241025318494662546416023837692038270287848451458454158425205492682561400468516474618120616894150447342427483078436590673228360311570429472231786895564315262172080437507297503756771450373690583021335614617922473169732900973894613302642571308433639777144328000 else decodePage i 5687 6485 22 6 29 5 2 0 51002164587656246016627052358493366506085561443969530730101551596137288416645312518250075584271376556570176581791388530147442366616838201344166593883885188339421557116292065334828793459514528779100568965266275360613175358644608717159105464525804156758320457924219596071209849391004200286507679288612487845586507858396034808975070398344751832317867806899229215172935946410832624568599644839420452627283392))))) else (if i < 6624 then (if i < 6400 then (if i < 6272 then (if i < 6208 then decodePage i 5738 6502 22 6 26 5 2 0 1978385451900531797878913355565478374766402017362630867669730113200028285963873492040854508813869327750597575498379200972429396261990118005519875033726424840801694057297485913888719787336335327552497319693202905706510770729121901832692941278710526109598370381932054232597755217057208466040558177427954034819317430085538057652085160556868357874894163020190988579818605035648960 else (if i < 6240 then decodePage i 5778 6523 22 6 37 4 3 0 10421536100451356082093470321711900649923976380749179422271959222619918752755953365400481480424055555086217705530208740472706946344850966260254255565916733849528353527697384610033611013355249532798263755157679621711596880062153384736740216088216321850490335861498618287966348581521296661769262006878040208286659684381357016619945575419410757079641928732053450067540317309973845898368486910316199695466121221501299024089095327894090431475639992420755366220478843881178428169415819200 else decodePage i 5830 6538 22 6 37 5 2 0 7294700007934741950374694812380396811109750658381706927524740388501127507872547528860641957296839881475325237669883169642341909821515448900308414892691474140124694695447332294617021134088331042532058857114771380747621564654014769899739283435993549569239443760540006603855065705786662505862432924991697074553381694452946314482047348695813351942521220673603271978205810778779683171637110153383460333024693296208349641223902754979119574119069073242080094244014881641531821040515086272)) else (if i < 6336 then (if i < 6304 then decodePage i 5883 6559 22 6 30 5 2 0 244929245076296801423722379355604908471104320339178783181413899827790756652758764472151275481078940912485776993446392790526707451874084268172486434200116693584143457460231290549784625723062317276196496887655778246272567098573892990929502136934589727241565763431476374786738322579337085315846172253889075629862834579041145403656834902880376054501925152217337824477062085127797740027248636720370869700130301917757376 else decodePage i 5925 6578 22 6 31 5 2 0 1438803054799431825350282534254529398711672546438500435775175303641555843267809819417925772131883899381485580541848997093869430935346074055485388956367877562826192910361333065553898644500282700082878414864845314235907988387739123993579074739996463371620028445160666925183734172568115976499281106462574153446279019252736057556667416374247517785777758229658656714016354498023791756973089039539481027979034141284310040962924352) else (if i < 6368 then decodePage i 5962 6604 22 5 33 5 3 1 307517009571491748928064799988428678186052479895655247227656562474750237082841378970356438195033486596095399275721149428944910959090274429679818083210071545318065746498458981755887148619869678122171499016837791300984637082060170112004014179400037269684538683206619772194355924908452051026349114029394879260459819339284234572850126596700602275847758025636129848760291046731043530788843489742907798351256974319203028815219964844801574546826403123632762848 else decodePage i 5989 6628 23 6 37 4 2 0 4852639355920211293839124991833491162116123979230809522458115769495552676939934051647023309490409036004612294572318473127605117917009195082225510493652691649653381722377620663682992544317026770336565024778181559758442592329914882876280078691314453886719863858924659864147983811052495795471963855283500555442561388309392369923315023509748009349328794850351323253927862451432504685010975144531718858374726320732647371904796499482745029261833642852753441546163762152138078144))) else (if i < 6496 then (if i < 6432 then decodePage i 6027 6643 23 6 29 5 2 0 174022463582722500327149201625266394917685689501716605531851454389209328239475463277853985026733716400187074908532045229964801184020726293724967775085364176096553257783292218769853306516416669954586801893203988934275576053221809215624658025131528816392600549355095017924588371736199815253947389819394802109176360747654105064932992978952825889317807290992895610779139953596655114076810880883939185822529472 else (if i < 6464 then decodePage i 6062 6670 23 6 31 5 2 0 2989119706742731120561933399195371724522115463677226826351896188643849598717406929944817712682562803474764661176706433813010077457712760716321092197678590728666886689374160372244532006465152947579225346876206713693739195571649256625451739692121719164429512074970504408076600212824602669503406544355406175245689119133647291414695402468288943948858232023429995755800735071059120251790039431571960603686099373988792242207190464 else decodePage i 6102 6693 23 6 29 5 2 0 156039283188711586830379855690684929574485624841816038484453242660497933295328267097158409604342240226557459701185274233634353257250838155556845795790514661240954625377324774356997643747755926663754046855783819724131888538416702907196630025411595869711609816350958621561477221567050962420026109496341881608346580968635657529193528420931305717092380155894575077877896456482097341798599777263581294147657664)) else (if i < 6560 then (if i < 6528 then decodePage i 6165 6714 23 6 29 5 3 0 169359118405117713760773553391741489109060847902044625235078208462226989175722416532312872830716129115405488928109051710693959539323327075680132876039742844849743366860487860849810086227458024094537619027025309862669241620962331972563839521206415753753665274112307939540689576540202554028076470150304476372794574330625331988352008112549514132845760816349886961330490701199290026006855716826939672955580431753445312 else decodePage i 6213 6740 23 6 39 5 2 0 147378167328856873898569227594669558479228315495001641180771380898668911941201661509953151870333881437173566480363244864387130894130565394146302709820453649771194869309906166378494440520227804078877229608134831048452736957101288160939588213127874519761348941327357480034491822121885476137508920762659655959760467253814023713677301766284133731736504541407923379023321800730722752574197239119446998400895148003215520798085785489762439527310950436840448009990221219816546080203432427217593538759538769856) else (if i < 6592 then decodePage i 6276 6763 23 6 31 5 2 0 941165722451850739411948886304030547706462006537403105695961850563488088484882345231922579857529231083363427548503813716316940162809475804627562232857803389268776279391513366004931187303649369948723163073699459550470321015437630232957705205187421732251195811571044921951440503988378735950820600437814731766683625825525482302387228880486245599327638903012158520005920252104318220483245276298048439954331027573416116484672960 else decodePage i 6322 6780 23 6 37 5 2 1 136510545378742881974974238081808711088921462835380835338438459964312908400950182855161431409153679356692608034565425914650258700891807504927121572643546951939043760592125786138595469832970385073620676434791227698542677388658735139984392469012494913696033445196215796774862567657696951490528999781370411050932830414587204388374166523133352863113664663111708813407132427849799767020208789188179665990669947647256429708684520854723826654309600478054649238448773545633070646226520206022068395968)))) else (if i < 6848 then (if i < 6720 then (if i < 6656 then decodePage i 6365 6804 24 6 40 5 2 0 1678775668122945736192548818512034333932448245713403946769002958975888206265697231641080832983575504807908711378817077714177090632704700630830140871411492429143379903417186380894868417613608806510307585995305862257966960782335340077321574041299140490859530772428188152246038528801821339711842261182797751277533480527211663321174941323183074471140195352028837127137384092693455831305048193709478662128509342977653713710756301810862309295180344364036388482689008747582213206659933499670841223261160004707629924288 else (if i < 6688 then decodePage i 6410 6834 24 6 31 5 3 0 10695648255280959947800638233302857799788913392754597099547412521282104044737726856530641748786736117765314671420260608208501170301980611157324662621735228857319065031876483615202473406116974414633343085954216678395740302681653936833217848247053837482577849821698057614717601487723338560492032150347044600896415157059599051466665835694360769675431671598450682875671177426474468970312571433936380818229085640624677982432681193226624960 else decodePage i 6457 6862 24 6 30 5 2 0 644345451647974191825145771636339152634843306184498632630832468704392071836459929543996618417960043545683407079054114598500821646102618293464360122443821397786162207817184739940133874029133050416774983187965241933584869607254347783349072205305233423631535812976576554275515754621971693107460296599526643292181940389436530757503325723379632179064120915711560264555165644208194530015181797884327438887620746602840000)) else (if i < 6784 then (if i < 6752 then decodePage i 6503 6881 24 6 43 4 1 0 5067881385881596523656794195221640865763744415479311831761300638601262320682479777891510523472107214067241056742696406003500969905571290821868277902063361590207649947353127561082176295647042818341900760345774986014750730208452252424323460958191874853426602248590363292714325433018570097231092192863200691487947243193668479270167227063834939624969042359615302540860324810706943727861076185304696418314991153940330500954467168786502130663044496559719996577319210929777051079140497946018677313897167267230286255453035399232 else decodePage i 6542 6891 24 6 43 4 2 0 26398894753928560128607872907982145742423580810156877767902535472738313023203062547583821932606478066702413484182178354195421381672488574457236204860336273621467881147314185359667702024337682790113704780900321791804883847048301269119485288417870381323351838712991636213962672784422032663053199019508780791119870769050577763567903069415640763599883431763315821180761854883419880899361618517151905499587512887450111481361864404660037289042986632551614839342402599927068735635444013792272104997076380870699028838085115279505233221568) else (if i < 6816 then decodePage i 6599 6902 24 6 37 5 3 1 441330986590351529274326322003550295745669479773123016548067996615922287324550430217939574799410968144002422588265036887253242686250474013956970957413224019410684868565519297270115827876516631563492865363852125959476642584770559214898183080145831635294186236477949241183930029181544422703952559721300167221127256370614563990842426316173987301536717321292701805778358547725341259755134594613066289540992189456070768137844271856225104565323175250016728219662271612159724937073551656787164784056873238336 else decodePage i 6636 6921 25 6 36 5 3 0 3821073720661253251951907624698656788703887592479163773852508877498728394545426409175883704056875951890837540379397505693257926623104564883422700828841866877219016729169662912036607400231916305769074420365721045937273071778750343915975630943740955320845233593929967515367836139778804954984756092989049269209970948502605732677100374594100159946970589131121337978126054262096385119533221813529297573100766860386271809599937983518280261653024303539785026092051372564977833117430054848))) else (if i < 6944 then (if i < 6880 then decodePage i 6675 6943 25 6 33 5 2 0 62276953985710940020709143346345403805519195010404004030002104764435201984730488277713056884520556748710801759605524642960266728348104080660208849990800635231018652323905709944992749261268732724467261071556441299084534466205961873697200462285476697428438063408943899470930003621916174431480743859540584697567355632010190468945977003378180263161732138689319546825010841144817654023987027667985587212099803429032984419253830456544516609677442496 else (if i < 6912 then decodePage i 6719 6973 25 7 31 4 2 0 4869853905855887977489844980986010006975654897433987457802677316228982542353299974519572707771479494441441875045982508018128238869782426486570224597186400459018744421380625353603667424569307738109452297856119698615304312152432574761928727241064738345687644619981674537551907433610681332740458010125547102503596711771801990584838692966869807916118996070718659000367973897524844610749062048501143765199275201663265267909622656 else decodePage i 6791 6987 25 6 40 4 2 1 2586966490461742590577319593364292912153368541999455375813174330271461861369326311130481030425437119355610432257125787004951325164954810924330650378066674914540360971709002447731450290318643300461713699065150793703896253595040986755710668142543484124052694301622304568157234319061454600942319019830569784742514979986715763083010651263848376043055176605112310612259264595269277910293705655343818212625738271060458607103830578587656713175382375987875957245994747914199934950579837895042653968189102983773031481152)) else (if i < 7008 then (if i < 6976 then decodePage i 6848 7002 26 6 34 5 2 0 74598812989696007732770682619143608805759763050488826852830778000401503708112432574944708855788408828681008354802362566287901196296359519068425914940297798511896828457860685573854987456807387388615789909191305572375316214230251620690855453926322974234955674593889197777583757608460708299347114691576338856033063698580149383879077087949967597450492475381004563948508183432782196093863647928897805708720215943502248893394907299310609614754196111342174144 else decodePage i 6895 7019 26 6 33 4 1 1 29004889389001237473854077959313661624886224981236717955402914636220935843371309076837889026279511222033694439070687252414071196861471512332578619803741009976196054925555298917186302842558200639216842035567837197294167491607028838850399408597564411298518268233907677331813508181059518594077130330259625033108382859269609838860185265281124087837172469763138982517651419150168623523200904196784427177402498642055334509054109054923177920) else (if i < 7040 then decodePage i 6956 7033 27 6 35 4 2 1 1469331604051359229378538891820088904078679853988574956538427588895677821206628669797883501500726437141391813852838882294779089112123617497525512139041602729360519991829407796952181836660424530473187913736072712073272624760355189690704475520784616323259537836547633858208108119349746469427102128116264113161735378616204948428380852729093963109100751304119079387879005020173609954701655839489147234167584764011053177522115841364864951905548569726494984231502604224 else decodePage i 0 0 0 13 37 13 2 5 9968111402036749249325439580386894465948516405925300220198387171954349751413837299732567538448977569658883158554725944668419672289512310348757221595947509762317809448055006020266284143341320003651483379372483552687226186621563045161581340426114690177533072013281891119492033668881492265886808938))))))))

end Unitary625Search

namespace Unitary625Search

def rangeOk (lo width : Nat) : Bool :=
  (List.range width).all (fun j => blockOk table 7054 (lo + j))

theorem rangeOk_get {lo width : Nat} (h : rangeOk lo width = true) (i : Nat)
    (hlo : lo ≤ i) (hhi : i < lo + width) : blockOk table 7054 i = true := by
  have hj : i - lo ∈ List.range width := List.mem_range.mpr (by omega)
  have hval := (List.all_eq_true.mp h) (i-lo) hj
  simpa only [Nat.add_sub_of_le hlo] using hval

end Unitary625Search

namespace Unitary625Search

theorem range_join {lo a b : Nat} (left : rangeOk lo a = true)
    (right : rangeOk (lo + a) b = true) : rangeOk lo (a + b) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  by_cases ha : j < a
  · exact rangeOk_get left (lo + j) (by omega) (by omega)
  · exact rangeOk_get right (lo + j) (by omega) (by omega)

end Unitary625Search

-- uses note #204514
namespace Unitary625Search

def cappedPositiveProducts : List Nat → Nat → List Nat
  | [], B => if B = 0 then [] else [1]
  | c :: xs, B =>
    cappedPositiveProducts xs B ++
      if c > B then []
      else (cappedPositiveProducts xs (B / c)).map (fun d => c * d)

def cappedSubProds (xs : List Nat) (B : Nat) : List Nat :=
  if xs.contains 0 then (subProds xs).filter (fun d => decide (d ≤ B))
  else cappedPositiveProducts xs B

theorem subProd_pos (xs : List Nat) (hx : 0 ∉ xs) : ∀ d ∈ subProds xs, 0 < d := by
  induction xs with
  | nil => simp [subProds]
  | cons c xs ih =>
    have hc0 : c ≠ 0 := fun h => hx (List.mem_cons.mpr (Or.inl h.symm))
    have hc : 0 < c := by omega
    have ht : 0 ∉ xs := fun h => hx (List.mem_cons_of_mem _ h)
    intro d hd
    simp only [subProds, List.mem_append, List.mem_map] at hd
    rcases hd with hd | ⟨k, hk, rfl⟩
    · exact ih ht d hd
    · exact Nat.mul_pos hc (ih ht k hk)

theorem cappedPositiveProducts_eq (xs : List Nat) (B : Nat) (hx : 0 ∉ xs) :
    cappedPositiveProducts xs B = (subProds xs).filter (fun d => decide (d ≤ B)) := by
  induction xs generalizing B with
  | nil => cases B <;> simp [cappedPositiveProducts, subProds]
  | cons c xs ih =>
    have hc0 : c ≠ 0 := fun h => hx (List.mem_cons.mpr (Or.inl h.symm))
    have hc : 0 < c := by omega
    have ht : 0 ∉ xs := fun h => hx (List.mem_cons_of_mem _ h)
    rw [cappedPositiveProducts, subProds, List.filter_append, ih _ ht, List.filter_map]
    by_cases hB : c > B
    · simp only [hB, if_true, List.append_nil, Function.comp_def]
      have hempty : (subProds xs).filter (fun d => decide (c * d ≤ B)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        have hbound := Nat.le_mul_of_pos_right c (subProd_pos xs ht d hd)
        simp [show ¬ c * d ≤ B by omega]
      rw [hempty]
      simp
    · simp only [hB, if_false, ih _ ht, Function.comp_def]
      have hfun : (fun d : Nat => decide (d ≤ B / c)) =
          (fun d : Nat => decide (c * d ≤ B)) := by
        funext d
        simp [Nat.le_div_iff_mul_le hc, Nat.mul_comm d c]
      rw [hfun]

theorem cappedSubProds_eq_filter (xs : List Nat) (B : Nat) :
    cappedSubProds xs B = (subProds xs).filter (fun d => decide (d ≤ B)) := by
  unfold cappedSubProds
  split
  · rfl
  · apply cappedPositiveProducts_eq
    simpa [List.contains_iff_mem] using ‹¬ xs.contains 0 = true›

theorem flatMap_filter_half (xs : List Nat) (B : Nat) (f : Nat → List Nat) :
    (xs.filter (fun d => decide (d ≤ B / 2))).flatMap f =
      xs.flatMap (fun d => if 2 * d > B then [] else f d) := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    by_cases hd : d ≤ B / 2
    · have hnot : ¬ 2 * d > B := by omega
      simp [hd, hnot, ih]
    · have hgt : 2 * d > B := by omega
      simp [hd, hgt, ih]

theorem cappedSubProds_flatMap (xs : List Nat) (B : Nat) (f : Nat → List Nat) :
    (cappedSubProds xs (B / 2)).flatMap f =
      (subProds xs).flatMap (fun d => if 2 * d > B then [] else f d) := by
  rw [cappedSubProds_eq_filter, flatMap_filter_half]

end Unitary625Search

namespace Unitary625Search

def withNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (Nat.succ k)

theorem withNat_eq {α : Type} (n : Nat) (f : Nat → α) : withNat n f = f n := by
  cases n <;> rfl

def withList {α : Type} : List Nat → (List Nat → α) → α
  | [], f => f []
  | x :: xs, f => withNat x fun y => withList xs fun ys => f (y :: ys)

theorem withList_eq {α : Type} (xs : List Nat) (f : List Nat → α) : withList xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [withList, withNat_eq, ih]

def withTotals {α : Type} (r : Totals) (f : Totals → α) : α :=
  withNat r.num fun a => withNat r.den fun b => withList r.free fun xs => f ⟨a,b,xs⟩

theorem withTotals_eq {α : Type} (r : Totals) (f : Totals → α) : withTotals r f = f r := by
  simp only [withTotals, withNat_eq, withList_eq]

def valuePossibilities (r : Totals) (N B : Nat) : List Nat :=
  (cappedSubProds r.free (B / 2)).flatMap fun d =>
    (List.range (r.ledger + 1)).flatMap fun j =>
      (powerCandidates (5 ^ j * d) N B).filter fun p =>
        decide (N ≤ p ∧ p < B ∧ p ≠ 5 ∧ p ≠ 79 ∧ p ≠ 157 ∧ p ≠ 313) &&
          !composite suggestedDivisor p

theorem valuePossibilities_eq (r : Totals) (N B : Nat) :
    valuePossibilities r N B = possibilities r N B := by
  unfold valuePossibilities possibilities
  rw [cappedSubProds_flatMap]

end Unitary625Search

namespace Unitary625Search

def foldSnapshot {α : Type} (rows : Nat → Row) :
    Nat → Nat → (Totals → Nat → α) → α
  | 0, _, done => withTotals (totals [79,157,313]) fun r => done r 3
  | k+1, i, done =>
    withNat (rows i).prime fun p => withNat (rows i).parent fun parent =>
      foldSnapshot rows k parent fun r _ =>
        withTotals (r.add p) fun s => withNat (p+1) (done s)

theorem foldSnapshot_eq {α : Type} (rows : Nat → Row) (k i : Nat) (f : Totals → Nat → α) :
    foldSnapshot rows k i f = f (snapshot rows k i).1 (snapshot rows k i).2 := by
  induction k generalizing i f with
  | zero => simp only [foldSnapshot, withTotals_eq, snapshot]
  | succ k ih => simp only [foldSnapshot, withNat_eq, ih, withTotals_eq, snapshot]

end Unitary625Search

namespace Unitary625Search

def fusedAll (r : Totals) (N B : Nat) (test : Nat → Bool) : Bool :=
  withNat r.ledger fun budget => withNat (B / 2) fun half =>
    (cappedSubProds r.free half).all fun d => withNat d fun d =>
      (List.range (budget+1)).all fun j => withNat (5^j*d) fun w =>
        withNat ((N / w).log2 + 1) fun lo => withNat ((B / w).log2 + 1) fun hi =>
          (List.range (hi-lo)).all fun a => withNat (2^(lo+a)*w-1) fun p =>
            !(decide (N ≤ p ∧ p < B ∧ p ≠ 5 ∧ p ≠ 79 ∧ p ≠ 157 ∧ p ≠ 313) &&
              !(withNat (suggestedDivisor p) fun v => decide (1 < v ∧ v < p ∧ p % v = 0))) || test p

theorem fusedAll_eq (r : Totals) (N B : Nat) (test : Nat → Bool) :
    fusedAll r N B test = (possibilities r N B).all test := by
  rw [← valuePossibilities_eq]
  simp only [fusedAll, valuePossibilities, powerCandidates, composite, withNat_eq, List.all_flatMap,
    List.all_filter, List.all_map, Function.comp_def]

end Unitary625Search

namespace Unitary625Search

def allProducts (test : Nat → Bool) : List Nat → Nat → Nat → Bool
  | [], cap, d => cap = 0 || test d
  | c::cs, cap, d =>
    allProducts test cs cap d &&
      (c > cap || withNat (cap/c) fun next => withNat (c*d) fun x => allProducts test cs next x)

def geometricAll (mul : Nat) (test : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | k+1, x => test x && withNat (mul*x) (geometricAll mul test k)

def streamAll (r : Totals) (N B : Nat) (test : Nat → Bool) : Bool :=
  if r.free.contains 0 then fusedAll r N B test else
  withNat r.ledger fun budget => withNat (B/2) fun half =>
    allProducts (fun d => geometricAll 5 (fun w =>
      withNat ((N/w).log2+1) fun lo => withNat ((B/w).log2+1) fun hi =>
        withNat (2^lo*w) fun start => geometricAll 2 (fun v => withNat (v-1) fun p =>
          !(decide (N ≤ p ∧ p < B ∧ p ≠ 5 ∧ p ≠ 79 ∧ p ≠ 157 ∧ p ≠ 313) &&
            !(withNat (suggestedDivisor p) fun f => decide (1 < f ∧ f < p ∧ p % f = 0))) || test p)
          (hi-lo) start) (budget+1) d) r.free half 1

theorem allProducts_eq (test : Nat → Bool) (cs : List Nat) (cap d : Nat) :
    allProducts test cs cap d = (cappedPositiveProducts cs cap).all (fun x => test (x*d)) := by
  induction cs generalizing cap d with
  | nil =>
    by_cases h : cap = 0 <;> simp [allProducts, cappedPositiveProducts, h]
  | cons c cs ih =>
    by_cases h : c > cap <;>
      simp [allProducts, cappedPositiveProducts, h, withNat_eq, ih, List.all_append, List.all_map,
        Function.comp_def, Nat.mul_comm, Nat.mul_left_comm]

theorem geometricAll_eq (mul : Nat) (test : Nat → Bool) (k x : Nat) :
    geometricAll mul test k x = (List.range k).all (fun i => test (mul^i*x)) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [geometricAll, withNat_eq, ih, List.range_succ_eq_map, List.all_cons,
      List.all_map, Function.comp_def, Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_assoc]

theorem streamAll_eq (r : Totals) (N B : Nat) (test : Nat → Bool) :
    streamAll r N B test = (possibilities r N B).all test := by
  rw [← fusedAll_eq]
  unfold streamAll
  split
  · rfl
  · rename_i h
    have hc : cappedSubProds r.free (B/2) = cappedPositiveProducts r.free (B/2) := if_neg h
    simp only [fusedAll, hc, withNat_eq, allProducts_eq,
      geometricAll_eq, Nat.mul_one, Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

def streamFast : Nat → Totals → Nat → Bool
  | 0, r, N => withTotals r fun r => tooLarge r || smallTail r (r.free.length+r.ledger) N
  | k+1, r, N => withTotals r fun r =>
    withNat (r.free.length+r.ledger) fun t => withNat (nextThreshold r N) fun J =>
      tooLarge r || smallTail r t J || (withNat (lastThreshold r t J) fun B =>
        smallTail r t B && streamAll r J B (fun p => smallTail r t p || streamFast k (r.add p) (p+1)))

theorem streamFast_eq (k : Nat) (r : Totals) (N : Nat) : streamFast k r N = fastAudit k r N := by
  induction k generalizing r N with
  | zero => simp only [streamFast, withTotals_eq, fastAudit]
  | succ k ih => simp only [streamFast, withTotals_eq, withNat_eq, streamAll_eq, ih, fastAudit]

def streamCut (k : Nat) (r : Totals) (N : Nat) (heavy : List Nat) : Bool :=
  withTotals r fun r => withNat (r.free.length+r.ledger) fun t => withNat (nextThreshold r N) fun J =>
    tooLarge r || smallTail r t J || (withNat (lastThreshold r t J) fun B =>
      smallTail r t B && streamAll r J B (fun p => smallTail r t p || heavy.contains p || streamFast k (r.add p) (p+1)))

theorem streamCut_eq (k : Nat) (r : Totals) (N : Nat) (heavy : List Nat) :
    streamCut k r N heavy = cutAudit k r N heavy := by
  simp only [streamCut, withTotals_eq, withNat_eq, streamAll_eq, streamFast_eq, cutAudit]

def streamBlock (rows : Nat → Row) (size i : Nat) : Bool :=
  let v := rows i
  let ids := childIds v
  decide (v.depth < 42) &&
    (ids.all fun j => decide (j < size ∧ (rows j).parent = i ∧ (rows j).depth = v.depth + 1)) &&
    withNat (42-v.depth-1) fun k => withList (ids.map fun j => (rows j).prime) fun ps =>
      foldSnapshot rows v.depth i fun r n => streamCut k r n ps

def streamRange (lo width : Nat) : Bool :=
  (List.range width).all (fun j => streamBlock table 7054 (lo+j))

theorem streamRange_eq (lo width : Nat) : streamRange lo width = rangeOk lo width := by
  simp only [streamRange, rangeOk, streamBlock, blockOk, withNat_eq, withList_eq,
    foldSnapshot_eq, streamCut_eq]

end Unitary625Search

/-! The exact Left to Solve step follows from the finite certificate. -/
namespace Unitary625Search
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK54)

theorem base_down : downward [79,157,313] := by
  intro x hx c hc hc2 hc5 hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl
  · change c ∣ 2^4 * 5 at hd
    rcases hc.dvd_mul.mp hd with h | h
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h))).elim
    · exact (hc5 ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h)).elim
  · change c ∣ 2 * 79 at hd
    rcases hc.dvd_mul.mp hd with h | h
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h)).elim
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h)
  · change c ∣ 2 * 157 at hd
    rcases hc.dvd_mul.mp hd with h | h
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h)).elim
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h))

theorem fixed_core {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (ha4 : padicValNat 2 n % 4 = 2)
    (verified : fastAudit 42 (totals [79,157,313]) 3 = true) :
    padicValNat 2 n < 128 := by
  by_contra! hm
  obtain ⟨hP, h5P, E⟩ := setup h hS
  rw [he] at E
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) = P at hP E h5P
  generalize padicValNat 2 n = m at E ha4 hm
  have hn5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ := facts hP hK54 E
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
  refine fast_sound C h5P 42 [79,157,313] 3 verified ?_ base_down (by decide)
  refine ⟨?_, by decide, by simp, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · intro p hp hlt
    have := (hP p hp).1.two_le
    have := (hP p hp).2
    omega

theorem checked_step (verified : fastAudit 42 (totals [79,157,313]) 3 = true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨127, fun n h hS he ha4 _ _ _ _ _ => ?_⟩
  have := fixed_core h hS he ha4 verified
  omega

end Unitary625Search

namespace Unitary625Search

set_option maxHeartbeats 0 in
theorem rows0 : rangeOk 0 8 = true := by
  rw [← streamRange_eq 0 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows8 : rangeOk 8 8 = true := by
  rw [← streamRange_eq 8 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows16 : rangeOk 16 8 = true := by
  rw [← streamRange_eq 16 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows24 : rangeOk 24 8 = true := by
  rw [← streamRange_eq 24 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows32 : rangeOk 32 8 = true := by
  rw [← streamRange_eq 32 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows40 : rangeOk 40 8 = true := by
  rw [← streamRange_eq 40 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows48 : rangeOk 48 8 = true := by
  rw [← streamRange_eq 48 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows56 : rangeOk 56 8 = true := by
  rw [← streamRange_eq 56 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows64 : rangeOk 64 8 = true := by
  rw [← streamRange_eq 64 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows72 : rangeOk 72 8 = true := by
  rw [← streamRange_eq 72 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows80 : rangeOk 80 8 = true := by
  rw [← streamRange_eq 80 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows88 : rangeOk 88 8 = true := by
  rw [← streamRange_eq 88 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows96 : rangeOk 96 8 = true := by
  rw [← streamRange_eq 96 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows104 : rangeOk 104 8 = true := by
  rw [← streamRange_eq 104 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows112 : rangeOk 112 8 = true := by
  rw [← streamRange_eq 112 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows120 : rangeOk 120 8 = true := by
  rw [← streamRange_eq 120 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows128 : rangeOk 128 8 = true := by
  rw [← streamRange_eq 128 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows136 : rangeOk 136 8 = true := by
  rw [← streamRange_eq 136 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows144 : rangeOk 144 8 = true := by
  rw [← streamRange_eq 144 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows152 : rangeOk 152 8 = true := by
  rw [← streamRange_eq 152 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows160 : rangeOk 160 8 = true := by
  rw [← streamRange_eq 160 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows168 : rangeOk 168 8 = true := by
  rw [← streamRange_eq 168 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows176 : rangeOk 176 8 = true := by
  rw [← streamRange_eq 176 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows184 : rangeOk 184 8 = true := by
  rw [← streamRange_eq 184 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows192 : rangeOk 192 8 = true := by
  rw [← streamRange_eq 192 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows200 : rangeOk 200 8 = true := by
  rw [← streamRange_eq 200 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows208 : rangeOk 208 8 = true := by
  rw [← streamRange_eq 208 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows216 : rangeOk 216 8 = true := by
  rw [← streamRange_eq 216 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows224 : rangeOk 224 8 = true := by
  rw [← streamRange_eq 224 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows232 : rangeOk 232 8 = true := by
  rw [← streamRange_eq 232 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows240 : rangeOk 240 8 = true := by
  rw [← streamRange_eq 240 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows248 : rangeOk 248 8 = true := by
  rw [← streamRange_eq 248 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows256 : rangeOk 256 8 = true := by
  rw [← streamRange_eq 256 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows264 : rangeOk 264 8 = true := by
  rw [← streamRange_eq 264 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows272 : rangeOk 272 8 = true := by
  rw [← streamRange_eq 272 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows280 : rangeOk 280 8 = true := by
  rw [← streamRange_eq 280 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows288 : rangeOk 288 8 = true := by
  rw [← streamRange_eq 288 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows296 : rangeOk 296 8 = true := by
  rw [← streamRange_eq 296 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows304 : rangeOk 304 8 = true := by
  rw [← streamRange_eq 304 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows312 : rangeOk 312 8 = true := by
  rw [← streamRange_eq 312 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows320 : rangeOk 320 8 = true := by
  rw [← streamRange_eq 320 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows328 : rangeOk 328 8 = true := by
  rw [← streamRange_eq 328 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows336 : rangeOk 336 8 = true := by
  rw [← streamRange_eq 336 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows344 : rangeOk 344 8 = true := by
  rw [← streamRange_eq 344 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows352 : rangeOk 352 8 = true := by
  rw [← streamRange_eq 352 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows360 : rangeOk 360 8 = true := by
  rw [← streamRange_eq 360 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows368 : rangeOk 368 8 = true := by
  rw [← streamRange_eq 368 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows376 : rangeOk 376 8 = true := by
  rw [← streamRange_eq 376 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows384 : rangeOk 384 8 = true := by
  rw [← streamRange_eq 384 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows392 : rangeOk 392 8 = true := by
  rw [← streamRange_eq 392 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows400 : rangeOk 400 8 = true := by
  rw [← streamRange_eq 400 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows408 : rangeOk 408 8 = true := by
  rw [← streamRange_eq 408 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows416L : rangeOk 416 4 = true := by
  rw [← streamRange_eq 416 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows416R : rangeOk 420 4 = true := by
  rw [← streamRange_eq 420 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows416 : rangeOk 416 8 = true := @range_join 416 4 4 rows416L rows416R

set_option maxHeartbeats 0 in
theorem rows424L : rangeOk 424 4 = true := by
  rw [← streamRange_eq 424 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows424R : rangeOk 428 4 = true := by
  rw [← streamRange_eq 428 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows424 : rangeOk 424 8 = true := @range_join 424 4 4 rows424L rows424R

set_option maxHeartbeats 0 in
theorem rows432 : rangeOk 432 8 = true := by
  rw [← streamRange_eq 432 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows440 : rangeOk 440 8 = true := by
  rw [← streamRange_eq 440 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows448L : rangeOk 448 4 = true := by
  rw [← streamRange_eq 448 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows448R : rangeOk 452 4 = true := by
  rw [← streamRange_eq 452 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows448 : rangeOk 448 8 = true := @range_join 448 4 4 rows448L rows448R

set_option maxHeartbeats 0 in
theorem rows456L : rangeOk 456 4 = true := by
  rw [← streamRange_eq 456 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows456R : rangeOk 460 4 = true := by
  rw [← streamRange_eq 460 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows456 : rangeOk 456 8 = true := @range_join 456 4 4 rows456L rows456R

set_option maxHeartbeats 0 in
theorem rows464 : rangeOk 464 8 = true := by
  rw [← streamRange_eq 464 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows472 : rangeOk 472 8 = true := by
  rw [← streamRange_eq 472 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows480 : rangeOk 480 8 = true := by
  rw [← streamRange_eq 480 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows488 : rangeOk 488 8 = true := by
  rw [← streamRange_eq 488 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows496L : rangeOk 496 4 = true := by
  rw [← streamRange_eq 496 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows496R : rangeOk 500 4 = true := by
  rw [← streamRange_eq 500 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows496 : rangeOk 496 8 = true := @range_join 496 4 4 rows496L rows496R

set_option maxHeartbeats 0 in
theorem rows504 : rangeOk 504 8 = true := by
  rw [← streamRange_eq 504 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows512 : rangeOk 512 8 = true := by
  rw [← streamRange_eq 512 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows520 : rangeOk 520 8 = true := by
  rw [← streamRange_eq 520 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows528 : rangeOk 528 8 = true := by
  rw [← streamRange_eq 528 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows536 : rangeOk 536 8 = true := by
  rw [← streamRange_eq 536 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows544 : rangeOk 544 8 = true := by
  rw [← streamRange_eq 544 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows552 : rangeOk 552 8 = true := by
  rw [← streamRange_eq 552 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows560 : rangeOk 560 8 = true := by
  rw [← streamRange_eq 560 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows568 : rangeOk 568 8 = true := by
  rw [← streamRange_eq 568 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows576 : rangeOk 576 8 = true := by
  rw [← streamRange_eq 576 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows584 : rangeOk 584 8 = true := by
  rw [← streamRange_eq 584 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows592 : rangeOk 592 8 = true := by
  rw [← streamRange_eq 592 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows600 : rangeOk 600 8 = true := by
  rw [← streamRange_eq 600 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows608 : rangeOk 608 8 = true := by
  rw [← streamRange_eq 608 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows616 : rangeOk 616 8 = true := by
  rw [← streamRange_eq 616 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows624 : rangeOk 624 8 = true := by
  rw [← streamRange_eq 624 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows632 : rangeOk 632 8 = true := by
  rw [← streamRange_eq 632 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows640L : rangeOk 640 4 = true := by
  rw [← streamRange_eq 640 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows640R : rangeOk 644 4 = true := by
  rw [← streamRange_eq 644 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows640 : rangeOk 640 8 = true := @range_join 640 4 4 rows640L rows640R

set_option maxHeartbeats 0 in
theorem rows648 : rangeOk 648 8 = true := by
  rw [← streamRange_eq 648 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows656 : rangeOk 656 8 = true := by
  rw [← streamRange_eq 656 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows664 : rangeOk 664 8 = true := by
  rw [← streamRange_eq 664 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows672 : rangeOk 672 8 = true := by
  rw [← streamRange_eq 672 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows680L : rangeOk 680 4 = true := by
  rw [← streamRange_eq 680 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows680R : rangeOk 684 4 = true := by
  rw [← streamRange_eq 684 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows680 : rangeOk 680 8 = true := @range_join 680 4 4 rows680L rows680R

set_option maxHeartbeats 0 in
theorem rows688L : rangeOk 688 4 = true := by
  rw [← streamRange_eq 688 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows688R : rangeOk 692 4 = true := by
  rw [← streamRange_eq 692 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows688 : rangeOk 688 8 = true := @range_join 688 4 4 rows688L rows688R

set_option maxHeartbeats 0 in
theorem rows696L : rangeOk 696 4 = true := by
  rw [← streamRange_eq 696 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows696R : rangeOk 700 4 = true := by
  rw [← streamRange_eq 700 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows696 : rangeOk 696 8 = true := @range_join 696 4 4 rows696L rows696R

set_option maxHeartbeats 0 in
theorem rows704L : rangeOk 704 4 = true := by
  rw [← streamRange_eq 704 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows704R : rangeOk 708 4 = true := by
  rw [← streamRange_eq 708 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows704 : rangeOk 704 8 = true := @range_join 704 4 4 rows704L rows704R

set_option maxHeartbeats 0 in
theorem rows712L : rangeOk 712 4 = true := by
  rw [← streamRange_eq 712 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows712R : rangeOk 716 4 = true := by
  rw [← streamRange_eq 716 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows712 : rangeOk 712 8 = true := @range_join 712 4 4 rows712L rows712R

set_option maxHeartbeats 0 in
theorem rows720L : rangeOk 720 4 = true := by
  rw [← streamRange_eq 720 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows720R : rangeOk 724 4 = true := by
  rw [← streamRange_eq 724 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows720 : rangeOk 720 8 = true := @range_join 720 4 4 rows720L rows720R

set_option maxHeartbeats 0 in
theorem rows728L : rangeOk 728 4 = true := by
  rw [← streamRange_eq 728 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows728R : rangeOk 732 4 = true := by
  rw [← streamRange_eq 732 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows728 : rangeOk 728 8 = true := @range_join 728 4 4 rows728L rows728R

set_option maxHeartbeats 0 in
theorem rows736 : rangeOk 736 8 = true := by
  rw [← streamRange_eq 736 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows744 : rangeOk 744 8 = true := by
  rw [← streamRange_eq 744 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows752L : rangeOk 752 4 = true := by
  rw [← streamRange_eq 752 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows752R : rangeOk 756 4 = true := by
  rw [← streamRange_eq 756 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows752 : rangeOk 752 8 = true := @range_join 752 4 4 rows752L rows752R

set_option maxHeartbeats 0 in
theorem rows760L : rangeOk 760 4 = true := by
  rw [← streamRange_eq 760 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows760R : rangeOk 764 4 = true := by
  rw [← streamRange_eq 764 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows760 : rangeOk 760 8 = true := @range_join 760 4 4 rows760L rows760R

set_option maxHeartbeats 0 in
theorem rows768L : rangeOk 768 4 = true := by
  rw [← streamRange_eq 768 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows768R : rangeOk 772 4 = true := by
  rw [← streamRange_eq 772 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows768 : rangeOk 768 8 = true := @range_join 768 4 4 rows768L rows768R

set_option maxHeartbeats 0 in
theorem rows776L : rangeOk 776 4 = true := by
  rw [← streamRange_eq 776 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows776R : rangeOk 780 4 = true := by
  rw [← streamRange_eq 780 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows776 : rangeOk 776 8 = true := @range_join 776 4 4 rows776L rows776R

set_option maxHeartbeats 0 in
theorem rows784 : rangeOk 784 8 = true := by
  rw [← streamRange_eq 784 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows792 : rangeOk 792 8 = true := by
  rw [← streamRange_eq 792 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows800 : rangeOk 800 8 = true := by
  rw [← streamRange_eq 800 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows808 : rangeOk 808 8 = true := by
  rw [← streamRange_eq 808 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows816 : rangeOk 816 8 = true := by
  rw [← streamRange_eq 816 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows824 : rangeOk 824 8 = true := by
  rw [← streamRange_eq 824 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows832 : rangeOk 832 8 = true := by
  rw [← streamRange_eq 832 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows840 : rangeOk 840 8 = true := by
  rw [← streamRange_eq 840 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows848 : rangeOk 848 8 = true := by
  rw [← streamRange_eq 848 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows856 : rangeOk 856 8 = true := by
  rw [← streamRange_eq 856 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows864 : rangeOk 864 8 = true := by
  rw [← streamRange_eq 864 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows872 : rangeOk 872 8 = true := by
  rw [← streamRange_eq 872 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows880 : rangeOk 880 8 = true := by
  rw [← streamRange_eq 880 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows888 : rangeOk 888 8 = true := by
  rw [← streamRange_eq 888 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows896 : rangeOk 896 8 = true := by
  rw [← streamRange_eq 896 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows904 : rangeOk 904 8 = true := by
  rw [← streamRange_eq 904 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows912 : rangeOk 912 8 = true := by
  rw [← streamRange_eq 912 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows920 : rangeOk 920 8 = true := by
  rw [← streamRange_eq 920 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows928 : rangeOk 928 8 = true := by
  rw [← streamRange_eq 928 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows936 : rangeOk 936 8 = true := by
  rw [← streamRange_eq 936 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows944 : rangeOk 944 8 = true := by
  rw [← streamRange_eq 944 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows952 : rangeOk 952 8 = true := by
  rw [← streamRange_eq 952 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows960 : rangeOk 960 8 = true := by
  rw [← streamRange_eq 960 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows968 : rangeOk 968 8 = true := by
  rw [← streamRange_eq 968 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows976 : rangeOk 976 8 = true := by
  rw [← streamRange_eq 976 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows984 : rangeOk 984 8 = true := by
  rw [← streamRange_eq 984 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows992 : rangeOk 992 8 = true := by
  rw [← streamRange_eq 992 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1000 : rangeOk 1000 8 = true := by
  rw [← streamRange_eq 1000 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1008 : rangeOk 1008 8 = true := by
  rw [← streamRange_eq 1008 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1016 : rangeOk 1016 8 = true := by
  rw [← streamRange_eq 1016 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1024 : rangeOk 1024 8 = true := by
  rw [← streamRange_eq 1024 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1032 : rangeOk 1032 8 = true := by
  rw [← streamRange_eq 1032 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1040 : rangeOk 1040 8 = true := by
  rw [← streamRange_eq 1040 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1048 : rangeOk 1048 8 = true := by
  rw [← streamRange_eq 1048 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1056 : rangeOk 1056 8 = true := by
  rw [← streamRange_eq 1056 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1064 : rangeOk 1064 8 = true := by
  rw [← streamRange_eq 1064 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1072 : rangeOk 1072 8 = true := by
  rw [← streamRange_eq 1072 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1080 : rangeOk 1080 8 = true := by
  rw [← streamRange_eq 1080 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1088 : rangeOk 1088 8 = true := by
  rw [← streamRange_eq 1088 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1096 : rangeOk 1096 8 = true := by
  rw [← streamRange_eq 1096 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1104 : rangeOk 1104 8 = true := by
  rw [← streamRange_eq 1104 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1112 : rangeOk 1112 8 = true := by
  rw [← streamRange_eq 1112 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1120 : rangeOk 1120 8 = true := by
  rw [← streamRange_eq 1120 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1128 : rangeOk 1128 8 = true := by
  rw [← streamRange_eq 1128 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1136 : rangeOk 1136 8 = true := by
  rw [← streamRange_eq 1136 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1144 : rangeOk 1144 8 = true := by
  rw [← streamRange_eq 1144 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1152 : rangeOk 1152 8 = true := by
  rw [← streamRange_eq 1152 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1160 : rangeOk 1160 8 = true := by
  rw [← streamRange_eq 1160 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1168 : rangeOk 1168 8 = true := by
  rw [← streamRange_eq 1168 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1176 : rangeOk 1176 8 = true := by
  rw [← streamRange_eq 1176 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1184 : rangeOk 1184 8 = true := by
  rw [← streamRange_eq 1184 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1192 : rangeOk 1192 8 = true := by
  rw [← streamRange_eq 1192 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1200 : rangeOk 1200 8 = true := by
  rw [← streamRange_eq 1200 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1208 : rangeOk 1208 8 = true := by
  rw [← streamRange_eq 1208 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1216 : rangeOk 1216 8 = true := by
  rw [← streamRange_eq 1216 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1224 : rangeOk 1224 8 = true := by
  rw [← streamRange_eq 1224 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1232 : rangeOk 1232 8 = true := by
  rw [← streamRange_eq 1232 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1240 : rangeOk 1240 8 = true := by
  rw [← streamRange_eq 1240 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1248 : rangeOk 1248 8 = true := by
  rw [← streamRange_eq 1248 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1256 : rangeOk 1256 8 = true := by
  rw [← streamRange_eq 1256 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1264 : rangeOk 1264 8 = true := by
  rw [← streamRange_eq 1264 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1272 : rangeOk 1272 8 = true := by
  rw [← streamRange_eq 1272 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1280 : rangeOk 1280 8 = true := by
  rw [← streamRange_eq 1280 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1288 : rangeOk 1288 8 = true := by
  rw [← streamRange_eq 1288 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1296 : rangeOk 1296 8 = true := by
  rw [← streamRange_eq 1296 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1304 : rangeOk 1304 8 = true := by
  rw [← streamRange_eq 1304 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1312 : rangeOk 1312 8 = true := by
  rw [← streamRange_eq 1312 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1320 : rangeOk 1320 8 = true := by
  rw [← streamRange_eq 1320 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1328 : rangeOk 1328 8 = true := by
  rw [← streamRange_eq 1328 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1336 : rangeOk 1336 8 = true := by
  rw [← streamRange_eq 1336 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1344 : rangeOk 1344 8 = true := by
  rw [← streamRange_eq 1344 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1352 : rangeOk 1352 8 = true := by
  rw [← streamRange_eq 1352 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1360 : rangeOk 1360 8 = true := by
  rw [← streamRange_eq 1360 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1368 : rangeOk 1368 8 = true := by
  rw [← streamRange_eq 1368 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1376 : rangeOk 1376 8 = true := by
  rw [← streamRange_eq 1376 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1384 : rangeOk 1384 8 = true := by
  rw [← streamRange_eq 1384 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1392 : rangeOk 1392 8 = true := by
  rw [← streamRange_eq 1392 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1400 : rangeOk 1400 8 = true := by
  rw [← streamRange_eq 1400 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1408 : rangeOk 1408 8 = true := by
  rw [← streamRange_eq 1408 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1416 : rangeOk 1416 8 = true := by
  rw [← streamRange_eq 1416 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1424 : rangeOk 1424 8 = true := by
  rw [← streamRange_eq 1424 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1432 : rangeOk 1432 8 = true := by
  rw [← streamRange_eq 1432 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1440 : rangeOk 1440 8 = true := by
  rw [← streamRange_eq 1440 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1448 : rangeOk 1448 8 = true := by
  rw [← streamRange_eq 1448 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1456 : rangeOk 1456 8 = true := by
  rw [← streamRange_eq 1456 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1464 : rangeOk 1464 8 = true := by
  rw [← streamRange_eq 1464 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1472 : rangeOk 1472 8 = true := by
  rw [← streamRange_eq 1472 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1480 : rangeOk 1480 8 = true := by
  rw [← streamRange_eq 1480 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1488 : rangeOk 1488 8 = true := by
  rw [← streamRange_eq 1488 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1496 : rangeOk 1496 8 = true := by
  rw [← streamRange_eq 1496 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1504 : rangeOk 1504 8 = true := by
  rw [← streamRange_eq 1504 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1512 : rangeOk 1512 8 = true := by
  rw [← streamRange_eq 1512 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1520 : rangeOk 1520 8 = true := by
  rw [← streamRange_eq 1520 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1528 : rangeOk 1528 8 = true := by
  rw [← streamRange_eq 1528 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1536 : rangeOk 1536 8 = true := by
  rw [← streamRange_eq 1536 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1544 : rangeOk 1544 8 = true := by
  rw [← streamRange_eq 1544 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1552 : rangeOk 1552 8 = true := by
  rw [← streamRange_eq 1552 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1560 : rangeOk 1560 8 = true := by
  rw [← streamRange_eq 1560 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1568 : rangeOk 1568 8 = true := by
  rw [← streamRange_eq 1568 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1576 : rangeOk 1576 8 = true := by
  rw [← streamRange_eq 1576 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1584 : rangeOk 1584 8 = true := by
  rw [← streamRange_eq 1584 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1592 : rangeOk 1592 8 = true := by
  rw [← streamRange_eq 1592 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1600 : rangeOk 1600 8 = true := by
  rw [← streamRange_eq 1600 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1608 : rangeOk 1608 8 = true := by
  rw [← streamRange_eq 1608 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1616 : rangeOk 1616 8 = true := by
  rw [← streamRange_eq 1616 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1624 : rangeOk 1624 8 = true := by
  rw [← streamRange_eq 1624 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1632 : rangeOk 1632 8 = true := by
  rw [← streamRange_eq 1632 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1640 : rangeOk 1640 8 = true := by
  rw [← streamRange_eq 1640 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1648 : rangeOk 1648 8 = true := by
  rw [← streamRange_eq 1648 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1656 : rangeOk 1656 8 = true := by
  rw [← streamRange_eq 1656 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1664 : rangeOk 1664 8 = true := by
  rw [← streamRange_eq 1664 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1672 : rangeOk 1672 8 = true := by
  rw [← streamRange_eq 1672 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1680 : rangeOk 1680 8 = true := by
  rw [← streamRange_eq 1680 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1688 : rangeOk 1688 8 = true := by
  rw [← streamRange_eq 1688 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1696 : rangeOk 1696 8 = true := by
  rw [← streamRange_eq 1696 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1704 : rangeOk 1704 8 = true := by
  rw [← streamRange_eq 1704 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1712 : rangeOk 1712 8 = true := by
  rw [← streamRange_eq 1712 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1720 : rangeOk 1720 8 = true := by
  rw [← streamRange_eq 1720 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1728 : rangeOk 1728 8 = true := by
  rw [← streamRange_eq 1728 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1736 : rangeOk 1736 8 = true := by
  rw [← streamRange_eq 1736 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1744 : rangeOk 1744 8 = true := by
  rw [← streamRange_eq 1744 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1752 : rangeOk 1752 8 = true := by
  rw [← streamRange_eq 1752 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1760 : rangeOk 1760 8 = true := by
  rw [← streamRange_eq 1760 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1768 : rangeOk 1768 8 = true := by
  rw [← streamRange_eq 1768 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1776 : rangeOk 1776 8 = true := by
  rw [← streamRange_eq 1776 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1784 : rangeOk 1784 8 = true := by
  rw [← streamRange_eq 1784 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1792 : rangeOk 1792 8 = true := by
  rw [← streamRange_eq 1792 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1800 : rangeOk 1800 8 = true := by
  rw [← streamRange_eq 1800 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1808 : rangeOk 1808 8 = true := by
  rw [← streamRange_eq 1808 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1816 : rangeOk 1816 8 = true := by
  rw [← streamRange_eq 1816 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1824 : rangeOk 1824 8 = true := by
  rw [← streamRange_eq 1824 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1832 : rangeOk 1832 8 = true := by
  rw [← streamRange_eq 1832 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1840 : rangeOk 1840 8 = true := by
  rw [← streamRange_eq 1840 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1848 : rangeOk 1848 8 = true := by
  rw [← streamRange_eq 1848 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1856 : rangeOk 1856 8 = true := by
  rw [← streamRange_eq 1856 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1864 : rangeOk 1864 8 = true := by
  rw [← streamRange_eq 1864 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1872 : rangeOk 1872 8 = true := by
  rw [← streamRange_eq 1872 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1880 : rangeOk 1880 8 = true := by
  rw [← streamRange_eq 1880 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1888 : rangeOk 1888 8 = true := by
  rw [← streamRange_eq 1888 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1896 : rangeOk 1896 8 = true := by
  rw [← streamRange_eq 1896 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1904 : rangeOk 1904 8 = true := by
  rw [← streamRange_eq 1904 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1912 : rangeOk 1912 8 = true := by
  rw [← streamRange_eq 1912 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1920 : rangeOk 1920 8 = true := by
  rw [← streamRange_eq 1920 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1928 : rangeOk 1928 8 = true := by
  rw [← streamRange_eq 1928 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1936 : rangeOk 1936 8 = true := by
  rw [← streamRange_eq 1936 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1944 : rangeOk 1944 8 = true := by
  rw [← streamRange_eq 1944 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1952 : rangeOk 1952 8 = true := by
  rw [← streamRange_eq 1952 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1960 : rangeOk 1960 8 = true := by
  rw [← streamRange_eq 1960 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1968 : rangeOk 1968 8 = true := by
  rw [← streamRange_eq 1968 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1976 : rangeOk 1976 8 = true := by
  rw [← streamRange_eq 1976 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1984 : rangeOk 1984 8 = true := by
  rw [← streamRange_eq 1984 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows1992 : rangeOk 1992 8 = true := by
  rw [← streamRange_eq 1992 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2000 : rangeOk 2000 8 = true := by
  rw [← streamRange_eq 2000 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2008 : rangeOk 2008 8 = true := by
  rw [← streamRange_eq 2008 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2016 : rangeOk 2016 8 = true := by
  rw [← streamRange_eq 2016 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2024 : rangeOk 2024 8 = true := by
  rw [← streamRange_eq 2024 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2032 : rangeOk 2032 8 = true := by
  rw [← streamRange_eq 2032 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2040 : rangeOk 2040 8 = true := by
  rw [← streamRange_eq 2040 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2048 : rangeOk 2048 8 = true := by
  rw [← streamRange_eq 2048 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2056 : rangeOk 2056 8 = true := by
  rw [← streamRange_eq 2056 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2064 : rangeOk 2064 8 = true := by
  rw [← streamRange_eq 2064 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2072 : rangeOk 2072 8 = true := by
  rw [← streamRange_eq 2072 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2080 : rangeOk 2080 8 = true := by
  rw [← streamRange_eq 2080 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2088 : rangeOk 2088 8 = true := by
  rw [← streamRange_eq 2088 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2096 : rangeOk 2096 8 = true := by
  rw [← streamRange_eq 2096 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2104 : rangeOk 2104 8 = true := by
  rw [← streamRange_eq 2104 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2112 : rangeOk 2112 8 = true := by
  rw [← streamRange_eq 2112 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2120 : rangeOk 2120 8 = true := by
  rw [← streamRange_eq 2120 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2128 : rangeOk 2128 8 = true := by
  rw [← streamRange_eq 2128 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2136 : rangeOk 2136 8 = true := by
  rw [← streamRange_eq 2136 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2144 : rangeOk 2144 8 = true := by
  rw [← streamRange_eq 2144 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2152 : rangeOk 2152 8 = true := by
  rw [← streamRange_eq 2152 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2160 : rangeOk 2160 8 = true := by
  rw [← streamRange_eq 2160 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2168 : rangeOk 2168 8 = true := by
  rw [← streamRange_eq 2168 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2176 : rangeOk 2176 8 = true := by
  rw [← streamRange_eq 2176 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2184 : rangeOk 2184 8 = true := by
  rw [← streamRange_eq 2184 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2192 : rangeOk 2192 8 = true := by
  rw [← streamRange_eq 2192 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2200 : rangeOk 2200 8 = true := by
  rw [← streamRange_eq 2200 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2208 : rangeOk 2208 8 = true := by
  rw [← streamRange_eq 2208 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2216 : rangeOk 2216 8 = true := by
  rw [← streamRange_eq 2216 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2224 : rangeOk 2224 8 = true := by
  rw [← streamRange_eq 2224 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2232 : rangeOk 2232 8 = true := by
  rw [← streamRange_eq 2232 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2240 : rangeOk 2240 8 = true := by
  rw [← streamRange_eq 2240 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2248 : rangeOk 2248 8 = true := by
  rw [← streamRange_eq 2248 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2256 : rangeOk 2256 8 = true := by
  rw [← streamRange_eq 2256 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2264 : rangeOk 2264 8 = true := by
  rw [← streamRange_eq 2264 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2272 : rangeOk 2272 8 = true := by
  rw [← streamRange_eq 2272 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2280 : rangeOk 2280 8 = true := by
  rw [← streamRange_eq 2280 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2288 : rangeOk 2288 8 = true := by
  rw [← streamRange_eq 2288 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2296 : rangeOk 2296 8 = true := by
  rw [← streamRange_eq 2296 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2304 : rangeOk 2304 8 = true := by
  rw [← streamRange_eq 2304 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2312 : rangeOk 2312 8 = true := by
  rw [← streamRange_eq 2312 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2320 : rangeOk 2320 8 = true := by
  rw [← streamRange_eq 2320 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2328 : rangeOk 2328 8 = true := by
  rw [← streamRange_eq 2328 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2336 : rangeOk 2336 8 = true := by
  rw [← streamRange_eq 2336 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2344 : rangeOk 2344 8 = true := by
  rw [← streamRange_eq 2344 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2352 : rangeOk 2352 8 = true := by
  rw [← streamRange_eq 2352 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2360 : rangeOk 2360 8 = true := by
  rw [← streamRange_eq 2360 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2368 : rangeOk 2368 8 = true := by
  rw [← streamRange_eq 2368 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2376 : rangeOk 2376 8 = true := by
  rw [← streamRange_eq 2376 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2384 : rangeOk 2384 8 = true := by
  rw [← streamRange_eq 2384 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2392 : rangeOk 2392 8 = true := by
  rw [← streamRange_eq 2392 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2400 : rangeOk 2400 8 = true := by
  rw [← streamRange_eq 2400 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2408 : rangeOk 2408 8 = true := by
  rw [← streamRange_eq 2408 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2416 : rangeOk 2416 8 = true := by
  rw [← streamRange_eq 2416 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2424 : rangeOk 2424 8 = true := by
  rw [← streamRange_eq 2424 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2432 : rangeOk 2432 8 = true := by
  rw [← streamRange_eq 2432 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2440 : rangeOk 2440 8 = true := by
  rw [← streamRange_eq 2440 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2448 : rangeOk 2448 8 = true := by
  rw [← streamRange_eq 2448 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2456 : rangeOk 2456 8 = true := by
  rw [← streamRange_eq 2456 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2464 : rangeOk 2464 8 = true := by
  rw [← streamRange_eq 2464 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2472 : rangeOk 2472 8 = true := by
  rw [← streamRange_eq 2472 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2480 : rangeOk 2480 8 = true := by
  rw [← streamRange_eq 2480 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2488 : rangeOk 2488 8 = true := by
  rw [← streamRange_eq 2488 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2496 : rangeOk 2496 8 = true := by
  rw [← streamRange_eq 2496 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2504 : rangeOk 2504 8 = true := by
  rw [← streamRange_eq 2504 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2512 : rangeOk 2512 8 = true := by
  rw [← streamRange_eq 2512 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2520 : rangeOk 2520 8 = true := by
  rw [← streamRange_eq 2520 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2528 : rangeOk 2528 8 = true := by
  rw [← streamRange_eq 2528 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2536 : rangeOk 2536 8 = true := by
  rw [← streamRange_eq 2536 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2544 : rangeOk 2544 8 = true := by
  rw [← streamRange_eq 2544 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2552 : rangeOk 2552 8 = true := by
  rw [← streamRange_eq 2552 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2560 : rangeOk 2560 8 = true := by
  rw [← streamRange_eq 2560 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2568 : rangeOk 2568 8 = true := by
  rw [← streamRange_eq 2568 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2576 : rangeOk 2576 8 = true := by
  rw [← streamRange_eq 2576 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2584 : rangeOk 2584 8 = true := by
  rw [← streamRange_eq 2584 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2592 : rangeOk 2592 8 = true := by
  rw [← streamRange_eq 2592 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2600 : rangeOk 2600 8 = true := by
  rw [← streamRange_eq 2600 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2608 : rangeOk 2608 8 = true := by
  rw [← streamRange_eq 2608 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2616 : rangeOk 2616 8 = true := by
  rw [← streamRange_eq 2616 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2624 : rangeOk 2624 8 = true := by
  rw [← streamRange_eq 2624 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2632 : rangeOk 2632 8 = true := by
  rw [← streamRange_eq 2632 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2640 : rangeOk 2640 8 = true := by
  rw [← streamRange_eq 2640 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2648 : rangeOk 2648 8 = true := by
  rw [← streamRange_eq 2648 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2656 : rangeOk 2656 8 = true := by
  rw [← streamRange_eq 2656 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2664 : rangeOk 2664 8 = true := by
  rw [← streamRange_eq 2664 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2672 : rangeOk 2672 8 = true := by
  rw [← streamRange_eq 2672 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2680 : rangeOk 2680 8 = true := by
  rw [← streamRange_eq 2680 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2688 : rangeOk 2688 8 = true := by
  rw [← streamRange_eq 2688 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2696 : rangeOk 2696 8 = true := by
  rw [← streamRange_eq 2696 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2704 : rangeOk 2704 8 = true := by
  rw [← streamRange_eq 2704 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2712 : rangeOk 2712 8 = true := by
  rw [← streamRange_eq 2712 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2720 : rangeOk 2720 8 = true := by
  rw [← streamRange_eq 2720 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2728 : rangeOk 2728 8 = true := by
  rw [← streamRange_eq 2728 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2736 : rangeOk 2736 8 = true := by
  rw [← streamRange_eq 2736 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2744 : rangeOk 2744 8 = true := by
  rw [← streamRange_eq 2744 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2752 : rangeOk 2752 8 = true := by
  rw [← streamRange_eq 2752 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2760 : rangeOk 2760 8 = true := by
  rw [← streamRange_eq 2760 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2768 : rangeOk 2768 8 = true := by
  rw [← streamRange_eq 2768 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2776 : rangeOk 2776 8 = true := by
  rw [← streamRange_eq 2776 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2784 : rangeOk 2784 8 = true := by
  rw [← streamRange_eq 2784 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2792 : rangeOk 2792 8 = true := by
  rw [← streamRange_eq 2792 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2800 : rangeOk 2800 8 = true := by
  rw [← streamRange_eq 2800 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2808 : rangeOk 2808 8 = true := by
  rw [← streamRange_eq 2808 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2816 : rangeOk 2816 8 = true := by
  rw [← streamRange_eq 2816 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2824 : rangeOk 2824 8 = true := by
  rw [← streamRange_eq 2824 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2832 : rangeOk 2832 8 = true := by
  rw [← streamRange_eq 2832 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2840 : rangeOk 2840 8 = true := by
  rw [← streamRange_eq 2840 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2848 : rangeOk 2848 8 = true := by
  rw [← streamRange_eq 2848 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2856 : rangeOk 2856 8 = true := by
  rw [← streamRange_eq 2856 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2864 : rangeOk 2864 8 = true := by
  rw [← streamRange_eq 2864 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2872 : rangeOk 2872 8 = true := by
  rw [← streamRange_eq 2872 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2880 : rangeOk 2880 8 = true := by
  rw [← streamRange_eq 2880 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2888 : rangeOk 2888 8 = true := by
  rw [← streamRange_eq 2888 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2896 : rangeOk 2896 8 = true := by
  rw [← streamRange_eq 2896 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2904 : rangeOk 2904 8 = true := by
  rw [← streamRange_eq 2904 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2912 : rangeOk 2912 8 = true := by
  rw [← streamRange_eq 2912 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2920 : rangeOk 2920 8 = true := by
  rw [← streamRange_eq 2920 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2928 : rangeOk 2928 8 = true := by
  rw [← streamRange_eq 2928 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2936 : rangeOk 2936 8 = true := by
  rw [← streamRange_eq 2936 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2944 : rangeOk 2944 8 = true := by
  rw [← streamRange_eq 2944 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2952 : rangeOk 2952 8 = true := by
  rw [← streamRange_eq 2952 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2960 : rangeOk 2960 8 = true := by
  rw [← streamRange_eq 2960 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2968 : rangeOk 2968 8 = true := by
  rw [← streamRange_eq 2968 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2976 : rangeOk 2976 8 = true := by
  rw [← streamRange_eq 2976 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2984 : rangeOk 2984 8 = true := by
  rw [← streamRange_eq 2984 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows2992 : rangeOk 2992 8 = true := by
  rw [← streamRange_eq 2992 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3000 : rangeOk 3000 8 = true := by
  rw [← streamRange_eq 3000 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3008 : rangeOk 3008 8 = true := by
  rw [← streamRange_eq 3008 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3016 : rangeOk 3016 8 = true := by
  rw [← streamRange_eq 3016 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3024 : rangeOk 3024 8 = true := by
  rw [← streamRange_eq 3024 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3032 : rangeOk 3032 8 = true := by
  rw [← streamRange_eq 3032 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3040 : rangeOk 3040 8 = true := by
  rw [← streamRange_eq 3040 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3048 : rangeOk 3048 8 = true := by
  rw [← streamRange_eq 3048 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3056 : rangeOk 3056 8 = true := by
  rw [← streamRange_eq 3056 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3064 : rangeOk 3064 8 = true := by
  rw [← streamRange_eq 3064 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3072 : rangeOk 3072 8 = true := by
  rw [← streamRange_eq 3072 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3080 : rangeOk 3080 8 = true := by
  rw [← streamRange_eq 3080 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3088 : rangeOk 3088 8 = true := by
  rw [← streamRange_eq 3088 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3096 : rangeOk 3096 8 = true := by
  rw [← streamRange_eq 3096 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3104 : rangeOk 3104 8 = true := by
  rw [← streamRange_eq 3104 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3112 : rangeOk 3112 8 = true := by
  rw [← streamRange_eq 3112 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3120 : rangeOk 3120 8 = true := by
  rw [← streamRange_eq 3120 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3128 : rangeOk 3128 8 = true := by
  rw [← streamRange_eq 3128 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3136 : rangeOk 3136 8 = true := by
  rw [← streamRange_eq 3136 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3144 : rangeOk 3144 8 = true := by
  rw [← streamRange_eq 3144 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3152 : rangeOk 3152 8 = true := by
  rw [← streamRange_eq 3152 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3160 : rangeOk 3160 8 = true := by
  rw [← streamRange_eq 3160 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3168 : rangeOk 3168 8 = true := by
  rw [← streamRange_eq 3168 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3176 : rangeOk 3176 8 = true := by
  rw [← streamRange_eq 3176 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3184 : rangeOk 3184 8 = true := by
  rw [← streamRange_eq 3184 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3192 : rangeOk 3192 8 = true := by
  rw [← streamRange_eq 3192 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3200 : rangeOk 3200 8 = true := by
  rw [← streamRange_eq 3200 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3208 : rangeOk 3208 8 = true := by
  rw [← streamRange_eq 3208 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3216 : rangeOk 3216 8 = true := by
  rw [← streamRange_eq 3216 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3224 : rangeOk 3224 8 = true := by
  rw [← streamRange_eq 3224 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3232 : rangeOk 3232 8 = true := by
  rw [← streamRange_eq 3232 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3240 : rangeOk 3240 8 = true := by
  rw [← streamRange_eq 3240 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3248 : rangeOk 3248 8 = true := by
  rw [← streamRange_eq 3248 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3256 : rangeOk 3256 8 = true := by
  rw [← streamRange_eq 3256 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3264 : rangeOk 3264 8 = true := by
  rw [← streamRange_eq 3264 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3272 : rangeOk 3272 8 = true := by
  rw [← streamRange_eq 3272 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3280 : rangeOk 3280 8 = true := by
  rw [← streamRange_eq 3280 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3288 : rangeOk 3288 8 = true := by
  rw [← streamRange_eq 3288 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3296 : rangeOk 3296 8 = true := by
  rw [← streamRange_eq 3296 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3304 : rangeOk 3304 8 = true := by
  rw [← streamRange_eq 3304 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3312 : rangeOk 3312 8 = true := by
  rw [← streamRange_eq 3312 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3320 : rangeOk 3320 8 = true := by
  rw [← streamRange_eq 3320 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3328 : rangeOk 3328 8 = true := by
  rw [← streamRange_eq 3328 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3336 : rangeOk 3336 8 = true := by
  rw [← streamRange_eq 3336 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3344 : rangeOk 3344 8 = true := by
  rw [← streamRange_eq 3344 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3352 : rangeOk 3352 8 = true := by
  rw [← streamRange_eq 3352 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3360 : rangeOk 3360 8 = true := by
  rw [← streamRange_eq 3360 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3368 : rangeOk 3368 8 = true := by
  rw [← streamRange_eq 3368 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3376 : rangeOk 3376 8 = true := by
  rw [← streamRange_eq 3376 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3384 : rangeOk 3384 8 = true := by
  rw [← streamRange_eq 3384 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3392 : rangeOk 3392 8 = true := by
  rw [← streamRange_eq 3392 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3400 : rangeOk 3400 8 = true := by
  rw [← streamRange_eq 3400 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3408 : rangeOk 3408 8 = true := by
  rw [← streamRange_eq 3408 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3416 : rangeOk 3416 8 = true := by
  rw [← streamRange_eq 3416 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3424 : rangeOk 3424 8 = true := by
  rw [← streamRange_eq 3424 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3432 : rangeOk 3432 8 = true := by
  rw [← streamRange_eq 3432 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3440 : rangeOk 3440 8 = true := by
  rw [← streamRange_eq 3440 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3448 : rangeOk 3448 8 = true := by
  rw [← streamRange_eq 3448 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3456 : rangeOk 3456 8 = true := by
  rw [← streamRange_eq 3456 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3464 : rangeOk 3464 8 = true := by
  rw [← streamRange_eq 3464 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3472 : rangeOk 3472 8 = true := by
  rw [← streamRange_eq 3472 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3480 : rangeOk 3480 8 = true := by
  rw [← streamRange_eq 3480 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3488 : rangeOk 3488 8 = true := by
  rw [← streamRange_eq 3488 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3496 : rangeOk 3496 8 = true := by
  rw [← streamRange_eq 3496 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3504 : rangeOk 3504 8 = true := by
  rw [← streamRange_eq 3504 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3512 : rangeOk 3512 8 = true := by
  rw [← streamRange_eq 3512 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3520 : rangeOk 3520 8 = true := by
  rw [← streamRange_eq 3520 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3528 : rangeOk 3528 8 = true := by
  rw [← streamRange_eq 3528 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3536 : rangeOk 3536 8 = true := by
  rw [← streamRange_eq 3536 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3544 : rangeOk 3544 8 = true := by
  rw [← streamRange_eq 3544 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3552 : rangeOk 3552 8 = true := by
  rw [← streamRange_eq 3552 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3560 : rangeOk 3560 8 = true := by
  rw [← streamRange_eq 3560 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3568 : rangeOk 3568 8 = true := by
  rw [← streamRange_eq 3568 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3576 : rangeOk 3576 8 = true := by
  rw [← streamRange_eq 3576 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3584 : rangeOk 3584 8 = true := by
  rw [← streamRange_eq 3584 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3592 : rangeOk 3592 8 = true := by
  rw [← streamRange_eq 3592 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3600 : rangeOk 3600 8 = true := by
  rw [← streamRange_eq 3600 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3608 : rangeOk 3608 8 = true := by
  rw [← streamRange_eq 3608 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3616 : rangeOk 3616 8 = true := by
  rw [← streamRange_eq 3616 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3624 : rangeOk 3624 8 = true := by
  rw [← streamRange_eq 3624 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3632 : rangeOk 3632 8 = true := by
  rw [← streamRange_eq 3632 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3640 : rangeOk 3640 8 = true := by
  rw [← streamRange_eq 3640 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3648 : rangeOk 3648 8 = true := by
  rw [← streamRange_eq 3648 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3656 : rangeOk 3656 8 = true := by
  rw [← streamRange_eq 3656 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3664 : rangeOk 3664 8 = true := by
  rw [← streamRange_eq 3664 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3672 : rangeOk 3672 8 = true := by
  rw [← streamRange_eq 3672 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3680 : rangeOk 3680 8 = true := by
  rw [← streamRange_eq 3680 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3688 : rangeOk 3688 8 = true := by
  rw [← streamRange_eq 3688 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3696 : rangeOk 3696 8 = true := by
  rw [← streamRange_eq 3696 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3704 : rangeOk 3704 8 = true := by
  rw [← streamRange_eq 3704 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3712 : rangeOk 3712 8 = true := by
  rw [← streamRange_eq 3712 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3720 : rangeOk 3720 8 = true := by
  rw [← streamRange_eq 3720 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3728 : rangeOk 3728 8 = true := by
  rw [← streamRange_eq 3728 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3736 : rangeOk 3736 8 = true := by
  rw [← streamRange_eq 3736 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3744 : rangeOk 3744 8 = true := by
  rw [← streamRange_eq 3744 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3752 : rangeOk 3752 8 = true := by
  rw [← streamRange_eq 3752 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3760 : rangeOk 3760 8 = true := by
  rw [← streamRange_eq 3760 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3768 : rangeOk 3768 8 = true := by
  rw [← streamRange_eq 3768 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3776 : rangeOk 3776 8 = true := by
  rw [← streamRange_eq 3776 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3784 : rangeOk 3784 8 = true := by
  rw [← streamRange_eq 3784 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3792 : rangeOk 3792 8 = true := by
  rw [← streamRange_eq 3792 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3800 : rangeOk 3800 8 = true := by
  rw [← streamRange_eq 3800 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3808 : rangeOk 3808 8 = true := by
  rw [← streamRange_eq 3808 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3816 : rangeOk 3816 8 = true := by
  rw [← streamRange_eq 3816 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3824 : rangeOk 3824 8 = true := by
  rw [← streamRange_eq 3824 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3832 : rangeOk 3832 8 = true := by
  rw [← streamRange_eq 3832 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3840 : rangeOk 3840 8 = true := by
  rw [← streamRange_eq 3840 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3848 : rangeOk 3848 8 = true := by
  rw [← streamRange_eq 3848 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3856 : rangeOk 3856 8 = true := by
  rw [← streamRange_eq 3856 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3864 : rangeOk 3864 8 = true := by
  rw [← streamRange_eq 3864 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3872 : rangeOk 3872 8 = true := by
  rw [← streamRange_eq 3872 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3880 : rangeOk 3880 8 = true := by
  rw [← streamRange_eq 3880 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3888 : rangeOk 3888 8 = true := by
  rw [← streamRange_eq 3888 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3896 : rangeOk 3896 8 = true := by
  rw [← streamRange_eq 3896 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3904 : rangeOk 3904 8 = true := by
  rw [← streamRange_eq 3904 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3912 : rangeOk 3912 8 = true := by
  rw [← streamRange_eq 3912 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3920 : rangeOk 3920 8 = true := by
  rw [← streamRange_eq 3920 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3928 : rangeOk 3928 8 = true := by
  rw [← streamRange_eq 3928 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3936 : rangeOk 3936 8 = true := by
  rw [← streamRange_eq 3936 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3944 : rangeOk 3944 8 = true := by
  rw [← streamRange_eq 3944 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3952 : rangeOk 3952 8 = true := by
  rw [← streamRange_eq 3952 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3960 : rangeOk 3960 8 = true := by
  rw [← streamRange_eq 3960 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3968 : rangeOk 3968 8 = true := by
  rw [← streamRange_eq 3968 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3976 : rangeOk 3976 8 = true := by
  rw [← streamRange_eq 3976 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3984 : rangeOk 3984 8 = true := by
  rw [← streamRange_eq 3984 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows3992 : rangeOk 3992 8 = true := by
  rw [← streamRange_eq 3992 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4000 : rangeOk 4000 8 = true := by
  rw [← streamRange_eq 4000 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4008 : rangeOk 4008 8 = true := by
  rw [← streamRange_eq 4008 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4016 : rangeOk 4016 8 = true := by
  rw [← streamRange_eq 4016 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4024 : rangeOk 4024 8 = true := by
  rw [← streamRange_eq 4024 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4032 : rangeOk 4032 8 = true := by
  rw [← streamRange_eq 4032 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4040 : rangeOk 4040 8 = true := by
  rw [← streamRange_eq 4040 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4048 : rangeOk 4048 8 = true := by
  rw [← streamRange_eq 4048 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4056 : rangeOk 4056 8 = true := by
  rw [← streamRange_eq 4056 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4064 : rangeOk 4064 8 = true := by
  rw [← streamRange_eq 4064 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4072 : rangeOk 4072 8 = true := by
  rw [← streamRange_eq 4072 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4080 : rangeOk 4080 8 = true := by
  rw [← streamRange_eq 4080 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4088 : rangeOk 4088 8 = true := by
  rw [← streamRange_eq 4088 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4096 : rangeOk 4096 8 = true := by
  rw [← streamRange_eq 4096 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4104 : rangeOk 4104 8 = true := by
  rw [← streamRange_eq 4104 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4112 : rangeOk 4112 8 = true := by
  rw [← streamRange_eq 4112 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4120 : rangeOk 4120 8 = true := by
  rw [← streamRange_eq 4120 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4128 : rangeOk 4128 8 = true := by
  rw [← streamRange_eq 4128 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4136 : rangeOk 4136 8 = true := by
  rw [← streamRange_eq 4136 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4144 : rangeOk 4144 8 = true := by
  rw [← streamRange_eq 4144 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4152 : rangeOk 4152 8 = true := by
  rw [← streamRange_eq 4152 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4160 : rangeOk 4160 8 = true := by
  rw [← streamRange_eq 4160 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4168 : rangeOk 4168 8 = true := by
  rw [← streamRange_eq 4168 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4176 : rangeOk 4176 8 = true := by
  rw [← streamRange_eq 4176 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4184 : rangeOk 4184 8 = true := by
  rw [← streamRange_eq 4184 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4192 : rangeOk 4192 8 = true := by
  rw [← streamRange_eq 4192 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4200 : rangeOk 4200 8 = true := by
  rw [← streamRange_eq 4200 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4208 : rangeOk 4208 8 = true := by
  rw [← streamRange_eq 4208 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4216 : rangeOk 4216 8 = true := by
  rw [← streamRange_eq 4216 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4224 : rangeOk 4224 8 = true := by
  rw [← streamRange_eq 4224 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4232 : rangeOk 4232 8 = true := by
  rw [← streamRange_eq 4232 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4240 : rangeOk 4240 8 = true := by
  rw [← streamRange_eq 4240 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4248 : rangeOk 4248 8 = true := by
  rw [← streamRange_eq 4248 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4256 : rangeOk 4256 8 = true := by
  rw [← streamRange_eq 4256 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4264 : rangeOk 4264 8 = true := by
  rw [← streamRange_eq 4264 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4272 : rangeOk 4272 8 = true := by
  rw [← streamRange_eq 4272 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4280 : rangeOk 4280 8 = true := by
  rw [← streamRange_eq 4280 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4288 : rangeOk 4288 8 = true := by
  rw [← streamRange_eq 4288 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4296 : rangeOk 4296 8 = true := by
  rw [← streamRange_eq 4296 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4304 : rangeOk 4304 8 = true := by
  rw [← streamRange_eq 4304 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4312 : rangeOk 4312 8 = true := by
  rw [← streamRange_eq 4312 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4320 : rangeOk 4320 8 = true := by
  rw [← streamRange_eq 4320 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4328 : rangeOk 4328 8 = true := by
  rw [← streamRange_eq 4328 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4336 : rangeOk 4336 8 = true := by
  rw [← streamRange_eq 4336 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4344 : rangeOk 4344 8 = true := by
  rw [← streamRange_eq 4344 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4352 : rangeOk 4352 8 = true := by
  rw [← streamRange_eq 4352 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4360 : rangeOk 4360 8 = true := by
  rw [← streamRange_eq 4360 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4368 : rangeOk 4368 8 = true := by
  rw [← streamRange_eq 4368 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4376 : rangeOk 4376 8 = true := by
  rw [← streamRange_eq 4376 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4384 : rangeOk 4384 8 = true := by
  rw [← streamRange_eq 4384 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4392 : rangeOk 4392 8 = true := by
  rw [← streamRange_eq 4392 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4400 : rangeOk 4400 8 = true := by
  rw [← streamRange_eq 4400 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4408 : rangeOk 4408 8 = true := by
  rw [← streamRange_eq 4408 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4416 : rangeOk 4416 8 = true := by
  rw [← streamRange_eq 4416 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4424 : rangeOk 4424 8 = true := by
  rw [← streamRange_eq 4424 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4432 : rangeOk 4432 8 = true := by
  rw [← streamRange_eq 4432 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4440 : rangeOk 4440 8 = true := by
  rw [← streamRange_eq 4440 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4448 : rangeOk 4448 8 = true := by
  rw [← streamRange_eq 4448 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4456 : rangeOk 4456 8 = true := by
  rw [← streamRange_eq 4456 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4464 : rangeOk 4464 8 = true := by
  rw [← streamRange_eq 4464 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4472 : rangeOk 4472 8 = true := by
  rw [← streamRange_eq 4472 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4480 : rangeOk 4480 8 = true := by
  rw [← streamRange_eq 4480 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4488 : rangeOk 4488 8 = true := by
  rw [← streamRange_eq 4488 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4496 : rangeOk 4496 8 = true := by
  rw [← streamRange_eq 4496 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4504 : rangeOk 4504 8 = true := by
  rw [← streamRange_eq 4504 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4512 : rangeOk 4512 8 = true := by
  rw [← streamRange_eq 4512 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4520 : rangeOk 4520 8 = true := by
  rw [← streamRange_eq 4520 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4528 : rangeOk 4528 8 = true := by
  rw [← streamRange_eq 4528 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4536 : rangeOk 4536 8 = true := by
  rw [← streamRange_eq 4536 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4544 : rangeOk 4544 8 = true := by
  rw [← streamRange_eq 4544 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4552 : rangeOk 4552 8 = true := by
  rw [← streamRange_eq 4552 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4560 : rangeOk 4560 8 = true := by
  rw [← streamRange_eq 4560 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4568 : rangeOk 4568 8 = true := by
  rw [← streamRange_eq 4568 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4576 : rangeOk 4576 8 = true := by
  rw [← streamRange_eq 4576 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4584 : rangeOk 4584 8 = true := by
  rw [← streamRange_eq 4584 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4592 : rangeOk 4592 8 = true := by
  rw [← streamRange_eq 4592 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4600 : rangeOk 4600 8 = true := by
  rw [← streamRange_eq 4600 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4608 : rangeOk 4608 8 = true := by
  rw [← streamRange_eq 4608 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4616 : rangeOk 4616 8 = true := by
  rw [← streamRange_eq 4616 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4624 : rangeOk 4624 8 = true := by
  rw [← streamRange_eq 4624 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4632 : rangeOk 4632 8 = true := by
  rw [← streamRange_eq 4632 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4640 : rangeOk 4640 8 = true := by
  rw [← streamRange_eq 4640 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4648 : rangeOk 4648 8 = true := by
  rw [← streamRange_eq 4648 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4656 : rangeOk 4656 8 = true := by
  rw [← streamRange_eq 4656 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4664 : rangeOk 4664 8 = true := by
  rw [← streamRange_eq 4664 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4672 : rangeOk 4672 8 = true := by
  rw [← streamRange_eq 4672 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4680 : rangeOk 4680 8 = true := by
  rw [← streamRange_eq 4680 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4688 : rangeOk 4688 8 = true := by
  rw [← streamRange_eq 4688 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4696 : rangeOk 4696 8 = true := by
  rw [← streamRange_eq 4696 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4704 : rangeOk 4704 8 = true := by
  rw [← streamRange_eq 4704 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4712 : rangeOk 4712 8 = true := by
  rw [← streamRange_eq 4712 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4720 : rangeOk 4720 8 = true := by
  rw [← streamRange_eq 4720 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4728 : rangeOk 4728 8 = true := by
  rw [← streamRange_eq 4728 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4736 : rangeOk 4736 8 = true := by
  rw [← streamRange_eq 4736 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4744 : rangeOk 4744 8 = true := by
  rw [← streamRange_eq 4744 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4752 : rangeOk 4752 8 = true := by
  rw [← streamRange_eq 4752 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4760 : rangeOk 4760 8 = true := by
  rw [← streamRange_eq 4760 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4768 : rangeOk 4768 8 = true := by
  rw [← streamRange_eq 4768 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4776 : rangeOk 4776 8 = true := by
  rw [← streamRange_eq 4776 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4784 : rangeOk 4784 8 = true := by
  rw [← streamRange_eq 4784 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4792 : rangeOk 4792 8 = true := by
  rw [← streamRange_eq 4792 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4800 : rangeOk 4800 8 = true := by
  rw [← streamRange_eq 4800 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4808 : rangeOk 4808 8 = true := by
  rw [← streamRange_eq 4808 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4816 : rangeOk 4816 8 = true := by
  rw [← streamRange_eq 4816 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4824 : rangeOk 4824 8 = true := by
  rw [← streamRange_eq 4824 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4832 : rangeOk 4832 8 = true := by
  rw [← streamRange_eq 4832 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4840 : rangeOk 4840 8 = true := by
  rw [← streamRange_eq 4840 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4848 : rangeOk 4848 8 = true := by
  rw [← streamRange_eq 4848 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4856 : rangeOk 4856 8 = true := by
  rw [← streamRange_eq 4856 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4864 : rangeOk 4864 8 = true := by
  rw [← streamRange_eq 4864 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4872 : rangeOk 4872 8 = true := by
  rw [← streamRange_eq 4872 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4880 : rangeOk 4880 8 = true := by
  rw [← streamRange_eq 4880 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4888 : rangeOk 4888 8 = true := by
  rw [← streamRange_eq 4888 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4896 : rangeOk 4896 8 = true := by
  rw [← streamRange_eq 4896 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4904 : rangeOk 4904 8 = true := by
  rw [← streamRange_eq 4904 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4912 : rangeOk 4912 8 = true := by
  rw [← streamRange_eq 4912 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4920 : rangeOk 4920 8 = true := by
  rw [← streamRange_eq 4920 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4928 : rangeOk 4928 8 = true := by
  rw [← streamRange_eq 4928 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4936 : rangeOk 4936 8 = true := by
  rw [← streamRange_eq 4936 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4944 : rangeOk 4944 8 = true := by
  rw [← streamRange_eq 4944 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4952 : rangeOk 4952 8 = true := by
  rw [← streamRange_eq 4952 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4960 : rangeOk 4960 8 = true := by
  rw [← streamRange_eq 4960 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4968 : rangeOk 4968 8 = true := by
  rw [← streamRange_eq 4968 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4976L : rangeOk 4976 4 = true := by
  rw [← streamRange_eq 4976 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4976R : rangeOk 4980 4 = true := by
  rw [← streamRange_eq 4980 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4976 : rangeOk 4976 8 = true := @range_join 4976 4 4 rows4976L rows4976R

set_option maxHeartbeats 0 in
theorem rows4984 : rangeOk 4984 8 = true := by
  rw [← streamRange_eq 4984 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4992L : rangeOk 4992 4 = true := by
  rw [← streamRange_eq 4992 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4992R : rangeOk 4996 4 = true := by
  rw [← streamRange_eq 4996 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows4992 : rangeOk 4992 8 = true := @range_join 4992 4 4 rows4992L rows4992R

set_option maxHeartbeats 0 in
theorem rows5000 : rangeOk 5000 8 = true := by
  rw [← streamRange_eq 5000 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5008 : rangeOk 5008 8 = true := by
  rw [← streamRange_eq 5008 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5016 : rangeOk 5016 8 = true := by
  rw [← streamRange_eq 5016 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5024 : rangeOk 5024 8 = true := by
  rw [← streamRange_eq 5024 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5032 : rangeOk 5032 8 = true := by
  rw [← streamRange_eq 5032 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5040 : rangeOk 5040 8 = true := by
  rw [← streamRange_eq 5040 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5048 : rangeOk 5048 8 = true := by
  rw [← streamRange_eq 5048 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5056 : rangeOk 5056 8 = true := by
  rw [← streamRange_eq 5056 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5064 : rangeOk 5064 8 = true := by
  rw [← streamRange_eq 5064 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5072 : rangeOk 5072 8 = true := by
  rw [← streamRange_eq 5072 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5080 : rangeOk 5080 8 = true := by
  rw [← streamRange_eq 5080 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5088 : rangeOk 5088 8 = true := by
  rw [← streamRange_eq 5088 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5096 : rangeOk 5096 8 = true := by
  rw [← streamRange_eq 5096 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5104 : rangeOk 5104 8 = true := by
  rw [← streamRange_eq 5104 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5112 : rangeOk 5112 8 = true := by
  rw [← streamRange_eq 5112 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5120 : rangeOk 5120 8 = true := by
  rw [← streamRange_eq 5120 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5128 : rangeOk 5128 8 = true := by
  rw [← streamRange_eq 5128 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5136 : rangeOk 5136 8 = true := by
  rw [← streamRange_eq 5136 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5144 : rangeOk 5144 8 = true := by
  rw [← streamRange_eq 5144 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5152 : rangeOk 5152 8 = true := by
  rw [← streamRange_eq 5152 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5160 : rangeOk 5160 8 = true := by
  rw [← streamRange_eq 5160 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5168 : rangeOk 5168 8 = true := by
  rw [← streamRange_eq 5168 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5176 : rangeOk 5176 8 = true := by
  rw [← streamRange_eq 5176 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5184 : rangeOk 5184 8 = true := by
  rw [← streamRange_eq 5184 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5192 : rangeOk 5192 8 = true := by
  rw [← streamRange_eq 5192 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5200 : rangeOk 5200 8 = true := by
  rw [← streamRange_eq 5200 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5208 : rangeOk 5208 8 = true := by
  rw [← streamRange_eq 5208 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5216 : rangeOk 5216 8 = true := by
  rw [← streamRange_eq 5216 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5224 : rangeOk 5224 8 = true := by
  rw [← streamRange_eq 5224 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5232 : rangeOk 5232 8 = true := by
  rw [← streamRange_eq 5232 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5240 : rangeOk 5240 8 = true := by
  rw [← streamRange_eq 5240 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5248 : rangeOk 5248 8 = true := by
  rw [← streamRange_eq 5248 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5256 : rangeOk 5256 8 = true := by
  rw [← streamRange_eq 5256 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5264 : rangeOk 5264 8 = true := by
  rw [← streamRange_eq 5264 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5272 : rangeOk 5272 8 = true := by
  rw [← streamRange_eq 5272 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5280 : rangeOk 5280 8 = true := by
  rw [← streamRange_eq 5280 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5288 : rangeOk 5288 8 = true := by
  rw [← streamRange_eq 5288 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5296 : rangeOk 5296 8 = true := by
  rw [← streamRange_eq 5296 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5304 : rangeOk 5304 8 = true := by
  rw [← streamRange_eq 5304 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5312 : rangeOk 5312 8 = true := by
  rw [← streamRange_eq 5312 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5320 : rangeOk 5320 8 = true := by
  rw [← streamRange_eq 5320 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5328 : rangeOk 5328 8 = true := by
  rw [← streamRange_eq 5328 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5336 : rangeOk 5336 8 = true := by
  rw [← streamRange_eq 5336 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5344 : rangeOk 5344 8 = true := by
  rw [← streamRange_eq 5344 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5352 : rangeOk 5352 8 = true := by
  rw [← streamRange_eq 5352 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5360 : rangeOk 5360 8 = true := by
  rw [← streamRange_eq 5360 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5368 : rangeOk 5368 8 = true := by
  rw [← streamRange_eq 5368 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5376 : rangeOk 5376 8 = true := by
  rw [← streamRange_eq 5376 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5384 : rangeOk 5384 8 = true := by
  rw [← streamRange_eq 5384 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5392 : rangeOk 5392 8 = true := by
  rw [← streamRange_eq 5392 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5400 : rangeOk 5400 8 = true := by
  rw [← streamRange_eq 5400 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5408 : rangeOk 5408 8 = true := by
  rw [← streamRange_eq 5408 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5416 : rangeOk 5416 8 = true := by
  rw [← streamRange_eq 5416 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5424 : rangeOk 5424 8 = true := by
  rw [← streamRange_eq 5424 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5432 : rangeOk 5432 8 = true := by
  rw [← streamRange_eq 5432 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5440 : rangeOk 5440 8 = true := by
  rw [← streamRange_eq 5440 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5448 : rangeOk 5448 8 = true := by
  rw [← streamRange_eq 5448 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5456 : rangeOk 5456 8 = true := by
  rw [← streamRange_eq 5456 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5464 : rangeOk 5464 8 = true := by
  rw [← streamRange_eq 5464 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5472 : rangeOk 5472 8 = true := by
  rw [← streamRange_eq 5472 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5480 : rangeOk 5480 8 = true := by
  rw [← streamRange_eq 5480 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5488 : rangeOk 5488 8 = true := by
  rw [← streamRange_eq 5488 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5496 : rangeOk 5496 8 = true := by
  rw [← streamRange_eq 5496 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5504 : rangeOk 5504 8 = true := by
  rw [← streamRange_eq 5504 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5512 : rangeOk 5512 8 = true := by
  rw [← streamRange_eq 5512 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5520 : rangeOk 5520 8 = true := by
  rw [← streamRange_eq 5520 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5528 : rangeOk 5528 8 = true := by
  rw [← streamRange_eq 5528 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5536 : rangeOk 5536 8 = true := by
  rw [← streamRange_eq 5536 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5544 : rangeOk 5544 8 = true := by
  rw [← streamRange_eq 5544 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5552 : rangeOk 5552 8 = true := by
  rw [← streamRange_eq 5552 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5560 : rangeOk 5560 8 = true := by
  rw [← streamRange_eq 5560 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5568 : rangeOk 5568 8 = true := by
  rw [← streamRange_eq 5568 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5576 : rangeOk 5576 8 = true := by
  rw [← streamRange_eq 5576 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5584 : rangeOk 5584 8 = true := by
  rw [← streamRange_eq 5584 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5592 : rangeOk 5592 8 = true := by
  rw [← streamRange_eq 5592 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5600 : rangeOk 5600 8 = true := by
  rw [← streamRange_eq 5600 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5608 : rangeOk 5608 8 = true := by
  rw [← streamRange_eq 5608 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5616 : rangeOk 5616 8 = true := by
  rw [← streamRange_eq 5616 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5624 : rangeOk 5624 8 = true := by
  rw [← streamRange_eq 5624 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5632 : rangeOk 5632 8 = true := by
  rw [← streamRange_eq 5632 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5640 : rangeOk 5640 8 = true := by
  rw [← streamRange_eq 5640 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5648 : rangeOk 5648 8 = true := by
  rw [← streamRange_eq 5648 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5656 : rangeOk 5656 8 = true := by
  rw [← streamRange_eq 5656 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5664 : rangeOk 5664 8 = true := by
  rw [← streamRange_eq 5664 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5672 : rangeOk 5672 8 = true := by
  rw [← streamRange_eq 5672 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5680 : rangeOk 5680 8 = true := by
  rw [← streamRange_eq 5680 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5688 : rangeOk 5688 8 = true := by
  rw [← streamRange_eq 5688 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5696 : rangeOk 5696 8 = true := by
  rw [← streamRange_eq 5696 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5704 : rangeOk 5704 8 = true := by
  rw [← streamRange_eq 5704 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5712 : rangeOk 5712 8 = true := by
  rw [← streamRange_eq 5712 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5720 : rangeOk 5720 8 = true := by
  rw [← streamRange_eq 5720 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5728 : rangeOk 5728 8 = true := by
  rw [← streamRange_eq 5728 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5736 : rangeOk 5736 8 = true := by
  rw [← streamRange_eq 5736 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5744 : rangeOk 5744 8 = true := by
  rw [← streamRange_eq 5744 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5752 : rangeOk 5752 8 = true := by
  rw [← streamRange_eq 5752 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5760 : rangeOk 5760 8 = true := by
  rw [← streamRange_eq 5760 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5768 : rangeOk 5768 8 = true := by
  rw [← streamRange_eq 5768 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5776 : rangeOk 5776 8 = true := by
  rw [← streamRange_eq 5776 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5784 : rangeOk 5784 8 = true := by
  rw [← streamRange_eq 5784 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5792 : rangeOk 5792 8 = true := by
  rw [← streamRange_eq 5792 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5800 : rangeOk 5800 8 = true := by
  rw [← streamRange_eq 5800 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5808 : rangeOk 5808 8 = true := by
  rw [← streamRange_eq 5808 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5816L : rangeOk 5816 4 = true := by
  rw [← streamRange_eq 5816 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5816R : rangeOk 5820 4 = true := by
  rw [← streamRange_eq 5820 4]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5816 : rangeOk 5816 8 = true := @range_join 5816 4 4 rows5816L rows5816R

set_option maxHeartbeats 0 in
theorem rows5824 : rangeOk 5824 8 = true := by
  rw [← streamRange_eq 5824 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5832 : rangeOk 5832 8 = true := by
  rw [← streamRange_eq 5832 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5840 : rangeOk 5840 8 = true := by
  rw [← streamRange_eq 5840 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5848 : rangeOk 5848 8 = true := by
  rw [← streamRange_eq 5848 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5856 : rangeOk 5856 8 = true := by
  rw [← streamRange_eq 5856 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5864 : rangeOk 5864 8 = true := by
  rw [← streamRange_eq 5864 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5872 : rangeOk 5872 8 = true := by
  rw [← streamRange_eq 5872 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5880 : rangeOk 5880 8 = true := by
  rw [← streamRange_eq 5880 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5888 : rangeOk 5888 8 = true := by
  rw [← streamRange_eq 5888 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5896 : rangeOk 5896 8 = true := by
  rw [← streamRange_eq 5896 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5904 : rangeOk 5904 8 = true := by
  rw [← streamRange_eq 5904 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5912 : rangeOk 5912 8 = true := by
  rw [← streamRange_eq 5912 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5920 : rangeOk 5920 8 = true := by
  rw [← streamRange_eq 5920 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5928 : rangeOk 5928 8 = true := by
  rw [← streamRange_eq 5928 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5936 : rangeOk 5936 8 = true := by
  rw [← streamRange_eq 5936 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5944 : rangeOk 5944 8 = true := by
  rw [← streamRange_eq 5944 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5952 : rangeOk 5952 8 = true := by
  rw [← streamRange_eq 5952 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5960 : rangeOk 5960 8 = true := by
  rw [← streamRange_eq 5960 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5968 : rangeOk 5968 8 = true := by
  rw [← streamRange_eq 5968 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5976 : rangeOk 5976 8 = true := by
  rw [← streamRange_eq 5976 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5984 : rangeOk 5984 8 = true := by
  rw [← streamRange_eq 5984 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows5992 : rangeOk 5992 8 = true := by
  rw [← streamRange_eq 5992 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6000 : rangeOk 6000 8 = true := by
  rw [← streamRange_eq 6000 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6008 : rangeOk 6008 8 = true := by
  rw [← streamRange_eq 6008 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6016 : rangeOk 6016 8 = true := by
  rw [← streamRange_eq 6016 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6024 : rangeOk 6024 8 = true := by
  rw [← streamRange_eq 6024 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6032 : rangeOk 6032 8 = true := by
  rw [← streamRange_eq 6032 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6040 : rangeOk 6040 8 = true := by
  rw [← streamRange_eq 6040 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6048 : rangeOk 6048 8 = true := by
  rw [← streamRange_eq 6048 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6056 : rangeOk 6056 8 = true := by
  rw [← streamRange_eq 6056 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6064 : rangeOk 6064 8 = true := by
  rw [← streamRange_eq 6064 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6072 : rangeOk 6072 8 = true := by
  rw [← streamRange_eq 6072 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6080 : rangeOk 6080 8 = true := by
  rw [← streamRange_eq 6080 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6088 : rangeOk 6088 8 = true := by
  rw [← streamRange_eq 6088 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6096 : rangeOk 6096 8 = true := by
  rw [← streamRange_eq 6096 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6104 : rangeOk 6104 8 = true := by
  rw [← streamRange_eq 6104 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6112 : rangeOk 6112 8 = true := by
  rw [← streamRange_eq 6112 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6120 : rangeOk 6120 8 = true := by
  rw [← streamRange_eq 6120 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6128 : rangeOk 6128 8 = true := by
  rw [← streamRange_eq 6128 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6136 : rangeOk 6136 8 = true := by
  rw [← streamRange_eq 6136 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6144 : rangeOk 6144 8 = true := by
  rw [← streamRange_eq 6144 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6152 : rangeOk 6152 8 = true := by
  rw [← streamRange_eq 6152 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6160 : rangeOk 6160 8 = true := by
  rw [← streamRange_eq 6160 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6168 : rangeOk 6168 8 = true := by
  rw [← streamRange_eq 6168 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6176 : rangeOk 6176 8 = true := by
  rw [← streamRange_eq 6176 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6184 : rangeOk 6184 8 = true := by
  rw [← streamRange_eq 6184 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6192 : rangeOk 6192 8 = true := by
  rw [← streamRange_eq 6192 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6200 : rangeOk 6200 8 = true := by
  rw [← streamRange_eq 6200 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6208 : rangeOk 6208 8 = true := by
  rw [← streamRange_eq 6208 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6216 : rangeOk 6216 8 = true := by
  rw [← streamRange_eq 6216 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6224 : rangeOk 6224 8 = true := by
  rw [← streamRange_eq 6224 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6232 : rangeOk 6232 8 = true := by
  rw [← streamRange_eq 6232 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6240 : rangeOk 6240 8 = true := by
  rw [← streamRange_eq 6240 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6248 : rangeOk 6248 8 = true := by
  rw [← streamRange_eq 6248 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6256 : rangeOk 6256 8 = true := by
  rw [← streamRange_eq 6256 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6264 : rangeOk 6264 8 = true := by
  rw [← streamRange_eq 6264 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6272 : rangeOk 6272 8 = true := by
  rw [← streamRange_eq 6272 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6280 : rangeOk 6280 8 = true := by
  rw [← streamRange_eq 6280 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6288 : rangeOk 6288 8 = true := by
  rw [← streamRange_eq 6288 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6296 : rangeOk 6296 8 = true := by
  rw [← streamRange_eq 6296 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6304 : rangeOk 6304 8 = true := by
  rw [← streamRange_eq 6304 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6312 : rangeOk 6312 8 = true := by
  rw [← streamRange_eq 6312 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6320 : rangeOk 6320 8 = true := by
  rw [← streamRange_eq 6320 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6328 : rangeOk 6328 8 = true := by
  rw [← streamRange_eq 6328 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6336 : rangeOk 6336 8 = true := by
  rw [← streamRange_eq 6336 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6344 : rangeOk 6344 8 = true := by
  rw [← streamRange_eq 6344 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6352 : rangeOk 6352 8 = true := by
  rw [← streamRange_eq 6352 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6360 : rangeOk 6360 8 = true := by
  rw [← streamRange_eq 6360 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6368 : rangeOk 6368 8 = true := by
  rw [← streamRange_eq 6368 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6376 : rangeOk 6376 8 = true := by
  rw [← streamRange_eq 6376 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6384 : rangeOk 6384 8 = true := by
  rw [← streamRange_eq 6384 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6392 : rangeOk 6392 8 = true := by
  rw [← streamRange_eq 6392 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6400 : rangeOk 6400 8 = true := by
  rw [← streamRange_eq 6400 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6408 : rangeOk 6408 8 = true := by
  rw [← streamRange_eq 6408 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6416 : rangeOk 6416 8 = true := by
  rw [← streamRange_eq 6416 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6424 : rangeOk 6424 8 = true := by
  rw [← streamRange_eq 6424 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6432 : rangeOk 6432 8 = true := by
  rw [← streamRange_eq 6432 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6440 : rangeOk 6440 8 = true := by
  rw [← streamRange_eq 6440 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6448 : rangeOk 6448 8 = true := by
  rw [← streamRange_eq 6448 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6456 : rangeOk 6456 8 = true := by
  rw [← streamRange_eq 6456 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6464 : rangeOk 6464 8 = true := by
  rw [← streamRange_eq 6464 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6472 : rangeOk 6472 8 = true := by
  rw [← streamRange_eq 6472 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6480 : rangeOk 6480 8 = true := by
  rw [← streamRange_eq 6480 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6488 : rangeOk 6488 8 = true := by
  rw [← streamRange_eq 6488 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6496 : rangeOk 6496 8 = true := by
  rw [← streamRange_eq 6496 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6504 : rangeOk 6504 8 = true := by
  rw [← streamRange_eq 6504 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6512 : rangeOk 6512 8 = true := by
  rw [← streamRange_eq 6512 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6520 : rangeOk 6520 8 = true := by
  rw [← streamRange_eq 6520 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6528 : rangeOk 6528 8 = true := by
  rw [← streamRange_eq 6528 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6536 : rangeOk 6536 8 = true := by
  rw [← streamRange_eq 6536 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6544 : rangeOk 6544 8 = true := by
  rw [← streamRange_eq 6544 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6552 : rangeOk 6552 8 = true := by
  rw [← streamRange_eq 6552 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6560 : rangeOk 6560 8 = true := by
  rw [← streamRange_eq 6560 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6568 : rangeOk 6568 8 = true := by
  rw [← streamRange_eq 6568 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6576 : rangeOk 6576 8 = true := by
  rw [← streamRange_eq 6576 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6584 : rangeOk 6584 8 = true := by
  rw [← streamRange_eq 6584 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6592 : rangeOk 6592 8 = true := by
  rw [← streamRange_eq 6592 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6600 : rangeOk 6600 8 = true := by
  rw [← streamRange_eq 6600 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6608 : rangeOk 6608 8 = true := by
  rw [← streamRange_eq 6608 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6616 : rangeOk 6616 8 = true := by
  rw [← streamRange_eq 6616 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6624 : rangeOk 6624 8 = true := by
  rw [← streamRange_eq 6624 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6632 : rangeOk 6632 8 = true := by
  rw [← streamRange_eq 6632 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6640 : rangeOk 6640 8 = true := by
  rw [← streamRange_eq 6640 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6648 : rangeOk 6648 8 = true := by
  rw [← streamRange_eq 6648 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6656 : rangeOk 6656 8 = true := by
  rw [← streamRange_eq 6656 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6664 : rangeOk 6664 8 = true := by
  rw [← streamRange_eq 6664 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6672 : rangeOk 6672 8 = true := by
  rw [← streamRange_eq 6672 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6680 : rangeOk 6680 8 = true := by
  rw [← streamRange_eq 6680 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6688 : rangeOk 6688 8 = true := by
  rw [← streamRange_eq 6688 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6696 : rangeOk 6696 8 = true := by
  rw [← streamRange_eq 6696 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6704 : rangeOk 6704 8 = true := by
  rw [← streamRange_eq 6704 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6712 : rangeOk 6712 8 = true := by
  rw [← streamRange_eq 6712 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6720 : rangeOk 6720 8 = true := by
  rw [← streamRange_eq 6720 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6728 : rangeOk 6728 8 = true := by
  rw [← streamRange_eq 6728 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6736 : rangeOk 6736 8 = true := by
  rw [← streamRange_eq 6736 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6744 : rangeOk 6744 8 = true := by
  rw [← streamRange_eq 6744 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6752 : rangeOk 6752 8 = true := by
  rw [← streamRange_eq 6752 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6760 : rangeOk 6760 8 = true := by
  rw [← streamRange_eq 6760 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6768 : rangeOk 6768 8 = true := by
  rw [← streamRange_eq 6768 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6776 : rangeOk 6776 8 = true := by
  rw [← streamRange_eq 6776 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6784 : rangeOk 6784 8 = true := by
  rw [← streamRange_eq 6784 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6792 : rangeOk 6792 8 = true := by
  rw [← streamRange_eq 6792 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6800 : rangeOk 6800 8 = true := by
  rw [← streamRange_eq 6800 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6808 : rangeOk 6808 8 = true := by
  rw [← streamRange_eq 6808 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6816 : rangeOk 6816 8 = true := by
  rw [← streamRange_eq 6816 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6824 : rangeOk 6824 8 = true := by
  rw [← streamRange_eq 6824 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6832 : rangeOk 6832 8 = true := by
  rw [← streamRange_eq 6832 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6840 : rangeOk 6840 8 = true := by
  rw [← streamRange_eq 6840 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6848 : rangeOk 6848 8 = true := by
  rw [← streamRange_eq 6848 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6856 : rangeOk 6856 8 = true := by
  rw [← streamRange_eq 6856 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6864 : rangeOk 6864 8 = true := by
  rw [← streamRange_eq 6864 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6872 : rangeOk 6872 8 = true := by
  rw [← streamRange_eq 6872 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6880 : rangeOk 6880 8 = true := by
  rw [← streamRange_eq 6880 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6888 : rangeOk 6888 8 = true := by
  rw [← streamRange_eq 6888 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6896 : rangeOk 6896 8 = true := by
  rw [← streamRange_eq 6896 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6904 : rangeOk 6904 8 = true := by
  rw [← streamRange_eq 6904 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6912 : rangeOk 6912 8 = true := by
  rw [← streamRange_eq 6912 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6920 : rangeOk 6920 8 = true := by
  rw [← streamRange_eq 6920 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6928 : rangeOk 6928 8 = true := by
  rw [← streamRange_eq 6928 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6936 : rangeOk 6936 8 = true := by
  rw [← streamRange_eq 6936 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6944 : rangeOk 6944 8 = true := by
  rw [← streamRange_eq 6944 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6952 : rangeOk 6952 8 = true := by
  rw [← streamRange_eq 6952 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6960 : rangeOk 6960 8 = true := by
  rw [← streamRange_eq 6960 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6968 : rangeOk 6968 8 = true := by
  rw [← streamRange_eq 6968 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6976 : rangeOk 6976 8 = true := by
  rw [← streamRange_eq 6976 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6984 : rangeOk 6984 8 = true := by
  rw [← streamRange_eq 6984 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows6992 : rangeOk 6992 8 = true := by
  rw [← streamRange_eq 6992 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows7000 : rangeOk 7000 8 = true := by
  rw [← streamRange_eq 7000 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows7008 : rangeOk 7008 8 = true := by
  rw [← streamRange_eq 7008 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows7016 : rangeOk 7016 8 = true := by
  rw [← streamRange_eq 7016 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows7024 : rangeOk 7024 8 = true := by
  rw [← streamRange_eq 7024 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows7032 : rangeOk 7032 8 = true := by
  rw [← streamRange_eq 7032 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows7040 : rangeOk 7040 8 = true := by
  rw [← streamRange_eq 7040 8]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows7048 : rangeOk 7048 6 = true := by
  rw [← streamRange_eq 7048 6]
  decide +kernel

end Unitary625Search

namespace Unitary625Search

theorem group0 : rangeOk 0 64 = true :=
  (@range_join 0 32 32 (@range_join 0 16 16 (@range_join 0 8 8 rows0 rows8) (@range_join 16 8 8 rows16 rows24)) (@range_join 32 16 16 (@range_join 32 8 8 rows32 rows40) (@range_join 48 8 8 rows48 rows56)))

theorem group64 : rangeOk 64 64 = true :=
  (@range_join 64 32 32 (@range_join 64 16 16 (@range_join 64 8 8 rows64 rows72) (@range_join 80 8 8 rows80 rows88)) (@range_join 96 16 16 (@range_join 96 8 8 rows96 rows104) (@range_join 112 8 8 rows112 rows120)))

theorem group128 : rangeOk 128 64 = true :=
  (@range_join 128 32 32 (@range_join 128 16 16 (@range_join 128 8 8 rows128 rows136) (@range_join 144 8 8 rows144 rows152)) (@range_join 160 16 16 (@range_join 160 8 8 rows160 rows168) (@range_join 176 8 8 rows176 rows184)))

theorem group192 : rangeOk 192 64 = true :=
  (@range_join 192 32 32 (@range_join 192 16 16 (@range_join 192 8 8 rows192 rows200) (@range_join 208 8 8 rows208 rows216)) (@range_join 224 16 16 (@range_join 224 8 8 rows224 rows232) (@range_join 240 8 8 rows240 rows248)))

theorem group256 : rangeOk 256 64 = true :=
  (@range_join 256 32 32 (@range_join 256 16 16 (@range_join 256 8 8 rows256 rows264) (@range_join 272 8 8 rows272 rows280)) (@range_join 288 16 16 (@range_join 288 8 8 rows288 rows296) (@range_join 304 8 8 rows304 rows312)))

theorem group320 : rangeOk 320 64 = true :=
  (@range_join 320 32 32 (@range_join 320 16 16 (@range_join 320 8 8 rows320 rows328) (@range_join 336 8 8 rows336 rows344)) (@range_join 352 16 16 (@range_join 352 8 8 rows352 rows360) (@range_join 368 8 8 rows368 rows376)))

theorem group384 : rangeOk 384 64 = true :=
  (@range_join 384 32 32 (@range_join 384 16 16 (@range_join 384 8 8 rows384 rows392) (@range_join 400 8 8 rows400 rows408)) (@range_join 416 16 16 (@range_join 416 8 8 rows416 rows424) (@range_join 432 8 8 rows432 rows440)))

theorem group448 : rangeOk 448 64 = true :=
  (@range_join 448 32 32 (@range_join 448 16 16 (@range_join 448 8 8 rows448 rows456) (@range_join 464 8 8 rows464 rows472)) (@range_join 480 16 16 (@range_join 480 8 8 rows480 rows488) (@range_join 496 8 8 rows496 rows504)))

theorem group512 : rangeOk 512 64 = true :=
  (@range_join 512 32 32 (@range_join 512 16 16 (@range_join 512 8 8 rows512 rows520) (@range_join 528 8 8 rows528 rows536)) (@range_join 544 16 16 (@range_join 544 8 8 rows544 rows552) (@range_join 560 8 8 rows560 rows568)))

theorem group576 : rangeOk 576 64 = true :=
  (@range_join 576 32 32 (@range_join 576 16 16 (@range_join 576 8 8 rows576 rows584) (@range_join 592 8 8 rows592 rows600)) (@range_join 608 16 16 (@range_join 608 8 8 rows608 rows616) (@range_join 624 8 8 rows624 rows632)))

theorem group640 : rangeOk 640 64 = true :=
  (@range_join 640 32 32 (@range_join 640 16 16 (@range_join 640 8 8 rows640 rows648) (@range_join 656 8 8 rows656 rows664)) (@range_join 672 16 16 (@range_join 672 8 8 rows672 rows680) (@range_join 688 8 8 rows688 rows696)))

theorem group704 : rangeOk 704 64 = true :=
  (@range_join 704 32 32 (@range_join 704 16 16 (@range_join 704 8 8 rows704 rows712) (@range_join 720 8 8 rows720 rows728)) (@range_join 736 16 16 (@range_join 736 8 8 rows736 rows744) (@range_join 752 8 8 rows752 rows760)))

theorem group768 : rangeOk 768 64 = true :=
  (@range_join 768 32 32 (@range_join 768 16 16 (@range_join 768 8 8 rows768 rows776) (@range_join 784 8 8 rows784 rows792)) (@range_join 800 16 16 (@range_join 800 8 8 rows800 rows808) (@range_join 816 8 8 rows816 rows824)))

theorem group832 : rangeOk 832 64 = true :=
  (@range_join 832 32 32 (@range_join 832 16 16 (@range_join 832 8 8 rows832 rows840) (@range_join 848 8 8 rows848 rows856)) (@range_join 864 16 16 (@range_join 864 8 8 rows864 rows872) (@range_join 880 8 8 rows880 rows888)))

theorem group896 : rangeOk 896 64 = true :=
  (@range_join 896 32 32 (@range_join 896 16 16 (@range_join 896 8 8 rows896 rows904) (@range_join 912 8 8 rows912 rows920)) (@range_join 928 16 16 (@range_join 928 8 8 rows928 rows936) (@range_join 944 8 8 rows944 rows952)))

theorem group960 : rangeOk 960 64 = true :=
  (@range_join 960 32 32 (@range_join 960 16 16 (@range_join 960 8 8 rows960 rows968) (@range_join 976 8 8 rows976 rows984)) (@range_join 992 16 16 (@range_join 992 8 8 rows992 rows1000) (@range_join 1008 8 8 rows1008 rows1016)))

theorem group1024 : rangeOk 1024 64 = true :=
  (@range_join 1024 32 32 (@range_join 1024 16 16 (@range_join 1024 8 8 rows1024 rows1032) (@range_join 1040 8 8 rows1040 rows1048)) (@range_join 1056 16 16 (@range_join 1056 8 8 rows1056 rows1064) (@range_join 1072 8 8 rows1072 rows1080)))

theorem group1088 : rangeOk 1088 64 = true :=
  (@range_join 1088 32 32 (@range_join 1088 16 16 (@range_join 1088 8 8 rows1088 rows1096) (@range_join 1104 8 8 rows1104 rows1112)) (@range_join 1120 16 16 (@range_join 1120 8 8 rows1120 rows1128) (@range_join 1136 8 8 rows1136 rows1144)))

theorem group1152 : rangeOk 1152 64 = true :=
  (@range_join 1152 32 32 (@range_join 1152 16 16 (@range_join 1152 8 8 rows1152 rows1160) (@range_join 1168 8 8 rows1168 rows1176)) (@range_join 1184 16 16 (@range_join 1184 8 8 rows1184 rows1192) (@range_join 1200 8 8 rows1200 rows1208)))

theorem group1216 : rangeOk 1216 64 = true :=
  (@range_join 1216 32 32 (@range_join 1216 16 16 (@range_join 1216 8 8 rows1216 rows1224) (@range_join 1232 8 8 rows1232 rows1240)) (@range_join 1248 16 16 (@range_join 1248 8 8 rows1248 rows1256) (@range_join 1264 8 8 rows1264 rows1272)))

theorem group1280 : rangeOk 1280 64 = true :=
  (@range_join 1280 32 32 (@range_join 1280 16 16 (@range_join 1280 8 8 rows1280 rows1288) (@range_join 1296 8 8 rows1296 rows1304)) (@range_join 1312 16 16 (@range_join 1312 8 8 rows1312 rows1320) (@range_join 1328 8 8 rows1328 rows1336)))

theorem group1344 : rangeOk 1344 64 = true :=
  (@range_join 1344 32 32 (@range_join 1344 16 16 (@range_join 1344 8 8 rows1344 rows1352) (@range_join 1360 8 8 rows1360 rows1368)) (@range_join 1376 16 16 (@range_join 1376 8 8 rows1376 rows1384) (@range_join 1392 8 8 rows1392 rows1400)))

theorem group1408 : rangeOk 1408 64 = true :=
  (@range_join 1408 32 32 (@range_join 1408 16 16 (@range_join 1408 8 8 rows1408 rows1416) (@range_join 1424 8 8 rows1424 rows1432)) (@range_join 1440 16 16 (@range_join 1440 8 8 rows1440 rows1448) (@range_join 1456 8 8 rows1456 rows1464)))

theorem group1472 : rangeOk 1472 64 = true :=
  (@range_join 1472 32 32 (@range_join 1472 16 16 (@range_join 1472 8 8 rows1472 rows1480) (@range_join 1488 8 8 rows1488 rows1496)) (@range_join 1504 16 16 (@range_join 1504 8 8 rows1504 rows1512) (@range_join 1520 8 8 rows1520 rows1528)))

theorem group1536 : rangeOk 1536 64 = true :=
  (@range_join 1536 32 32 (@range_join 1536 16 16 (@range_join 1536 8 8 rows1536 rows1544) (@range_join 1552 8 8 rows1552 rows1560)) (@range_join 1568 16 16 (@range_join 1568 8 8 rows1568 rows1576) (@range_join 1584 8 8 rows1584 rows1592)))

theorem group1600 : rangeOk 1600 64 = true :=
  (@range_join 1600 32 32 (@range_join 1600 16 16 (@range_join 1600 8 8 rows1600 rows1608) (@range_join 1616 8 8 rows1616 rows1624)) (@range_join 1632 16 16 (@range_join 1632 8 8 rows1632 rows1640) (@range_join 1648 8 8 rows1648 rows1656)))

theorem group1664 : rangeOk 1664 64 = true :=
  (@range_join 1664 32 32 (@range_join 1664 16 16 (@range_join 1664 8 8 rows1664 rows1672) (@range_join 1680 8 8 rows1680 rows1688)) (@range_join 1696 16 16 (@range_join 1696 8 8 rows1696 rows1704) (@range_join 1712 8 8 rows1712 rows1720)))

theorem group1728 : rangeOk 1728 64 = true :=
  (@range_join 1728 32 32 (@range_join 1728 16 16 (@range_join 1728 8 8 rows1728 rows1736) (@range_join 1744 8 8 rows1744 rows1752)) (@range_join 1760 16 16 (@range_join 1760 8 8 rows1760 rows1768) (@range_join 1776 8 8 rows1776 rows1784)))

theorem group1792 : rangeOk 1792 64 = true :=
  (@range_join 1792 32 32 (@range_join 1792 16 16 (@range_join 1792 8 8 rows1792 rows1800) (@range_join 1808 8 8 rows1808 rows1816)) (@range_join 1824 16 16 (@range_join 1824 8 8 rows1824 rows1832) (@range_join 1840 8 8 rows1840 rows1848)))

theorem group1856 : rangeOk 1856 64 = true :=
  (@range_join 1856 32 32 (@range_join 1856 16 16 (@range_join 1856 8 8 rows1856 rows1864) (@range_join 1872 8 8 rows1872 rows1880)) (@range_join 1888 16 16 (@range_join 1888 8 8 rows1888 rows1896) (@range_join 1904 8 8 rows1904 rows1912)))

theorem group1920 : rangeOk 1920 64 = true :=
  (@range_join 1920 32 32 (@range_join 1920 16 16 (@range_join 1920 8 8 rows1920 rows1928) (@range_join 1936 8 8 rows1936 rows1944)) (@range_join 1952 16 16 (@range_join 1952 8 8 rows1952 rows1960) (@range_join 1968 8 8 rows1968 rows1976)))

theorem group1984 : rangeOk 1984 64 = true :=
  (@range_join 1984 32 32 (@range_join 1984 16 16 (@range_join 1984 8 8 rows1984 rows1992) (@range_join 2000 8 8 rows2000 rows2008)) (@range_join 2016 16 16 (@range_join 2016 8 8 rows2016 rows2024) (@range_join 2032 8 8 rows2032 rows2040)))

theorem group2048 : rangeOk 2048 64 = true :=
  (@range_join 2048 32 32 (@range_join 2048 16 16 (@range_join 2048 8 8 rows2048 rows2056) (@range_join 2064 8 8 rows2064 rows2072)) (@range_join 2080 16 16 (@range_join 2080 8 8 rows2080 rows2088) (@range_join 2096 8 8 rows2096 rows2104)))

theorem group2112 : rangeOk 2112 64 = true :=
  (@range_join 2112 32 32 (@range_join 2112 16 16 (@range_join 2112 8 8 rows2112 rows2120) (@range_join 2128 8 8 rows2128 rows2136)) (@range_join 2144 16 16 (@range_join 2144 8 8 rows2144 rows2152) (@range_join 2160 8 8 rows2160 rows2168)))

theorem group2176 : rangeOk 2176 64 = true :=
  (@range_join 2176 32 32 (@range_join 2176 16 16 (@range_join 2176 8 8 rows2176 rows2184) (@range_join 2192 8 8 rows2192 rows2200)) (@range_join 2208 16 16 (@range_join 2208 8 8 rows2208 rows2216) (@range_join 2224 8 8 rows2224 rows2232)))

theorem group2240 : rangeOk 2240 64 = true :=
  (@range_join 2240 32 32 (@range_join 2240 16 16 (@range_join 2240 8 8 rows2240 rows2248) (@range_join 2256 8 8 rows2256 rows2264)) (@range_join 2272 16 16 (@range_join 2272 8 8 rows2272 rows2280) (@range_join 2288 8 8 rows2288 rows2296)))

theorem group2304 : rangeOk 2304 64 = true :=
  (@range_join 2304 32 32 (@range_join 2304 16 16 (@range_join 2304 8 8 rows2304 rows2312) (@range_join 2320 8 8 rows2320 rows2328)) (@range_join 2336 16 16 (@range_join 2336 8 8 rows2336 rows2344) (@range_join 2352 8 8 rows2352 rows2360)))

theorem group2368 : rangeOk 2368 64 = true :=
  (@range_join 2368 32 32 (@range_join 2368 16 16 (@range_join 2368 8 8 rows2368 rows2376) (@range_join 2384 8 8 rows2384 rows2392)) (@range_join 2400 16 16 (@range_join 2400 8 8 rows2400 rows2408) (@range_join 2416 8 8 rows2416 rows2424)))

theorem group2432 : rangeOk 2432 64 = true :=
  (@range_join 2432 32 32 (@range_join 2432 16 16 (@range_join 2432 8 8 rows2432 rows2440) (@range_join 2448 8 8 rows2448 rows2456)) (@range_join 2464 16 16 (@range_join 2464 8 8 rows2464 rows2472) (@range_join 2480 8 8 rows2480 rows2488)))

theorem group2496 : rangeOk 2496 64 = true :=
  (@range_join 2496 32 32 (@range_join 2496 16 16 (@range_join 2496 8 8 rows2496 rows2504) (@range_join 2512 8 8 rows2512 rows2520)) (@range_join 2528 16 16 (@range_join 2528 8 8 rows2528 rows2536) (@range_join 2544 8 8 rows2544 rows2552)))

theorem group2560 : rangeOk 2560 64 = true :=
  (@range_join 2560 32 32 (@range_join 2560 16 16 (@range_join 2560 8 8 rows2560 rows2568) (@range_join 2576 8 8 rows2576 rows2584)) (@range_join 2592 16 16 (@range_join 2592 8 8 rows2592 rows2600) (@range_join 2608 8 8 rows2608 rows2616)))

theorem group2624 : rangeOk 2624 64 = true :=
  (@range_join 2624 32 32 (@range_join 2624 16 16 (@range_join 2624 8 8 rows2624 rows2632) (@range_join 2640 8 8 rows2640 rows2648)) (@range_join 2656 16 16 (@range_join 2656 8 8 rows2656 rows2664) (@range_join 2672 8 8 rows2672 rows2680)))

theorem group2688 : rangeOk 2688 64 = true :=
  (@range_join 2688 32 32 (@range_join 2688 16 16 (@range_join 2688 8 8 rows2688 rows2696) (@range_join 2704 8 8 rows2704 rows2712)) (@range_join 2720 16 16 (@range_join 2720 8 8 rows2720 rows2728) (@range_join 2736 8 8 rows2736 rows2744)))

theorem group2752 : rangeOk 2752 64 = true :=
  (@range_join 2752 32 32 (@range_join 2752 16 16 (@range_join 2752 8 8 rows2752 rows2760) (@range_join 2768 8 8 rows2768 rows2776)) (@range_join 2784 16 16 (@range_join 2784 8 8 rows2784 rows2792) (@range_join 2800 8 8 rows2800 rows2808)))

theorem group2816 : rangeOk 2816 64 = true :=
  (@range_join 2816 32 32 (@range_join 2816 16 16 (@range_join 2816 8 8 rows2816 rows2824) (@range_join 2832 8 8 rows2832 rows2840)) (@range_join 2848 16 16 (@range_join 2848 8 8 rows2848 rows2856) (@range_join 2864 8 8 rows2864 rows2872)))

theorem group2880 : rangeOk 2880 64 = true :=
  (@range_join 2880 32 32 (@range_join 2880 16 16 (@range_join 2880 8 8 rows2880 rows2888) (@range_join 2896 8 8 rows2896 rows2904)) (@range_join 2912 16 16 (@range_join 2912 8 8 rows2912 rows2920) (@range_join 2928 8 8 rows2928 rows2936)))

theorem group2944 : rangeOk 2944 64 = true :=
  (@range_join 2944 32 32 (@range_join 2944 16 16 (@range_join 2944 8 8 rows2944 rows2952) (@range_join 2960 8 8 rows2960 rows2968)) (@range_join 2976 16 16 (@range_join 2976 8 8 rows2976 rows2984) (@range_join 2992 8 8 rows2992 rows3000)))

theorem group3008 : rangeOk 3008 64 = true :=
  (@range_join 3008 32 32 (@range_join 3008 16 16 (@range_join 3008 8 8 rows3008 rows3016) (@range_join 3024 8 8 rows3024 rows3032)) (@range_join 3040 16 16 (@range_join 3040 8 8 rows3040 rows3048) (@range_join 3056 8 8 rows3056 rows3064)))

theorem group3072 : rangeOk 3072 64 = true :=
  (@range_join 3072 32 32 (@range_join 3072 16 16 (@range_join 3072 8 8 rows3072 rows3080) (@range_join 3088 8 8 rows3088 rows3096)) (@range_join 3104 16 16 (@range_join 3104 8 8 rows3104 rows3112) (@range_join 3120 8 8 rows3120 rows3128)))

theorem group3136 : rangeOk 3136 64 = true :=
  (@range_join 3136 32 32 (@range_join 3136 16 16 (@range_join 3136 8 8 rows3136 rows3144) (@range_join 3152 8 8 rows3152 rows3160)) (@range_join 3168 16 16 (@range_join 3168 8 8 rows3168 rows3176) (@range_join 3184 8 8 rows3184 rows3192)))

theorem group3200 : rangeOk 3200 64 = true :=
  (@range_join 3200 32 32 (@range_join 3200 16 16 (@range_join 3200 8 8 rows3200 rows3208) (@range_join 3216 8 8 rows3216 rows3224)) (@range_join 3232 16 16 (@range_join 3232 8 8 rows3232 rows3240) (@range_join 3248 8 8 rows3248 rows3256)))

theorem group3264 : rangeOk 3264 64 = true :=
  (@range_join 3264 32 32 (@range_join 3264 16 16 (@range_join 3264 8 8 rows3264 rows3272) (@range_join 3280 8 8 rows3280 rows3288)) (@range_join 3296 16 16 (@range_join 3296 8 8 rows3296 rows3304) (@range_join 3312 8 8 rows3312 rows3320)))

theorem group3328 : rangeOk 3328 64 = true :=
  (@range_join 3328 32 32 (@range_join 3328 16 16 (@range_join 3328 8 8 rows3328 rows3336) (@range_join 3344 8 8 rows3344 rows3352)) (@range_join 3360 16 16 (@range_join 3360 8 8 rows3360 rows3368) (@range_join 3376 8 8 rows3376 rows3384)))

theorem group3392 : rangeOk 3392 64 = true :=
  (@range_join 3392 32 32 (@range_join 3392 16 16 (@range_join 3392 8 8 rows3392 rows3400) (@range_join 3408 8 8 rows3408 rows3416)) (@range_join 3424 16 16 (@range_join 3424 8 8 rows3424 rows3432) (@range_join 3440 8 8 rows3440 rows3448)))

theorem group3456 : rangeOk 3456 64 = true :=
  (@range_join 3456 32 32 (@range_join 3456 16 16 (@range_join 3456 8 8 rows3456 rows3464) (@range_join 3472 8 8 rows3472 rows3480)) (@range_join 3488 16 16 (@range_join 3488 8 8 rows3488 rows3496) (@range_join 3504 8 8 rows3504 rows3512)))

theorem group3520 : rangeOk 3520 64 = true :=
  (@range_join 3520 32 32 (@range_join 3520 16 16 (@range_join 3520 8 8 rows3520 rows3528) (@range_join 3536 8 8 rows3536 rows3544)) (@range_join 3552 16 16 (@range_join 3552 8 8 rows3552 rows3560) (@range_join 3568 8 8 rows3568 rows3576)))

theorem group3584 : rangeOk 3584 64 = true :=
  (@range_join 3584 32 32 (@range_join 3584 16 16 (@range_join 3584 8 8 rows3584 rows3592) (@range_join 3600 8 8 rows3600 rows3608)) (@range_join 3616 16 16 (@range_join 3616 8 8 rows3616 rows3624) (@range_join 3632 8 8 rows3632 rows3640)))

theorem group3648 : rangeOk 3648 64 = true :=
  (@range_join 3648 32 32 (@range_join 3648 16 16 (@range_join 3648 8 8 rows3648 rows3656) (@range_join 3664 8 8 rows3664 rows3672)) (@range_join 3680 16 16 (@range_join 3680 8 8 rows3680 rows3688) (@range_join 3696 8 8 rows3696 rows3704)))

theorem group3712 : rangeOk 3712 64 = true :=
  (@range_join 3712 32 32 (@range_join 3712 16 16 (@range_join 3712 8 8 rows3712 rows3720) (@range_join 3728 8 8 rows3728 rows3736)) (@range_join 3744 16 16 (@range_join 3744 8 8 rows3744 rows3752) (@range_join 3760 8 8 rows3760 rows3768)))

theorem group3776 : rangeOk 3776 64 = true :=
  (@range_join 3776 32 32 (@range_join 3776 16 16 (@range_join 3776 8 8 rows3776 rows3784) (@range_join 3792 8 8 rows3792 rows3800)) (@range_join 3808 16 16 (@range_join 3808 8 8 rows3808 rows3816) (@range_join 3824 8 8 rows3824 rows3832)))

theorem group3840 : rangeOk 3840 64 = true :=
  (@range_join 3840 32 32 (@range_join 3840 16 16 (@range_join 3840 8 8 rows3840 rows3848) (@range_join 3856 8 8 rows3856 rows3864)) (@range_join 3872 16 16 (@range_join 3872 8 8 rows3872 rows3880) (@range_join 3888 8 8 rows3888 rows3896)))

theorem group3904 : rangeOk 3904 64 = true :=
  (@range_join 3904 32 32 (@range_join 3904 16 16 (@range_join 3904 8 8 rows3904 rows3912) (@range_join 3920 8 8 rows3920 rows3928)) (@range_join 3936 16 16 (@range_join 3936 8 8 rows3936 rows3944) (@range_join 3952 8 8 rows3952 rows3960)))

theorem group3968 : rangeOk 3968 64 = true :=
  (@range_join 3968 32 32 (@range_join 3968 16 16 (@range_join 3968 8 8 rows3968 rows3976) (@range_join 3984 8 8 rows3984 rows3992)) (@range_join 4000 16 16 (@range_join 4000 8 8 rows4000 rows4008) (@range_join 4016 8 8 rows4016 rows4024)))

theorem group4032 : rangeOk 4032 64 = true :=
  (@range_join 4032 32 32 (@range_join 4032 16 16 (@range_join 4032 8 8 rows4032 rows4040) (@range_join 4048 8 8 rows4048 rows4056)) (@range_join 4064 16 16 (@range_join 4064 8 8 rows4064 rows4072) (@range_join 4080 8 8 rows4080 rows4088)))

theorem group4096 : rangeOk 4096 64 = true :=
  (@range_join 4096 32 32 (@range_join 4096 16 16 (@range_join 4096 8 8 rows4096 rows4104) (@range_join 4112 8 8 rows4112 rows4120)) (@range_join 4128 16 16 (@range_join 4128 8 8 rows4128 rows4136) (@range_join 4144 8 8 rows4144 rows4152)))

theorem group4160 : rangeOk 4160 64 = true :=
  (@range_join 4160 32 32 (@range_join 4160 16 16 (@range_join 4160 8 8 rows4160 rows4168) (@range_join 4176 8 8 rows4176 rows4184)) (@range_join 4192 16 16 (@range_join 4192 8 8 rows4192 rows4200) (@range_join 4208 8 8 rows4208 rows4216)))

theorem group4224 : rangeOk 4224 64 = true :=
  (@range_join 4224 32 32 (@range_join 4224 16 16 (@range_join 4224 8 8 rows4224 rows4232) (@range_join 4240 8 8 rows4240 rows4248)) (@range_join 4256 16 16 (@range_join 4256 8 8 rows4256 rows4264) (@range_join 4272 8 8 rows4272 rows4280)))

theorem group4288 : rangeOk 4288 64 = true :=
  (@range_join 4288 32 32 (@range_join 4288 16 16 (@range_join 4288 8 8 rows4288 rows4296) (@range_join 4304 8 8 rows4304 rows4312)) (@range_join 4320 16 16 (@range_join 4320 8 8 rows4320 rows4328) (@range_join 4336 8 8 rows4336 rows4344)))

theorem group4352 : rangeOk 4352 64 = true :=
  (@range_join 4352 32 32 (@range_join 4352 16 16 (@range_join 4352 8 8 rows4352 rows4360) (@range_join 4368 8 8 rows4368 rows4376)) (@range_join 4384 16 16 (@range_join 4384 8 8 rows4384 rows4392) (@range_join 4400 8 8 rows4400 rows4408)))

theorem group4416 : rangeOk 4416 64 = true :=
  (@range_join 4416 32 32 (@range_join 4416 16 16 (@range_join 4416 8 8 rows4416 rows4424) (@range_join 4432 8 8 rows4432 rows4440)) (@range_join 4448 16 16 (@range_join 4448 8 8 rows4448 rows4456) (@range_join 4464 8 8 rows4464 rows4472)))

theorem group4480 : rangeOk 4480 64 = true :=
  (@range_join 4480 32 32 (@range_join 4480 16 16 (@range_join 4480 8 8 rows4480 rows4488) (@range_join 4496 8 8 rows4496 rows4504)) (@range_join 4512 16 16 (@range_join 4512 8 8 rows4512 rows4520) (@range_join 4528 8 8 rows4528 rows4536)))

theorem group4544 : rangeOk 4544 64 = true :=
  (@range_join 4544 32 32 (@range_join 4544 16 16 (@range_join 4544 8 8 rows4544 rows4552) (@range_join 4560 8 8 rows4560 rows4568)) (@range_join 4576 16 16 (@range_join 4576 8 8 rows4576 rows4584) (@range_join 4592 8 8 rows4592 rows4600)))

theorem group4608 : rangeOk 4608 64 = true :=
  (@range_join 4608 32 32 (@range_join 4608 16 16 (@range_join 4608 8 8 rows4608 rows4616) (@range_join 4624 8 8 rows4624 rows4632)) (@range_join 4640 16 16 (@range_join 4640 8 8 rows4640 rows4648) (@range_join 4656 8 8 rows4656 rows4664)))

theorem group4672 : rangeOk 4672 64 = true :=
  (@range_join 4672 32 32 (@range_join 4672 16 16 (@range_join 4672 8 8 rows4672 rows4680) (@range_join 4688 8 8 rows4688 rows4696)) (@range_join 4704 16 16 (@range_join 4704 8 8 rows4704 rows4712) (@range_join 4720 8 8 rows4720 rows4728)))

theorem group4736 : rangeOk 4736 64 = true :=
  (@range_join 4736 32 32 (@range_join 4736 16 16 (@range_join 4736 8 8 rows4736 rows4744) (@range_join 4752 8 8 rows4752 rows4760)) (@range_join 4768 16 16 (@range_join 4768 8 8 rows4768 rows4776) (@range_join 4784 8 8 rows4784 rows4792)))

theorem group4800 : rangeOk 4800 64 = true :=
  (@range_join 4800 32 32 (@range_join 4800 16 16 (@range_join 4800 8 8 rows4800 rows4808) (@range_join 4816 8 8 rows4816 rows4824)) (@range_join 4832 16 16 (@range_join 4832 8 8 rows4832 rows4840) (@range_join 4848 8 8 rows4848 rows4856)))

theorem group4864 : rangeOk 4864 64 = true :=
  (@range_join 4864 32 32 (@range_join 4864 16 16 (@range_join 4864 8 8 rows4864 rows4872) (@range_join 4880 8 8 rows4880 rows4888)) (@range_join 4896 16 16 (@range_join 4896 8 8 rows4896 rows4904) (@range_join 4912 8 8 rows4912 rows4920)))

theorem group4928 : rangeOk 4928 64 = true :=
  (@range_join 4928 32 32 (@range_join 4928 16 16 (@range_join 4928 8 8 rows4928 rows4936) (@range_join 4944 8 8 rows4944 rows4952)) (@range_join 4960 16 16 (@range_join 4960 8 8 rows4960 rows4968) (@range_join 4976 8 8 rows4976 rows4984)))

theorem group4992 : rangeOk 4992 64 = true :=
  (@range_join 4992 32 32 (@range_join 4992 16 16 (@range_join 4992 8 8 rows4992 rows5000) (@range_join 5008 8 8 rows5008 rows5016)) (@range_join 5024 16 16 (@range_join 5024 8 8 rows5024 rows5032) (@range_join 5040 8 8 rows5040 rows5048)))

theorem group5056 : rangeOk 5056 64 = true :=
  (@range_join 5056 32 32 (@range_join 5056 16 16 (@range_join 5056 8 8 rows5056 rows5064) (@range_join 5072 8 8 rows5072 rows5080)) (@range_join 5088 16 16 (@range_join 5088 8 8 rows5088 rows5096) (@range_join 5104 8 8 rows5104 rows5112)))

theorem group5120 : rangeOk 5120 64 = true :=
  (@range_join 5120 32 32 (@range_join 5120 16 16 (@range_join 5120 8 8 rows5120 rows5128) (@range_join 5136 8 8 rows5136 rows5144)) (@range_join 5152 16 16 (@range_join 5152 8 8 rows5152 rows5160) (@range_join 5168 8 8 rows5168 rows5176)))

theorem group5184 : rangeOk 5184 64 = true :=
  (@range_join 5184 32 32 (@range_join 5184 16 16 (@range_join 5184 8 8 rows5184 rows5192) (@range_join 5200 8 8 rows5200 rows5208)) (@range_join 5216 16 16 (@range_join 5216 8 8 rows5216 rows5224) (@range_join 5232 8 8 rows5232 rows5240)))

theorem group5248 : rangeOk 5248 64 = true :=
  (@range_join 5248 32 32 (@range_join 5248 16 16 (@range_join 5248 8 8 rows5248 rows5256) (@range_join 5264 8 8 rows5264 rows5272)) (@range_join 5280 16 16 (@range_join 5280 8 8 rows5280 rows5288) (@range_join 5296 8 8 rows5296 rows5304)))

theorem group5312 : rangeOk 5312 64 = true :=
  (@range_join 5312 32 32 (@range_join 5312 16 16 (@range_join 5312 8 8 rows5312 rows5320) (@range_join 5328 8 8 rows5328 rows5336)) (@range_join 5344 16 16 (@range_join 5344 8 8 rows5344 rows5352) (@range_join 5360 8 8 rows5360 rows5368)))

theorem group5376 : rangeOk 5376 64 = true :=
  (@range_join 5376 32 32 (@range_join 5376 16 16 (@range_join 5376 8 8 rows5376 rows5384) (@range_join 5392 8 8 rows5392 rows5400)) (@range_join 5408 16 16 (@range_join 5408 8 8 rows5408 rows5416) (@range_join 5424 8 8 rows5424 rows5432)))

theorem group5440 : rangeOk 5440 64 = true :=
  (@range_join 5440 32 32 (@range_join 5440 16 16 (@range_join 5440 8 8 rows5440 rows5448) (@range_join 5456 8 8 rows5456 rows5464)) (@range_join 5472 16 16 (@range_join 5472 8 8 rows5472 rows5480) (@range_join 5488 8 8 rows5488 rows5496)))

theorem group5504 : rangeOk 5504 64 = true :=
  (@range_join 5504 32 32 (@range_join 5504 16 16 (@range_join 5504 8 8 rows5504 rows5512) (@range_join 5520 8 8 rows5520 rows5528)) (@range_join 5536 16 16 (@range_join 5536 8 8 rows5536 rows5544) (@range_join 5552 8 8 rows5552 rows5560)))

theorem group5568 : rangeOk 5568 64 = true :=
  (@range_join 5568 32 32 (@range_join 5568 16 16 (@range_join 5568 8 8 rows5568 rows5576) (@range_join 5584 8 8 rows5584 rows5592)) (@range_join 5600 16 16 (@range_join 5600 8 8 rows5600 rows5608) (@range_join 5616 8 8 rows5616 rows5624)))

theorem group5632 : rangeOk 5632 64 = true :=
  (@range_join 5632 32 32 (@range_join 5632 16 16 (@range_join 5632 8 8 rows5632 rows5640) (@range_join 5648 8 8 rows5648 rows5656)) (@range_join 5664 16 16 (@range_join 5664 8 8 rows5664 rows5672) (@range_join 5680 8 8 rows5680 rows5688)))

theorem group5696 : rangeOk 5696 64 = true :=
  (@range_join 5696 32 32 (@range_join 5696 16 16 (@range_join 5696 8 8 rows5696 rows5704) (@range_join 5712 8 8 rows5712 rows5720)) (@range_join 5728 16 16 (@range_join 5728 8 8 rows5728 rows5736) (@range_join 5744 8 8 rows5744 rows5752)))

theorem group5760 : rangeOk 5760 64 = true :=
  (@range_join 5760 32 32 (@range_join 5760 16 16 (@range_join 5760 8 8 rows5760 rows5768) (@range_join 5776 8 8 rows5776 rows5784)) (@range_join 5792 16 16 (@range_join 5792 8 8 rows5792 rows5800) (@range_join 5808 8 8 rows5808 rows5816)))

theorem group5824 : rangeOk 5824 64 = true :=
  (@range_join 5824 32 32 (@range_join 5824 16 16 (@range_join 5824 8 8 rows5824 rows5832) (@range_join 5840 8 8 rows5840 rows5848)) (@range_join 5856 16 16 (@range_join 5856 8 8 rows5856 rows5864) (@range_join 5872 8 8 rows5872 rows5880)))

theorem group5888 : rangeOk 5888 64 = true :=
  (@range_join 5888 32 32 (@range_join 5888 16 16 (@range_join 5888 8 8 rows5888 rows5896) (@range_join 5904 8 8 rows5904 rows5912)) (@range_join 5920 16 16 (@range_join 5920 8 8 rows5920 rows5928) (@range_join 5936 8 8 rows5936 rows5944)))

theorem group5952 : rangeOk 5952 64 = true :=
  (@range_join 5952 32 32 (@range_join 5952 16 16 (@range_join 5952 8 8 rows5952 rows5960) (@range_join 5968 8 8 rows5968 rows5976)) (@range_join 5984 16 16 (@range_join 5984 8 8 rows5984 rows5992) (@range_join 6000 8 8 rows6000 rows6008)))

theorem group6016 : rangeOk 6016 64 = true :=
  (@range_join 6016 32 32 (@range_join 6016 16 16 (@range_join 6016 8 8 rows6016 rows6024) (@range_join 6032 8 8 rows6032 rows6040)) (@range_join 6048 16 16 (@range_join 6048 8 8 rows6048 rows6056) (@range_join 6064 8 8 rows6064 rows6072)))

theorem group6080 : rangeOk 6080 64 = true :=
  (@range_join 6080 32 32 (@range_join 6080 16 16 (@range_join 6080 8 8 rows6080 rows6088) (@range_join 6096 8 8 rows6096 rows6104)) (@range_join 6112 16 16 (@range_join 6112 8 8 rows6112 rows6120) (@range_join 6128 8 8 rows6128 rows6136)))

theorem group6144 : rangeOk 6144 64 = true :=
  (@range_join 6144 32 32 (@range_join 6144 16 16 (@range_join 6144 8 8 rows6144 rows6152) (@range_join 6160 8 8 rows6160 rows6168)) (@range_join 6176 16 16 (@range_join 6176 8 8 rows6176 rows6184) (@range_join 6192 8 8 rows6192 rows6200)))

theorem group6208 : rangeOk 6208 64 = true :=
  (@range_join 6208 32 32 (@range_join 6208 16 16 (@range_join 6208 8 8 rows6208 rows6216) (@range_join 6224 8 8 rows6224 rows6232)) (@range_join 6240 16 16 (@range_join 6240 8 8 rows6240 rows6248) (@range_join 6256 8 8 rows6256 rows6264)))

theorem group6272 : rangeOk 6272 64 = true :=
  (@range_join 6272 32 32 (@range_join 6272 16 16 (@range_join 6272 8 8 rows6272 rows6280) (@range_join 6288 8 8 rows6288 rows6296)) (@range_join 6304 16 16 (@range_join 6304 8 8 rows6304 rows6312) (@range_join 6320 8 8 rows6320 rows6328)))

theorem group6336 : rangeOk 6336 64 = true :=
  (@range_join 6336 32 32 (@range_join 6336 16 16 (@range_join 6336 8 8 rows6336 rows6344) (@range_join 6352 8 8 rows6352 rows6360)) (@range_join 6368 16 16 (@range_join 6368 8 8 rows6368 rows6376) (@range_join 6384 8 8 rows6384 rows6392)))

theorem group6400 : rangeOk 6400 64 = true :=
  (@range_join 6400 32 32 (@range_join 6400 16 16 (@range_join 6400 8 8 rows6400 rows6408) (@range_join 6416 8 8 rows6416 rows6424)) (@range_join 6432 16 16 (@range_join 6432 8 8 rows6432 rows6440) (@range_join 6448 8 8 rows6448 rows6456)))

theorem group6464 : rangeOk 6464 64 = true :=
  (@range_join 6464 32 32 (@range_join 6464 16 16 (@range_join 6464 8 8 rows6464 rows6472) (@range_join 6480 8 8 rows6480 rows6488)) (@range_join 6496 16 16 (@range_join 6496 8 8 rows6496 rows6504) (@range_join 6512 8 8 rows6512 rows6520)))

theorem group6528 : rangeOk 6528 64 = true :=
  (@range_join 6528 32 32 (@range_join 6528 16 16 (@range_join 6528 8 8 rows6528 rows6536) (@range_join 6544 8 8 rows6544 rows6552)) (@range_join 6560 16 16 (@range_join 6560 8 8 rows6560 rows6568) (@range_join 6576 8 8 rows6576 rows6584)))

theorem group6592 : rangeOk 6592 64 = true :=
  (@range_join 6592 32 32 (@range_join 6592 16 16 (@range_join 6592 8 8 rows6592 rows6600) (@range_join 6608 8 8 rows6608 rows6616)) (@range_join 6624 16 16 (@range_join 6624 8 8 rows6624 rows6632) (@range_join 6640 8 8 rows6640 rows6648)))

theorem group6656 : rangeOk 6656 64 = true :=
  (@range_join 6656 32 32 (@range_join 6656 16 16 (@range_join 6656 8 8 rows6656 rows6664) (@range_join 6672 8 8 rows6672 rows6680)) (@range_join 6688 16 16 (@range_join 6688 8 8 rows6688 rows6696) (@range_join 6704 8 8 rows6704 rows6712)))

theorem group6720 : rangeOk 6720 64 = true :=
  (@range_join 6720 32 32 (@range_join 6720 16 16 (@range_join 6720 8 8 rows6720 rows6728) (@range_join 6736 8 8 rows6736 rows6744)) (@range_join 6752 16 16 (@range_join 6752 8 8 rows6752 rows6760) (@range_join 6768 8 8 rows6768 rows6776)))

theorem group6784 : rangeOk 6784 64 = true :=
  (@range_join 6784 32 32 (@range_join 6784 16 16 (@range_join 6784 8 8 rows6784 rows6792) (@range_join 6800 8 8 rows6800 rows6808)) (@range_join 6816 16 16 (@range_join 6816 8 8 rows6816 rows6824) (@range_join 6832 8 8 rows6832 rows6840)))

theorem group6848 : rangeOk 6848 64 = true :=
  (@range_join 6848 32 32 (@range_join 6848 16 16 (@range_join 6848 8 8 rows6848 rows6856) (@range_join 6864 8 8 rows6864 rows6872)) (@range_join 6880 16 16 (@range_join 6880 8 8 rows6880 rows6888) (@range_join 6896 8 8 rows6896 rows6904)))

theorem group6912 : rangeOk 6912 64 = true :=
  (@range_join 6912 32 32 (@range_join 6912 16 16 (@range_join 6912 8 8 rows6912 rows6920) (@range_join 6928 8 8 rows6928 rows6936)) (@range_join 6944 16 16 (@range_join 6944 8 8 rows6944 rows6952) (@range_join 6960 8 8 rows6960 rows6968)))

theorem group6976 : rangeOk 6976 64 = true :=
  (@range_join 6976 32 32 (@range_join 6976 16 16 (@range_join 6976 8 8 rows6976 rows6984) (@range_join 6992 8 8 rows6992 rows7000)) (@range_join 7008 16 16 (@range_join 7008 8 8 rows7008 rows7016) (@range_join 7024 8 8 rows7024 rows7032)))

theorem group7040 : rangeOk 7040 14 = true :=
  (@range_join 7040 8 6 rows7040 rows7048)

theorem all_checks : rangeOk 0 7054 = true :=
  (@range_join 0 3520 3534 (@range_join 0 1728 1792 (@range_join 0 832 896 (@range_join 0 384 448 (@range_join 0 192 192 (@range_join 0 64 128 group0 (@range_join 64 64 64 group64 group128)) (@range_join 192 64 128 group192 (@range_join 256 64 64 group256 group320))) (@range_join 384 192 256 (@range_join 384 64 128 group384 (@range_join 448 64 64 group448 group512)) (@range_join 576 128 128 (@range_join 576 64 64 group576 group640) (@range_join 704 64 64 group704 group768)))) (@range_join 832 448 448 (@range_join 832 192 256 (@range_join 832 64 128 group832 (@range_join 896 64 64 group896 group960)) (@range_join 1024 128 128 (@range_join 1024 64 64 group1024 group1088) (@range_join 1152 64 64 group1152 group1216))) (@range_join 1280 192 256 (@range_join 1280 64 128 group1280 (@range_join 1344 64 64 group1344 group1408)) (@range_join 1472 128 128 (@range_join 1472 64 64 group1472 group1536) (@range_join 1600 64 64 group1600 group1664))))) (@range_join 1728 896 896 (@range_join 1728 448 448 (@range_join 1728 192 256 (@range_join 1728 64 128 group1728 (@range_join 1792 64 64 group1792 group1856)) (@range_join 1920 128 128 (@range_join 1920 64 64 group1920 group1984) (@range_join 2048 64 64 group2048 group2112))) (@range_join 2176 192 256 (@range_join 2176 64 128 group2176 (@range_join 2240 64 64 group2240 group2304)) (@range_join 2368 128 128 (@range_join 2368 64 64 group2368 group2432) (@range_join 2496 64 64 group2496 group2560)))) (@range_join 2624 448 448 (@range_join 2624 192 256 (@range_join 2624 64 128 group2624 (@range_join 2688 64 64 group2688 group2752)) (@range_join 2816 128 128 (@range_join 2816 64 64 group2816 group2880) (@range_join 2944 64 64 group2944 group3008))) (@range_join 3072 192 256 (@range_join 3072 64 128 group3072 (@range_join 3136 64 64 group3136 group3200)) (@range_join 3264 128 128 (@range_join 3264 64 64 group3264 group3328) (@range_join 3392 64 64 group3392 group3456)))))) (@range_join 3520 1792 1742 (@range_join 3520 896 896 (@range_join 3520 448 448 (@range_join 3520 192 256 (@range_join 3520 64 128 group3520 (@range_join 3584 64 64 group3584 group3648)) (@range_join 3712 128 128 (@range_join 3712 64 64 group3712 group3776) (@range_join 3840 64 64 group3840 group3904))) (@range_join 3968 192 256 (@range_join 3968 64 128 group3968 (@range_join 4032 64 64 group4032 group4096)) (@range_join 4160 128 128 (@range_join 4160 64 64 group4160 group4224) (@range_join 4288 64 64 group4288 group4352)))) (@range_join 4416 448 448 (@range_join 4416 192 256 (@range_join 4416 64 128 group4416 (@range_join 4480 64 64 group4480 group4544)) (@range_join 4608 128 128 (@range_join 4608 64 64 group4608 group4672) (@range_join 4736 64 64 group4736 group4800))) (@range_join 4864 192 256 (@range_join 4864 64 128 group4864 (@range_join 4928 64 64 group4928 group4992)) (@range_join 5056 128 128 (@range_join 5056 64 64 group5056 group5120) (@range_join 5184 64 64 group5184 group5248))))) (@range_join 5312 896 846 (@range_join 5312 448 448 (@range_join 5312 192 256 (@range_join 5312 64 128 group5312 (@range_join 5376 64 64 group5376 group5440)) (@range_join 5504 128 128 (@range_join 5504 64 64 group5504 group5568) (@range_join 5632 64 64 group5632 group5696))) (@range_join 5760 192 256 (@range_join 5760 64 128 group5760 (@range_join 5824 64 64 group5824 group5888)) (@range_join 5952 128 128 (@range_join 5952 64 64 group5952 group6016) (@range_join 6080 64 64 group6080 group6144)))) (@range_join 6208 448 398 (@range_join 6208 192 256 (@range_join 6208 64 128 group6208 (@range_join 6272 64 64 group6272 group6336)) (@range_join 6400 128 128 (@range_join 6400 64 64 group6400 group6464) (@range_join 6528 64 64 group6528 group6592))) (@range_join 6656 192 206 (@range_join 6656 64 128 group6656 (@range_join 6720 64 64 group6720 group6784)) (@range_join 6848 128 78 (@range_join 6848 64 64 group6848 group6912) (@range_join 6976 64 14 group6976 group7040)))))))

theorem root_check : fastAudit 42 (totals [79,157,313]) 3 = true := by
  refine blocks_sound table 7054 ?_ (by decide) (by decide)
  intro i hi
  exact rangeOk_get all_checks i (Nat.zero_le i) hi

end Unitary625Search

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=
  Unitary625Search.checked_step Unitary625Search.root_check
