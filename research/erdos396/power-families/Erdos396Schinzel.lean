import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic

namespace Erdos396Schinzel
open Polynomial Finset

/-- Counting roots suffices to find a point where both the factor and quotient survive. -/
theorem private_root {K : Type*} [Field K] (roots : Finset K) (f u : K[X])
    (hf : f ≠ 0) (hu : u ≠ 0) (hdeg : f.natDegree + u.natDegree < roots.card) :
    ∃ x ∈ roots, f.eval x ≠ 0 ∧ u.eval x ≠ 0 := by
  classical
  by_contra! h
  apply mul_ne_zero hf hu
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ roots
  · intro x hx
    rw [eval_mul]
    by_cases z : f.eval x = 0
    · simp [z]
    · simp [h x hx z]
  · simpa only [natDegree_mul hf hu] using hdeg

/-- A block of high fractional-part cuts pays the stated prime power. -/
theorem block_pays {p n b : ℕ} (hp : p.Prime)
    (h : ∀ j ∈ Ico 2 (b+2), p^j ≤ 2*(n%p^j)) : p^b ∣ n.centralBinom := by
  apply (hp.pow_dvd_iff_le_factorization n.centralBinom_ne_zero).mpr
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
    Nat.factorization_choose hp (show n≤n+n by omega) (Nat.lt_succ_self _)]
  have sub : Ico 2 (b+2) ⊆ (Ico 1 (Nat.log p (n+n)+1)).filter
      (fun j => p^j ≤ n%p^j+(n+n-n)%p^j) := by
    intro j hj
    have hc := h j hj
    have hsize : p^j ≤ n+n := by have := Nat.mod_le n (p^j); omega
    have lo := (mem_Ico.mp hj).1
    have hi := Nat.le_log_of_pow_le hp.one_lt hsize
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by simpa [two_mul] using hc⟩
  simpa using card_le_card sub

def value (f : ℤ[X]) (t : ℕ) : ℕ := (f.eval (t:ℤ)).toNat

/-- Only tuples whose members divide translates of one affine power are needed. -/
def PowerTuple {r : ℕ} (fs : Fin r → ℤ[X]) : Prop :=
  (∀ i, Irreducible ((fs i).map (Int.castRingHom ℚ)) ∧ 0 < (fs i).leadingCoeff) ∧
  (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ (p:ℤ) ∣ (fs i).eval (t:ℤ)) ∧
  ∃ A S D : ℕ, ∃ u : ℤ, 0 < A ∧ 0 < S ∧ 0 < D ∧
    ∀ i, ∃ c : ℤ, fs i ∣ C (A:ℤ)*(C u+C (S:ℤ)*X)^D-C c

def PrimeValuesOnPowers : Prop :=
  ∀ (r : ℕ) (fs : Fin r → ℤ[X]), PowerTuple fs →
    ∀ bound : ℕ, ∃ t ≥ bound, ∀ i, (value (fs i) t).Prime

/-- The explicit polynomial construction in Section 1–4 supplies these data on paper. -/
structure Family (L b V : ℕ) where
  r : ℕ
  fs : Fin r → ℤ[X]
  tuple : PowerTuple fs
  n : ℕ → ℕ
  fixed : ℕ
  start : ℕ
  grows : ∀ bound : ℕ, ∃ t₀, ∀ t ≥ t₀, bound ≤ n t
  congruent : ∀ t ≥ start, V ∣ n t + 1
  factor : ∀ t ≥ start, (n t).descFactorial L = fixed * ∏ i, value (fs i) t
  fixedPays : ∀ t ≥ start, fixed^b ∣ (n t).centralBinom
  coprime : ∀ t ≥ start, ∀ i, fixed.Coprime (value (fs i) t)
  distinct : ∀ t ≥ start, Function.Injective (fun i => value (fs i) t)
  cuts : ∀ t ≥ start, ∀ i, ∀ j ∈ Ico 2 (b+2),
    (value (fs i) t)^j ≤ 2*((n t)%(value (fs i) t)^j)

private theorem prod_dvd {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (a : ℕ)
    (co : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).Coprime (f j))
    (dv : ∀ i ∈ s, f i ∣ a) : ∏ i ∈ s, f i ∣ a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    apply (Nat.coprime_prod_right_iff.mpr (fun j hj => co i (mem_insert_self ..) j
      (mem_insert_of_mem hj) (fun he => hi (he ▸ hj)))).mul_dvd_of_dvd_of_dvd (dv i (mem_insert_self ..))
    exact ih (fun j hj k hk hne => co j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hne)
      fun j hj => dv j (mem_insert_of_mem hj)

/-- All moving primes and their overlaps with the fixed part, at a single actual parameter. -/
theorem specialize {L b V : ℕ} (F : Family L b V) {t : ℕ} (ht : F.start ≤ t)
    (hp : ∀ i, (value (F.fs i) t).Prime) : ((F.n t).descFactorial L)^b ∣ (F.n t).centralBinom := by
  rw [F.factor t ht,mul_pow,← Finset.prod_pow]
  apply (Nat.coprime_prod_right_iff.mpr (fun i _ => ((F.coprime t ht i).pow_left b).pow_right b)).mul_dvd_of_dvd_of_dvd
    (F.fixedPays t ht)
  apply prod_dvd
  · intro i _ j _ hn
    exact (((Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hn (F.distinct t ht h))).pow_left b).pow_right b
  · exact fun i _ => block_pays (hp i) (F.cuts t ht i)

/-- Conditional assembly. Neither mathematical input is declared as an axiom. -/
theorem unbounded_windows (primeValues : PrimeValuesOnPowers)
    (families : ∀ L b V : ℕ, 0 < L → 0 < b → 0 < V → Nonempty (Family L b V)) :
    ∀ L b V bound : ℕ, 0 < L → 0 < b → 0 < V →
      ∃ n ≥ bound, V ∣ n+1 ∧ (n.descFactorial L)^b ∣ n.centralBinom := by
  intro L b V bound hL hb hV
  obtain ⟨F⟩ := families L b V hL hb hV
  obtain ⟨t₀,h₀⟩ := F.grows bound
  obtain ⟨t,ht,hs⟩ := primeValues F.r F.fs F.tuple (max F.start t₀)
  obtain ⟨ha,hd⟩ := max_le_iff.mp ht
  exact ⟨F.n t,h₀ t hd,F.congruent t ha,specialize F ha hs⟩

#print axioms private_root
#print axioms block_pays
#print axioms specialize
#print axioms unbounded_windows

theorem eighteen (primeValues : PrimeValuesOnPowers) (F : Family 18 1 1) (bound : ℕ) :
    ∃ n ≥ bound, n.descFactorial 18 ∣ n.centralBinom := by
  obtain ⟨t₀,h₀⟩ := F.grows bound
  obtain ⟨t,ht,hp⟩ := primeValues F.r F.fs F.tuple (max F.start t₀)
  obtain ⟨ha,hd⟩ := max_le_iff.mp ht
  exact ⟨F.n t,h₀ t hd,by simpa using specialize F ha hp⟩

#print axioms eighteen

/-- The universal prime-values input already contains the prime-tuples conjecture
for admissible lists of monic integer translates. -/
theorem monic_shifts (primeValues : PrimeValuesOnPowers) {r : ℕ}
    (offset : Fin r → ℕ)
    (locally : ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬p ∣ t + offset i)
    (bound : ℕ) : ∃ t ≥ bound, ∀ i, (t + offset i).Prime := by
  let fs : Fin r → ℤ[X] := fun i => X + C (offset i : ℤ)
  have hf : PowerTuple fs := by
    refine ⟨?_,?_,1,1,1,0,by decide,by decide,by decide,?_⟩
    · intro i
      constructor
      · simpa [fs,sub_eq_add_neg] using
          (Polynomial.irreducible_X_sub_C (-(offset i : ℚ)))
      · change 0 < (X + C (offset i : ℤ)).leadingCoeff
        rw [leadingCoeff_X_add_C]
        decide
    · intro p hp
      obtain ⟨t,ht⟩ := locally p hp
      refine ⟨t,fun i hd => ht i ?_⟩
      exact_mod_cast (by simpa [fs] using hd : (p:ℤ) ∣ (t:ℤ)+(offset i:ℤ))
    · intro i
      exact ⟨-(offset i : ℤ),by simp [fs,sub_eq_add_neg]⟩
  obtain ⟨t,ht,hp⟩ := primeValues r fs hf bound
  refine ⟨t,ht,fun i => ?_⟩
  have h := hp i
  simp only [value,fs,eval_add,eval_X,eval_C] at h
  rwa [← Nat.cast_add,Int.toNat_natCast] at h

theorem twin_primes_of_prime_values (primeValues : PrimeValuesOnPowers) (bound : ℕ) :
    ∃ t ≥ bound, t.Prime ∧ (t+2).Prime := by
  let offset : Fin 2 → ℕ := fun i => 2*i.val
  have locally : ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬p ∣ t + offset i := by
    intro p hp
    by_cases he : p=2
    · subst p
      exact ⟨1,by intro i; fin_cases i <;> decide⟩
    · have htwo : ¬p ∣ 2 := fun h => he ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      refine ⟨2,?_⟩
      intro i
      fin_cases i
      · exact htwo
      · exact fun h => (hp.dvd_mul.mp (show p ∣ 2*2 from h)).elim htwo htwo
  obtain ⟨t,ht,h⟩ := monic_shifts primeValues offset locally bound
  exact ⟨t,ht,by simpa [offset] using h 0,by simpa [offset] using h 1⟩

#print axioms monic_shifts
#print axioms twin_primes_of_prime_values

/-- On a rough value with more than one prime base, the exact power of each
prime leaves a distinct large prime in the same value. -/
theorem distinct_companion {g p y : ℕ} (hg : 0 < g) (hp : p.Prime) (hpg : p ∣ g)
    (hn : ¬IsPrimePow g) (rough : ∀ q, q.Prime → q ∣ g → y < q) :
    ∃ q, q.Prime ∧ q ≠ p ∧ y < q ∧ q * p^(g.factorization p) ∣ g ∧
      y * p^(g.factorization p) < g := by
  have ex : ∃ q, q.Prime ∧ q ∣ g ∧ q ≠ p := by
    by_contra! h
    exact hn (isPrimePow_iff_unique_prime_dvd.mpr
      ⟨p,⟨hp,hpg⟩,fun q hq => h q hq.1 hq.2⟩)
  obtain ⟨q,hq,hd,hne⟩ := ex
  have hc := (Nat.coprime_primes hq hp).mpr hne
  have hpow : p^(g.factorization p) ∣ g :=
    (hp.pow_dvd_iff_le_factorization hg.ne').mpr le_rfl
  have hx := (hc.pow_right (g.factorization p)).mul_dvd_of_dvd_of_dvd hd hpow
  exact ⟨q,hq,hne,rough q hq hd,hx,
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (rough q hq hd) (pow_pos hp.pos _))
      (Nat.le_of_dvd hg hx)⟩

#print axioms distinct_companion
end Erdos396Schinzel
