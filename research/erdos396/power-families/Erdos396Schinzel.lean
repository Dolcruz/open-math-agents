import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.GCD.BigOperators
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
end Erdos396Schinzel
