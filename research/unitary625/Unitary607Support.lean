import Unitary607Primes
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Repeated prime divisors forced by the 607 branch of Erdős 1052. -/
namespace Unitary607Support

open Unitary607Primes

def Balance (n : ℕ) : Prop :=
  (∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n ∧ 0 < n

def core : Finset ℕ :=
  {65537, 4365089, 58689313, 38899171806337, 731762088686190817,
    7941317009635833532183463618657}

private lemma component {n p d : ℕ} (hn : Balance n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  apply hd.dvd_of_dvd_mul_left
  rw [← hn.1]
  apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩))
  simpa only [Nat.add_comm 1] using h

private lemma collide {n p q d : ℕ} (hn : Balance n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p ≠ q)
    (hd : d.Coprime 2) (h1 : d ∣ 1+p^n.factorization p)
    (h2 : d ∣ 1+q^n.factorization q) : d^2 ∣ n := by
  apply (hd.pow_left 2).dvd_of_dvd_mul_left
  rw [← hn.1, ← Finset.mul_prod_erase _ _ hp,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hpq,hq⟩), ← mul_assoc, pow_two]
  exact (mul_dvd_mul h1 h2).mul_right _

private lemma seed {n : ℕ} (hn : Balance n) (hF : 65537^2 ∣ n)
    (he : n.factorization 65537 % 32 = 16) {d : ℕ} (hd : d.Coprime 2)
    (hf : d ∣ 65537^16+1) : d ∣ n := by
  have hpn := (dvd_pow_self 65537 (by decide : 2 ≠ 0)).trans hF
  apply component hn (by norm_num : Nat.Prime 65537) hpn hd
  let k := n.factorization 65537 / 32
  have e : n.factorization 65537 = 16*(2*k+1) := by dsimp [k]; omega
  have hodd : Odd (2*k+1) := ⟨k,rfl⟩
  apply hf.trans
  rw [e, pow_mul]
  simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (65537^16) 1

def weight (k z : ℕ) : ℚ := ((z : ℚ)+1)/((z : ℚ)-2-k)

theorem forced_core {n : ℕ} {S : Finset ℕ} (hn : Balance n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hpoint : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hW : ∏ z ∈ S, weight S.card z ≤ 2101/2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h23 : ¬ 23 ∣ n) (h131 : ¬ 131 ∣ n)
    (hF : 65537^2 ∣ n) (he : n.factorization 65537 % 32 = 16) (h4365 : 4365089 ∈ S) :
    core ⊆ S := by
  have not_sq (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hlt : q < 128) : ¬ q^2 ∣ n := by
    intro sq
    exact (Nat.not_le_of_gt hlt) (hpoint q ((hs q).mpr ⟨hq,h2,sq⟩)).1
  have simple {p : ℕ} (hp : p.Prime) (hd : p ∣ n) (h2 : p ≠ 2)
      (hx : p ∉ S) : n.factorization p = 1 := by
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' hd
    have hn2 : ¬ 2 ≤ n.factorization p := fun h =>
      hx ((hs p).mpr ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have e5 := simple Nat.prime_five h5 (by decide) (fun h => by have := (hpoint 5 h).1; omega)
  have e19 := simple (by decide : Nat.Prime 19) h19 (by decide)
    (fun h => by have := (hpoint 19 h).1; omega)
  have f0 : 65537 ∈ S := (hs _).mpr ⟨by norm_num,by decide,hF⟩
  have n1 : 58689313 ∣ n := seed hn hF he (by decide) (by decide)
  have n2 : 38899171806337 ∣ n := seed hn hF he (by decide) (by decide)
  have n3 : 731762088686190817 ∣ n := seed hn hF he (by decide) (by decide)
  have n4 : 7941317009635833532183463618657 ∣ n := seed hn hF he (by decide) (by decide)
  have f2 : 38899171806337 ∈ S := by
    by_contra h
    have e := simple prime_38899171806337 n2 (by decide) h
    exact h23 (component hn prime_38899171806337 n2 (by decide) (by rw [e]; decide))
  have f3 : 731762088686190817 ∈ S := by
    by_contra h
    have e := simple prime_731762088686190817 n3 (by decide) h
    exact h131 (component hn prime_731762088686190817 n3 (by decide) (by rw [e]; decide))
  have f4 : 7941317009635833532183463618657 ∈ S := by
    by_contra h
    have e := simple prime_7941317009635833532183463618657 n4 (by decide) h
    apply not_sq 3 Nat.prime_three (by decide) (by decide)
    exact collide hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_five,h5,hn.2.ne'⟩)
      (Nat.mem_primeFactors.mpr ⟨prime_7941317009635833532183463618657,n4,hn.2.ne'⟩)
      (by decide) (by decide) (by rw [e5]; decide) (by rw [e]; decide)
  have f1 : 58689313 ∈ S := by
    by_contra h
    have e := simple prime_58689313 n1 (by decide) h
    have d : 4339 ∣ n := component hn prime_58689313 n1 (by decide) (by rw [e]; decide)
    have f : 4339 ∈ S := by
      by_contra h4339
      have e4339 := simple (by norm_num : Nat.Prime 4339) d (by decide) h4339
      apply not_sq 5 Nat.prime_five (by decide) (by decide)
      exact collide hn (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),h19,hn.2.ne'⟩)
        (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 4339),d,hn.2.ne'⟩)
        (by decide) (by decide) (by rw [e19]; decide) (by rw [e4339]; decide)
    let T : Finset ℕ := {4339,65537,4365089,38899171806337,731762088686190817,
      7941317009635833532183463618657}
    have sub : T ⊆ S := by
      simp only [T, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨f,f0,h4365,f2,f3,f4⟩
    have count := Finset.card_le_card sub
    have six : 6 ≤ S.card := by simpa only [show T.card = 6 by decide] using count
    have pos (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ)-2-S.card := by
      have hz' : (S.card : ℚ)+3 ≤ z := by exact_mod_cast (hpoint z hz).2
      linarith
    have low (z : ℕ) (hz : z ∈ S) : 1 ≤ weight S.card z := by
      rw [weight, le_div_iff₀ (pos z hz)]
      have : 0 ≤ (S.card : ℚ) := Nat.cast_nonneg _
      linarith
    have ss : ({4339} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr f
    have mono := Finset.prod_le_prod_of_subset_of_one_le (f := weight S.card) ss
      (fun z hz => zero_le_one.trans (low z (ss hz)))
      (fun z hz _ => low z hz)
    have bound : weight S.card 4339 ≤ 2101/2097 := by simpa using mono.trans hW
    rw [weight, div_le_iff₀ (pos 4339 f)] at bound
    have six' : (6 : ℚ) ≤ S.card := by exact_mod_cast six
    norm_num at bound
    linarith
  simp only [core, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨f0,h4365,f1,f2,f3,f4⟩

theorem another {S : Finset ℕ} (hc : core ⊆ S)
    (hY : (5001/5000 : ℚ) < ∏ z ∈ S, (1+5/(z : ℚ))) :
    (∃ z ∈ S, z ∉ core) ∧ 7 ≤ S.card := by
  classical
  have hi : core ≠ S := by
    rintro rfl
    have h : (∏ z ∈ core, (1+5/(z : ℚ))) ≤ (5001/5000 : ℚ) := by
      norm_num [core, Finset.prod_insert]
    exact (not_lt_of_ge h) hY
  have inc : core ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hc,hi⟩
  obtain ⟨z,hz,hout⟩ := Finset.exists_of_ssubset inc
  refine ⟨⟨z,hz,hout⟩,?_⟩
  have cnt := Finset.card_lt_card inc
  have six : core.card = 6 := by decide
  omega

end Unitary607Support
