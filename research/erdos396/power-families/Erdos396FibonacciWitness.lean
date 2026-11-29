import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-! Lucas primality certificates and a Kummer divisibility certificate for seven Fibonacci trace rows. -/

namespace Erdos396FibonacciWitness

private def residue (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | d+1, e =>
    let h := residue m a d (e/2)
    (h*h*(if e%2 = 1 then a else 1)) % m

private theorem residue_spec (m a d e : ℕ) (small : e < 2^d) :
    (a : ZMod m)^e = ((residue m a d e : ℕ) : ZMod m) := by
  induction d generalizing e with
  | zero =>
    have : e = 0 := by simpa using small
    subst e
    simp [residue]
  | succ d ih =>
    have half : e/2 < 2^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using small)
    have split : e/2*2+e%2=e := by omega
    calc
      (a : ZMod m)^e = ((a : ZMod m)^(e/2))^2 * (a : ZMod m)^(e%2) := by
        rw [← pow_mul, ← pow_add, split]
      _ = ((residue m a (d+1) e : ℕ) : ZMod m) := by
        rw [ih _ half]
        rcases (show e%2=0 ∨ e%2=1 by omega) with h | h <;> simp [h,residue,pow_two]

private def checks {p : ℕ} (g : ZMod p) : List ℕ → Prop
  | [] => True
  | q :: tail => (q.Prime ∧ g^((p-1)/q) ≠ 1) ∧ checks g tail

private theorem all_divisors {p q : ℕ} {g : ZMod p} (hq : q.Prime) (f : List ℕ)
    (ok : checks g f) (hd : q ∣ f.prod) : g^((p-1)/q) ≠ 1 := by
  induction f with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons a l ih =>
    rcases hq.dvd_mul.mp hd with ha | hl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq ok.1.1).mp ha
      exact ok.1.2
    · exact ih ok.2 hl

private theorem certificate (p a : ℕ) (f : List ℕ) (prod : f.prod = p-1)
    (unit : (a : ZMod p)^(p-1)=1) (ok : checks (a : ZMod p) f) : p.Prime :=
  lucas_primality p a unit (fun _ hq hd => all_divisors hq f ok (prod ▸ hd))


private def primeList : List ℕ → Prop
  | [] => True
  | q :: qs => q.Prime ∧ primeList qs

private def residueTests (p a d : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => decide (((residue p a d ((p-1)/q) : ℕ) : ZMod p) ≠ 1) && residueTests p a d qs

private theorem certified (p a d : ℕ) (qs : List ℕ) (size : p-1 < 2^d)
    (fact : qs.prod = p-1) (ps : primeList qs)
    (unit : ((residue p a d (p-1) : ℕ) : ZMod p) = 1)
    (tests : residueTests p a d qs = true) : p.Prime := by
  apply certificate p a qs fact
  · rwa [residue_spec _ _ _ _ size]
  · clear fact
    induction qs with
    | nil => trivial
    | cons q tail ih =>
      have bound := (Nat.div_le_self (p-1) q).trans_lt size
      have t := Bool.and_eq_true_iff.mp tests
      exact ⟨⟨ps.1, (by rw [residue_spec p a d _ bound]; exact of_decide_eq_true t.1)⟩, ih ps.2 t.2⟩

private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_13 : Nat.Prime 13 := by norm_num

private theorem prime_17 : Nat.Prime 17 :=
  certified 17 3 5 [2, 2, 2, 2] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_19 : Nat.Prime 19 :=
  certified 19 2 5 [2, 3, 3] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_23 : Nat.Prime 23 :=
  certified 23 5 5 [2, 11] (by decide) (by decide)
    ⟨prime_2, ⟨prime_11, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_29 : Nat.Prime 29 :=
  certified 29 2 5 [2, 2, 7] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_7, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_31 : Nat.Prime 31 :=
  certified 31 3 5 [2, 3, 5] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_37 : Nat.Prime 37 :=
  certified 37 2 6 [2, 2, 3, 3] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_41 : Nat.Prime 41 :=
  certified 41 6 6 [2, 2, 2, 5] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_43 : Nat.Prime 43 :=
  certified 43 3 6 [2, 3, 7] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_47 : Nat.Prime 47 :=
  certified 47 5 6 [2, 23] (by decide) (by decide)
    ⟨prime_2, ⟨prime_23, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_53 : Nat.Prime 53 :=
  certified 53 2 6 [2, 2, 13] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_13, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_59 : Nat.Prime 59 :=
  certified 59 2 6 [2, 29] (by decide) (by decide)
    ⟨prime_2, ⟨prime_29, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_61 : Nat.Prime 61 :=
  certified 61 2 6 [2, 2, 3, 5] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_67 : Nat.Prime 67 :=
  certified 67 2 7 [2, 3, 11] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_11, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_71 : Nat.Prime 71 :=
  certified 71 7 7 [2, 5, 7] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_7, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_73 : Nat.Prime 73 :=
  certified 73 5 7 [2, 2, 2, 3, 3] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_79 : Nat.Prime 79 :=
  certified 79 3 7 [2, 3, 13] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_13, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_83 : Nat.Prime 83 :=
  certified 83 2 7 [2, 41] (by decide) (by decide)
    ⟨prime_2, ⟨prime_41, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_89 : Nat.Prime 89 :=
  certified 89 3 7 [2, 2, 2, 11] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_11, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_97 : Nat.Prime 97 :=
  certified 97 5 7 [2, 2, 2, 2, 2, 3] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_101 : Nat.Prime 101 :=
  certified 101 2 7 [2, 2, 5, 5] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_5, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_103 : Nat.Prime 103 :=
  certified 103 5 7 [2, 3, 17] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_17, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_107 : Nat.Prime 107 :=
  certified 107 2 7 [2, 53] (by decide) (by decide)
    ⟨prime_2, ⟨prime_53, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_109 : Nat.Prime 109 :=
  certified 109 6 7 [2, 2, 3, 3, 3] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_113 : Nat.Prime 113 :=
  certified 113 3 7 [2, 2, 2, 2, 7] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_7, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_127 : Nat.Prime 127 :=
  certified 127 3 7 [2, 3, 3, 7] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_7, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_131 : Nat.Prime 131 :=
  certified 131 2 8 [2, 5, 13] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_13, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_137 : Nat.Prime 137 :=
  certified 137 3 8 [2, 2, 2, 17] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_17, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_139 : Nat.Prime 139 :=
  certified 139 2 8 [2, 3, 23] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_23, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_149 : Nat.Prime 149 :=
  certified 149 2 8 [2, 2, 37] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_37, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_151 : Nat.Prime 151 :=
  certified 151 6 8 [2, 3, 5, 5] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_5, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_157 : Nat.Prime 157 :=
  certified 157 5 8 [2, 2, 3, 13] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_13, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_163 : Nat.Prime 163 :=
  certified 163 2 8 [2, 3, 3, 3, 3] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_167 : Nat.Prime 167 :=
  certified 167 5 8 [2, 83] (by decide) (by decide)
    ⟨prime_2, ⟨prime_83, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_173 : Nat.Prime 173 :=
  certified 173 2 8 [2, 2, 43] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_43, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_179 : Nat.Prime 179 :=
  certified 179 2 8 [2, 89] (by decide) (by decide)
    ⟨prime_2, ⟨prime_89, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_181 : Nat.Prime 181 :=
  certified 181 2 8 [2, 2, 3, 3, 5] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_191 : Nat.Prime 191 :=
  certified 191 19 8 [2, 5, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_19, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_193 : Nat.Prime 193 :=
  certified 193 5 8 [2, 2, 2, 2, 2, 2, 3] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_197 : Nat.Prime 197 :=
  certified 197 2 8 [2, 2, 7, 7] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_7, ⟨prime_7, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_199 : Nat.Prime 199 :=
  certified 199 3 8 [2, 3, 3, 11] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_11, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_211 : Nat.Prime 211 :=
  certified 211 2 8 [2, 3, 5, 7] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_223 : Nat.Prime 223 :=
  certified 223 3 8 [2, 3, 37] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_37, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_227 : Nat.Prime 227 :=
  certified 227 2 8 [2, 113] (by decide) (by decide)
    ⟨prime_2, ⟨prime_113, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_229 : Nat.Prime 229 :=
  certified 229 6 8 [2, 2, 3, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_19, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_233 : Nat.Prime 233 :=
  certified 233 3 8 [2, 2, 2, 29] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_29, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_251 : Nat.Prime 251 :=
  certified 251 6 8 [2, 5, 5, 5] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_5, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_257 : Nat.Prime 257 :=
  certified 257 3 9 [2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_263 : Nat.Prime 263 :=
  certified 263 5 9 [2, 131] (by decide) (by decide)
    ⟨prime_2, ⟨prime_131, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_271 : Nat.Prime 271 :=
  certified 271 6 9 [2, 3, 3, 3, 5] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_277 : Nat.Prime 277 :=
  certified 277 5 9 [2, 2, 3, 23] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_23, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_281 : Nat.Prime 281 :=
  certified 281 3 9 [2, 2, 2, 5, 7] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_7, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_283 : Nat.Prime 283 :=
  certified 283 3 9 [2, 3, 47] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_47, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_311 : Nat.Prime 311 :=
  certified 311 17 9 [2, 5, 31] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_31, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_313 : Nat.Prime 313 :=
  certified 313 10 9 [2, 2, 2, 3, 13] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_13, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_317 : Nat.Prime 317 :=
  certified 317 2 9 [2, 2, 79] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_79, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_331 : Nat.Prime 331 :=
  certified 331 3 9 [2, 3, 5, 11] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_11, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_347 : Nat.Prime 347 :=
  certified 347 2 9 [2, 173] (by decide) (by decide)
    ⟨prime_2, ⟨prime_173, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_349 : Nat.Prime 349 :=
  certified 349 2 9 [2, 2, 3, 29] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_29, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_367 : Nat.Prime 367 :=
  certified 367 6 9 [2, 3, 61] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_61, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_373 : Nat.Prime 373 :=
  certified 373 2 9 [2, 2, 3, 31] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_31, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_383 : Nat.Prime 383 :=
  certified 383 5 9 [2, 191] (by decide) (by decide)
    ⟨prime_2, ⟨prime_191, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_389 : Nat.Prime 389 :=
  certified 389 2 9 [2, 2, 97] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_97, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_397 : Nat.Prime 397 :=
  certified 397 5 9 [2, 2, 3, 3, 11] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_11, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_419 : Nat.Prime 419 :=
  certified 419 2 9 [2, 11, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_11, ⟨prime_19, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_421 : Nat.Prime 421 :=
  certified 421 2 9 [2, 2, 3, 5, 7] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_433 : Nat.Prime 433 :=
  certified 433 5 9 [2, 2, 2, 2, 3, 3, 3] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_439 : Nat.Prime 439 :=
  certified 439 15 9 [2, 3, 73] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_73, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_443 : Nat.Prime 443 :=
  certified 443 2 9 [2, 13, 17] (by decide) (by decide)
    ⟨prime_2, ⟨prime_13, ⟨prime_17, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_449 : Nat.Prime 449 :=
  certified 449 3 9 [2, 2, 2, 2, 2, 2, 7] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_7, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_457 : Nat.Prime 457 :=
  certified 457 13 9 [2, 2, 2, 3, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_19, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_461 : Nat.Prime 461 :=
  certified 461 2 9 [2, 2, 5, 23] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_23, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_463 : Nat.Prime 463 :=
  certified 463 3 9 [2, 3, 7, 11] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_11, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_467 : Nat.Prime 467 :=
  certified 467 2 9 [2, 233] (by decide) (by decide)
    ⟨prime_2, ⟨prime_233, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_487 : Nat.Prime 487 :=
  certified 487 3 9 [2, 3, 3, 3, 3, 3] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_503 : Nat.Prime 503 :=
  certified 503 5 9 [2, 251] (by decide) (by decide)
    ⟨prime_2, ⟨prime_251, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_509 : Nat.Prime 509 :=
  certified 509 2 9 [2, 2, 127] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_127, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_523 : Nat.Prime 523 :=
  certified 523 2 10 [2, 3, 3, 29] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_29, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_547 : Nat.Prime 547 :=
  certified 547 2 10 [2, 3, 7, 13] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_13, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_557 : Nat.Prime 557 :=
  certified 557 2 10 [2, 2, 139] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_139, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_569 : Nat.Prime 569 :=
  certified 569 3 10 [2, 2, 2, 71] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_71, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_571 : Nat.Prime 571 :=
  certified 571 3 10 [2, 3, 5, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_19, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_577 : Nat.Prime 577 :=
  certified 577 5 10 [2, 2, 2, 2, 2, 2, 3, 3] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_593 : Nat.Prime 593 :=
  certified 593 3 10 [2, 2, 2, 2, 37] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_37, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_599 : Nat.Prime 599 :=
  certified 599 7 10 [2, 13, 23] (by decide) (by decide)
    ⟨prime_2, ⟨prime_13, ⟨prime_23, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_607 : Nat.Prime 607 :=
  certified 607 3 10 [2, 3, 101] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_101, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_619 : Nat.Prime 619 :=
  certified 619 2 10 [2, 3, 103] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_103, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_631 : Nat.Prime 631 :=
  certified 631 3 10 [2, 3, 3, 5, 7] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_7, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_641 : Nat.Prime 641 :=
  certified 641 3 10 [2, 2, 2, 2, 2, 2, 2, 5] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_647 : Nat.Prime 647 :=
  certified 647 5 10 [2, 17, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_17, ⟨prime_19, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_659 : Nat.Prime 659 :=
  certified 659 2 10 [2, 7, 47] (by decide) (by decide)
    ⟨prime_2, ⟨prime_7, ⟨prime_47, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_691 : Nat.Prime 691 :=
  certified 691 3 10 [2, 3, 5, 23] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_23, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_701 : Nat.Prime 701 :=
  certified 701 2 10 [2, 2, 5, 5, 7] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_7, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_709 : Nat.Prime 709 :=
  certified 709 2 10 [2, 2, 3, 59] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_59, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_733 : Nat.Prime 733 :=
  certified 733 6 10 [2, 2, 3, 61] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_61, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_757 : Nat.Prime 757 :=
  certified 757 2 10 [2, 2, 3, 3, 3, 7] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_7, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_761 : Nat.Prime 761 :=
  certified 761 6 10 [2, 2, 2, 5, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_19, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_797 : Nat.Prime 797 :=
  certified 797 2 10 [2, 2, 199] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_199, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_823 : Nat.Prime 823 :=
  certified 823 3 10 [2, 3, 137] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_137, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_829 : Nat.Prime 829 :=
  certified 829 2 10 [2, 2, 3, 3, 23] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_23, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_907 : Nat.Prime 907 :=
  certified 907 2 10 [2, 3, 151] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_151, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_911 : Nat.Prime 911 :=
  certified 911 17 10 [2, 5, 7, 13] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_7, ⟨prime_13, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_941 : Nat.Prime 941 :=
  certified 941 2 10 [2, 2, 5, 47] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_47, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_953 : Nat.Prime 953 :=
  certified 953 3 10 [2, 2, 2, 7, 17] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_7, ⟨prime_17, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_977 : Nat.Prime 977 :=
  certified 977 3 10 [2, 2, 2, 2, 61] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_61, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1013 : Nat.Prime 1013 :=
  certified 1013 3 10 [2, 2, 11, 23] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_11, ⟨prime_23, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1019 : Nat.Prime 1019 :=
  certified 1019 2 10 [2, 509] (by decide) (by decide)
    ⟨prime_2, ⟨prime_509, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1031 : Nat.Prime 1031 :=
  certified 1031 14 11 [2, 5, 103] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_103, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1049 : Nat.Prime 1049 :=
  certified 1049 3 11 [2, 2, 2, 131] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_131, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1087 : Nat.Prime 1087 :=
  certified 1087 3 11 [2, 3, 181] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_181, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1091 : Nat.Prime 1091 :=
  certified 1091 2 11 [2, 5, 109] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_109, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1109 : Nat.Prime 1109 :=
  certified 1109 2 11 [2, 2, 277] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_277, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1123 : Nat.Prime 1123 :=
  certified 1123 2 11 [2, 3, 11, 17] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_11, ⟨prime_17, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1223 : Nat.Prime 1223 :=
  certified 1223 5 11 [2, 13, 47] (by decide) (by decide)
    ⟨prime_2, ⟨prime_13, ⟨prime_47, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1277 : Nat.Prime 1277 :=
  certified 1277 2 11 [2, 2, 11, 29] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_11, ⟨prime_29, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1279 : Nat.Prime 1279 :=
  certified 1279 3 11 [2, 3, 3, 71] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_71, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1289 : Nat.Prime 1289 :=
  certified 1289 6 11 [2, 2, 2, 7, 23] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_7, ⟨prime_23, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1297 : Nat.Prime 1297 :=
  certified 1297 10 11 [2, 2, 2, 2, 3, 3, 3, 3] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1301 : Nat.Prime 1301 :=
  certified 1301 2 11 [2, 2, 5, 5, 13] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_13, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1319 : Nat.Prime 1319 :=
  certified 1319 13 11 [2, 659] (by decide) (by decide)
    ⟨prime_2, ⟨prime_659, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1321 : Nat.Prime 1321 :=
  certified 1321 13 11 [2, 2, 2, 3, 5, 11] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_11, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1327 : Nat.Prime 1327 :=
  certified 1327 3 11 [2, 3, 13, 17] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_13, ⟨prime_17, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1373 : Nat.Prime 1373 :=
  certified 1373 2 11 [2, 2, 7, 7, 7] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_7, ⟨prime_7, ⟨prime_7, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1429 : Nat.Prime 1429 :=
  certified 1429 6 11 [2, 2, 3, 7, 17] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_17, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1481 : Nat.Prime 1481 :=
  certified 1481 3 11 [2, 2, 2, 5, 37] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_37, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1483 : Nat.Prime 1483 :=
  certified 1483 2 11 [2, 3, 13, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_13, ⟨prime_19, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1543 : Nat.Prime 1543 :=
  certified 1543 5 11 [2, 3, 257] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_257, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1567 : Nat.Prime 1567 :=
  certified 1567 3 11 [2, 3, 3, 3, 29] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_29, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1571 : Nat.Prime 1571 :=
  certified 1571 2 11 [2, 5, 157] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_157, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1607 : Nat.Prime 1607 :=
  certified 1607 5 11 [2, 11, 73] (by decide) (by decide)
    ⟨prime_2, ⟨prime_11, ⟨prime_73, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1613 : Nat.Prime 1613 :=
  certified 1613 3 11 [2, 2, 13, 31] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_13, ⟨prime_31, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1621 : Nat.Prime 1621 :=
  certified 1621 2 11 [2, 2, 3, 3, 3, 3, 5] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1663 : Nat.Prime 1663 :=
  certified 1663 3 11 [2, 3, 277] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_277, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1693 : Nat.Prime 1693 :=
  certified 1693 2 11 [2, 2, 3, 3, 47] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_47, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1733 : Nat.Prime 1733 :=
  certified 1733 2 11 [2, 2, 433] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_433, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1753 : Nat.Prime 1753 :=
  certified 1753 7 11 [2, 2, 2, 3, 73] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_73, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1789 : Nat.Prime 1789 :=
  certified 1789 6 11 [2, 2, 3, 149] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_149, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1811 : Nat.Prime 1811 :=
  certified 1811 6 11 [2, 5, 181] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_181, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1879 : Nat.Prime 1879 :=
  certified 1879 6 11 [2, 3, 313] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_313, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1901 : Nat.Prime 1901 :=
  certified 1901 2 11 [2, 2, 5, 5, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_19, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1907 : Nat.Prime 1907 :=
  certified 1907 2 11 [2, 953] (by decide) (by decide)
    ⟨prime_2, ⟨prime_953, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1949 : Nat.Prime 1949 :=
  certified 1949 2 11 [2, 2, 487] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_487, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1979 : Nat.Prime 1979 :=
  certified 1979 2 11 [2, 23, 43] (by decide) (by decide)
    ⟨prime_2, ⟨prime_23, ⟨prime_43, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1999 : Nat.Prime 1999 :=
  certified 1999 3 11 [2, 3, 3, 3, 37] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_37, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2017 : Nat.Prime 2017 :=
  certified 2017 5 11 [2, 2, 2, 2, 2, 3, 3, 7] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_7, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2039 : Nat.Prime 2039 :=
  certified 2039 7 11 [2, 1019] (by decide) (by decide)
    ⟨prime_2, ⟨prime_1019, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2063 : Nat.Prime 2063 :=
  certified 2063 5 12 [2, 1031] (by decide) (by decide)
    ⟨prime_2, ⟨prime_1031, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2081 : Nat.Prime 2081 :=
  certified 2081 3 12 [2, 2, 2, 2, 2, 5, 13] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_13, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2111 : Nat.Prime 2111 :=
  certified 2111 7 12 [2, 5, 211] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_211, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2129 : Nat.Prime 2129 :=
  certified 2129 3 12 [2, 2, 2, 2, 7, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_7, ⟨prime_19, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2161 : Nat.Prime 2161 :=
  certified 2161 23 12 [2, 2, 2, 2, 3, 3, 3, 5] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2221 : Nat.Prime 2221 :=
  certified 2221 2 12 [2, 2, 3, 5, 37] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_37, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2281 : Nat.Prime 2281 :=
  certified 2281 7 12 [2, 2, 2, 3, 5, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_19, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2417 : Nat.Prime 2417 :=
  certified 2417 3 12 [2, 2, 2, 2, 151] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_151, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2539 : Nat.Prime 2539 :=
  certified 2539 2 12 [2, 3, 3, 3, 47] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_47, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2609 : Nat.Prime 2609 :=
  certified 2609 3 12 [2, 2, 2, 2, 163] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_163, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2659 : Nat.Prime 2659 :=
  certified 2659 2 12 [2, 3, 443] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_443, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2711 : Nat.Prime 2711 :=
  certified 2711 7 12 [2, 5, 271] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_271, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2767 : Nat.Prime 2767 :=
  certified 2767 3 12 [2, 3, 461] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_461, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2789 : Nat.Prime 2789 :=
  certified 2789 2 12 [2, 2, 17, 41] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_17, ⟨prime_41, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2801 : Nat.Prime 2801 :=
  certified 2801 3 12 [2, 2, 2, 2, 5, 5, 7] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_7, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2857 : Nat.Prime 2857 :=
  certified 2857 11 12 [2, 2, 2, 3, 7, 17] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_17, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2861 : Nat.Prime 2861 :=
  certified 2861 2 12 [2, 2, 5, 11, 13] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_11, ⟨prime_13, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2917 : Nat.Prime 2917 :=
  certified 2917 5 12 [2, 2, 3, 3, 3, 3, 3, 3] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2963 : Nat.Prime 2963 :=
  certified 2963 2 12 [2, 1481] (by decide) (by decide)
    ⟨prime_2, ⟨prime_1481, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3163 : Nat.Prime 3163 :=
  certified 3163 3 12 [2, 3, 17, 31] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_17, ⟨prime_31, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3257 : Nat.Prime 3257 :=
  certified 3257 3 12 [2, 2, 2, 11, 37] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_11, ⟨prime_37, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3319 : Nat.Prime 3319 :=
  certified 3319 6 12 [2, 3, 7, 79] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_79, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3391 : Nat.Prime 3391 :=
  certified 3391 3 12 [2, 3, 5, 113] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_113, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3457 : Nat.Prime 3457 :=
  certified 3457 7 12 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3467 : Nat.Prime 3467 :=
  certified 3467 2 12 [2, 1733] (by decide) (by decide)
    ⟨prime_2, ⟨prime_1733, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3559 : Nat.Prime 3559 :=
  certified 3559 3 12 [2, 3, 593] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_593, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4127 : Nat.Prime 4127 :=
  certified 4127 5 13 [2, 2063] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2063, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4217 : Nat.Prime 4217 :=
  certified 4217 3 13 [2, 2, 2, 17, 31] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_17, ⟨prime_31, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4241 : Nat.Prime 4241 :=
  certified 4241 3 13 [2, 2, 2, 2, 5, 53] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_53, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4259 : Nat.Prime 4259 :=
  certified 4259 2 13 [2, 2129] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2129, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4273 : Nat.Prime 4273 :=
  certified 4273 5 13 [2, 2, 2, 2, 3, 89] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_89, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4441 : Nat.Prime 4441 :=
  certified 4441 21 13 [2, 2, 2, 3, 5, 37] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_37, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4561 : Nat.Prime 4561 :=
  certified 4561 11 13 [2, 2, 2, 2, 3, 5, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_19, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4967 : Nat.Prime 4967 :=
  certified 4967 5 13 [2, 13, 191] (by decide) (by decide)
    ⟨prime_2, ⟨prime_13, ⟨prime_191, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5021 : Nat.Prime 5021 :=
  certified 5021 3 13 [2, 2, 5, 251] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_251, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5231 : Nat.Prime 5231 :=
  certified 5231 7 13 [2, 5, 523] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_523, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5431 : Nat.Prime 5431 :=
  certified 5431 3 13 [2, 3, 5, 181] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_181, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5519 : Nat.Prime 5519 :=
  certified 5519 13 13 [2, 31, 89] (by decide) (by decide)
    ⟨prime_2, ⟨prime_31, ⟨prime_89, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5651 : Nat.Prime 5651 :=
  certified 5651 2 13 [2, 5, 5, 113] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_113, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5659 : Nat.Prime 5659 :=
  certified 5659 2 13 [2, 3, 23, 41] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_23, ⟨prime_41, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6007 : Nat.Prime 6007 :=
  certified 6007 3 13 [2, 3, 7, 11, 13] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_11, ⟨prime_13, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6221 : Nat.Prime 6221 :=
  certified 6221 3 13 [2, 2, 5, 311] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_311, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6263 : Nat.Prime 6263 :=
  certified 6263 5 13 [2, 31, 101] (by decide) (by decide)
    ⟨prime_2, ⟨prime_31, ⟨prime_101, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6353 : Nat.Prime 6353 :=
  certified 6353 3 13 [2, 2, 2, 2, 397] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_397, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6529 : Nat.Prime 6529 :=
  certified 6529 7 13 [2, 2, 2, 2, 2, 2, 2, 3, 17] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_17, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6673 : Nat.Prime 6673 :=
  certified 6673 5 13 [2, 2, 2, 2, 3, 139] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_139, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6701 : Nat.Prime 6701 :=
  certified 6701 2 13 [2, 2, 5, 5, 67] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_67, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_7841 : Nat.Prime 7841 :=
  certified 7841 12 13 [2, 2, 2, 2, 2, 5, 7, 7] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_7, ⟨prime_7, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_8059 : Nat.Prime 8059 :=
  certified 8059 3 13 [2, 3, 17, 79] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_17, ⟨prime_79, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_8779 : Nat.Prime 8779 :=
  certified 8779 11 14 [2, 3, 7, 11, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_11, ⟨prime_19, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_8929 : Nat.Prime 8929 :=
  certified 8929 11 14 [2, 2, 2, 2, 2, 3, 3, 31] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_31, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_9341 : Nat.Prime 9341 :=
  certified 9341 2 14 [2, 2, 5, 467] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_467, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_9349 : Nat.Prime 9349 :=
  certified 9349 2 14 [2, 2, 3, 19, 41] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_19, ⟨prime_41, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_9643 : Nat.Prime 9643 :=
  certified 9643 2 14 [2, 3, 1607] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_1607, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_10463 : Nat.Prime 10463 :=
  certified 10463 5 14 [2, 5231] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5231, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_10781 : Nat.Prime 10781 :=
  certified 10781 10 14 [2, 2, 5, 7, 7, 11] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_7, ⟨prime_7, ⟨prime_11, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_10903 : Nat.Prime 10903 :=
  certified 10903 3 14 [2, 3, 23, 79] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_23, ⟨prime_79, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_11131 : Nat.Prime 11131 :=
  certified 11131 2 14 [2, 3, 5, 7, 53] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_53, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_11257 : Nat.Prime 11257 :=
  certified 11257 10 14 [2, 2, 2, 3, 7, 67] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_67, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_11779 : Nat.Prime 11779 :=
  certified 11779 2 14 [2, 3, 13, 151] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_13, ⟨prime_151, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_11831 : Nat.Prime 11831 :=
  certified 11831 7 14 [2, 5, 7, 13, 13] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_7, ⟨prime_13, ⟨prime_13, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_11987 : Nat.Prime 11987 :=
  certified 11987 2 14 [2, 13, 461] (by decide) (by decide)
    ⟨prime_2, ⟨prime_13, ⟨prime_461, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_12569 : Nat.Prime 12569 :=
  certified 12569 3 14 [2, 2, 2, 1571] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_1571, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_12583 : Nat.Prime 12583 :=
  certified 12583 5 14 [2, 3, 3, 3, 233] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_233, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_12653 : Nat.Prime 12653 :=
  certified 12653 2 14 [2, 2, 3163] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3163, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_12821 : Nat.Prime 12821 :=
  certified 12821 2 14 [2, 2, 5, 641] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_641, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_12959 : Nat.Prime 12959 :=
  certified 12959 7 14 [2, 11, 19, 31] (by decide) (by decide)
    ⟨prime_2, ⟨prime_11, ⟨prime_19, ⟨prime_31, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_13121 : Nat.Prime 13121 :=
  certified 13121 7 14 [2, 2, 2, 2, 2, 2, 5, 41] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_41, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_14153 : Nat.Prime 14153 :=
  certified 14153 3 14 [2, 2, 2, 29, 61] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_29, ⟨prime_61, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_14561 : Nat.Prime 14561 :=
  certified 14561 6 14 [2, 2, 2, 2, 2, 5, 7, 13] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_7, ⟨prime_13, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_14627 : Nat.Prime 14627 :=
  certified 14627 2 14 [2, 71, 103] (by decide) (by decide)
    ⟨prime_2, ⟨prime_71, ⟨prime_103, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_14923 : Nat.Prime 14923 :=
  certified 14923 2 14 [2, 3, 3, 829] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_829, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_15467 : Nat.Prime 15467 :=
  certified 15467 5 14 [2, 11, 19, 37] (by decide) (by decide)
    ⟨prime_2, ⟨prime_11, ⟨prime_19, ⟨prime_37, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_17117 : Nat.Prime 17117 :=
  certified 17117 3 15 [2, 2, 11, 389] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_11, ⟨prime_389, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_17123 : Nat.Prime 17123 :=
  certified 17123 2 15 [2, 7, 1223] (by decide) (by decide)
    ⟨prime_2, ⟨prime_7, ⟨prime_1223, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_17333 : Nat.Prime 17333 :=
  certified 17333 2 15 [2, 2, 7, 619] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_7, ⟨prime_619, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_17923 : Nat.Prime 17923 :=
  certified 17923 2 15 [2, 3, 29, 103] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_29, ⟨prime_103, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_19543 : Nat.Prime 19543 :=
  certified 19543 3 15 [2, 3, 3257] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3257, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_20639 : Nat.Prime 20639 :=
  certified 20639 11 15 [2, 17, 607] (by decide) (by decide)
    ⟨prime_2, ⟨prime_17, ⟨prime_607, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_20749 : Nat.Prime 20749 :=
  certified 20749 2 15 [2, 2, 3, 7, 13, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_13, ⟨prime_19, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_21019 : Nat.Prime 21019 :=
  certified 21019 2 15 [2, 3, 31, 113] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_31, ⟨prime_113, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_21211 : Nat.Prime 21211 :=
  certified 21211 2 15 [2, 3, 5, 7, 101] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_101, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_21751 : Nat.Prime 21751 :=
  certified 21751 3 15 [2, 3, 5, 5, 5, 29] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_5, ⟨prime_29, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_22409 : Nat.Prime 22409 :=
  certified 22409 3 15 [2, 2, 2, 2801] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2801, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_22447 : Nat.Prime 22447 :=
  certified 22447 3 15 [2, 3, 3, 29, 43] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_29, ⟨prime_43, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_24763 : Nat.Prime 24763 :=
  certified 24763 2 15 [2, 3, 4127] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_4127, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_25447 : Nat.Prime 25447 :=
  certified 25447 3 15 [2, 3, 4241] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_4241, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_25537 : Nat.Prime 25537 :=
  certified 25537 10 15 [2, 2, 2, 2, 2, 2, 3, 7, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_19, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_27253 : Nat.Prime 27253 :=
  certified 27253 2 15 [2, 2, 3, 3, 757] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_757, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_28729 : Nat.Prime 28729 :=
  certified 28729 22 15 [2, 2, 2, 3, 3, 3, 7, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_7, ⟨prime_19, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_29123 : Nat.Prime 29123 :=
  certified 29123 2 15 [2, 14561] (by decide) (by decide)
    ⟨prime_2, ⟨prime_14561, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_29311 : Nat.Prime 29311 :=
  certified 29311 3 15 [2, 3, 5, 977] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_977, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_29641 : Nat.Prime 29641 :=
  certified 29641 7 15 [2, 2, 2, 3, 5, 13, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_13, ⟨prime_19, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_32491 : Nat.Prime 32491 :=
  certified 32491 2 15 [2, 3, 3, 5, 19, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_19, ⟨prime_19, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_32587 : Nat.Prime 32587 :=
  certified 32587 2 15 [2, 3, 5431] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5431, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_34061 : Nat.Prime 34061 :=
  certified 34061 2 16 [2, 2, 5, 13, 131] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_13, ⟨prime_131, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_36479 : Nat.Prime 36479 :=
  certified 36479 7 16 [2, 13, 23, 61] (by decide) (by decide)
    ⟨prime_2, ⟨prime_13, ⟨prime_23, ⟨prime_61, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_37747 : Nat.Prime 37747 :=
  certified 37747 3 16 [2, 3, 3, 3, 3, 233] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_233, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_39397 : Nat.Prime 39397 :=
  certified 39397 2 16 [2, 2, 3, 7, 7, 67] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_7, ⟨prime_67, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_39841 : Nat.Prime 39841 :=
  certified 39841 31 16 [2, 2, 2, 2, 2, 3, 5, 83] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_83, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_39901 : Nat.Prime 39901 :=
  certified 39901 2 16 [2, 2, 3, 5, 5, 7, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_7, ⟨prime_19, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_41611 : Nat.Prime 41611 :=
  certified 41611 2 16 [2, 3, 5, 19, 73] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_19, ⟨prime_73, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_42293 : Nat.Prime 42293 :=
  certified 42293 2 16 [2, 2, 97, 109] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_97, ⟨prime_109, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_42677 : Nat.Prime 42677 :=
  certified 42677 2 16 [2, 2, 47, 227] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_47, ⟨prime_227, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_43613 : Nat.Prime 43613 :=
  certified 43613 2 16 [2, 2, 10903] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_10903, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_44129 : Nat.Prime 44129 :=
  certified 44129 3 16 [2, 2, 2, 2, 2, 7, 197] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_7, ⟨prime_197, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_44273 : Nat.Prime 44273 :=
  certified 44273 3 16 [2, 2, 2, 2, 2767] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2767, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_44819 : Nat.Prime 44819 :=
  certified 44819 2 16 [2, 22409] (by decide) (by decide)
    ⟨prime_2, ⟨prime_22409, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_49741 : Nat.Prime 49741 :=
  certified 49741 2 16 [2, 2, 3, 5, 829] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_829, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_54833 : Nat.Prime 54833 :=
  certified 54833 3 16 [2, 2, 2, 2, 23, 149] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_23, ⟨prime_149, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_56053 : Nat.Prime 56053 :=
  certified 56053 2 16 [2, 2, 3, 3, 3, 3, 173] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_173, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_56417 : Nat.Prime 56417 :=
  certified 56417 3 16 [2, 2, 2, 2, 2, 41, 43] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_41, ⟨prime_43, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_58369 : Nat.Prime 58369 :=
  certified 58369 7 16 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_19, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_62981 : Nat.Prime 62981 :=
  certified 62981 2 16 [2, 2, 5, 47, 67] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_47, ⟨prime_67, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_71537 : Nat.Prime 71537 :=
  certified 71537 3 17 [2, 2, 2, 2, 17, 263] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_17, ⟨prime_263, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_72467 : Nat.Prime 72467 :=
  certified 72467 2 17 [2, 19, 1907] (by decide) (by decide)
    ⟨prime_2, ⟨prime_19, ⟨prime_1907, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_74729 : Nat.Prime 74729 :=
  certified 74729 3 17 [2, 2, 2, 9341] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_9341, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_80599 : Nat.Prime 80599 :=
  certified 80599 3 17 [2, 3, 7, 19, 101] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_19, ⟨prime_101, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_88547 : Nat.Prime 88547 :=
  certified 88547 2 17 [2, 44273] (by decide) (by decide)
    ⟨prime_2, ⟨prime_44273, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_92221 : Nat.Prime 92221 :=
  certified 92221 6 17 [2, 2, 3, 5, 29, 53] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_29, ⟨prime_53, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_92821 : Nat.Prime 92821 :=
  certified 92821 6 17 [2, 2, 3, 5, 7, 13, 17] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_13, ⟨prime_17, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_95419 : Nat.Prime 95419 :=
  certified 95419 3 17 [2, 3, 3, 3, 3, 19, 31] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_19, ⟨prime_31, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_96749 : Nat.Prime 96749 :=
  certified 96749 2 17 [2, 2, 19, 19, 67] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_19, ⟨prime_19, ⟨prime_67, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_97607 : Nat.Prime 97607 :=
  certified 97607 5 17 [2, 37, 1319] (by decide) (by decide)
    ⟨prime_2, ⟨prime_37, ⟨prime_1319, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_100811 : Nat.Prime 100811 :=
  certified 100811 2 17 [2, 5, 17, 593] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_17, ⟨prime_593, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_123737 : Nat.Prime 123737 :=
  certified 123737 3 17 [2, 2, 2, 15467] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_15467, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_141961 : Nat.Prime 141961 :=
  certified 141961 31 18 [2, 2, 2, 3, 5, 7, 13, 13] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_13, ⟨prime_13, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_146521 : Nat.Prime 146521 :=
  certified 146521 23 18 [2, 2, 2, 3, 3, 5, 11, 37] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_11, ⟨prime_37, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_148579 : Nat.Prime 148579 :=
  certified 148579 2 18 [2, 3, 24763] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_24763, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_150989 : Nat.Prime 150989 :=
  certified 150989 2 18 [2, 2, 37747] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_37747, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_157837 : Nat.Prime 157837 :=
  certified 157837 2 18 [2, 2, 3, 7, 1879] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_1879, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_164821 : Nat.Prime 164821 :=
  certified 164821 2 18 [2, 2, 3, 5, 41, 67] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_41, ⟨prime_67, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_176779 : Nat.Prime 176779 :=
  certified 176779 2 18 [2, 3, 3, 7, 23, 61] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_7, ⟨prime_23, ⟨prime_61, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_191453 : Nat.Prime 191453 :=
  certified 191453 2 18 [2, 2, 23, 2081] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_23, ⟨prime_2081, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_199343 : Nat.Prime 199343 :=
  certified 199343 5 18 [2, 11, 13, 17, 41] (by decide) (by decide)
    ⟨prime_2, ⟨prime_11, ⟨prime_13, ⟨prime_17, ⟨prime_41, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_209771 : Nat.Prime 209771 :=
  certified 209771 2 18 [2, 5, 11, 1907] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_11, ⟨prime_1907, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_218401 : Nat.Prime 218401 :=
  certified 218401 22 18 [2, 2, 2, 2, 2, 3, 5, 5, 7, 13] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_7, ⟨prime_13, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_228511 : Nat.Prime 228511 :=
  certified 228511 3 18 [2, 3, 3, 5, 2539] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_2539, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_230743 : Nat.Prime 230743 :=
  certified 230743 5 18 [2, 3, 3, 3, 4273] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_4273, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_260441 : Nat.Prime 260441 :=
  certified 260441 3 18 [2, 2, 2, 5, 17, 383] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_17, ⟨prime_383, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_298211 : Nat.Prime 298211 :=
  certified 298211 2 19 [2, 5, 11, 2711] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_11, ⟨prime_2711, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_301979 : Nat.Prime 301979 :=
  certified 301979 2 19 [2, 150989] (by decide) (by decide)
    ⟨prime_2, ⟨prime_150989, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_329717 : Nat.Prime 329717 :=
  certified 329717 2 19 [2, 2, 31, 2659] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_31, ⟨prime_2659, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_333539 : Nat.Prime 333539 :=
  certified 333539 2 19 [2, 79, 2111] (by decide) (by decide)
    ⟨prime_2, ⟨prime_79, ⟨prime_2111, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_340579 : Nat.Prime 340579 :=
  certified 340579 2 19 [2, 3, 3, 3, 7, 17, 53] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_7, ⟨prime_17, ⟨prime_53, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_377491 : Nat.Prime 377491 :=
  certified 377491 2 19 [2, 3, 5, 12583] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_12583, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_385831 : Nat.Prime 385831 :=
  certified 385831 3 19 [2, 3, 3, 3, 5, 1429] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_1429, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_386401 : Nat.Prime 386401 :=
  certified 386401 13 19 [2, 2, 2, 2, 2, 3, 5, 5, 7, 23] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_7, ⟨prime_23, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_434803 : Nat.Prime 434803 :=
  certified 434803 3 19 [2, 3, 72467] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_72467, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_451337 : Nat.Prime 451337 :=
  certified 451337 3 19 [2, 2, 2, 56417] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_56417, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_497411 : Nat.Prime 497411 :=
  certified 497411 2 19 [2, 5, 49741] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_49741, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_519499 : Nat.Prime 519499 :=
  certified 519499 2 19 [2, 3, 3, 7, 7, 19, 31] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_7, ⟨prime_7, ⟨prime_19, ⟨prime_31, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_521393 : Nat.Prime 521393 :=
  certified 521393 3 19 [2, 2, 2, 2, 32587] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_32587, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_609533 : Nat.Prime 609533 :=
  certified 609533 2 20 [2, 2, 7, 11, 1979] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_7, ⟨prime_11, ⟨prime_1979, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_629203 : Nat.Prime 629203 :=
  certified 629203 5 20 [2, 3, 7, 71, 211] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_71, ⟨prime_211, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_644671 : Nat.Prime 644671 :=
  certified 644671 11 20 [2, 3, 3, 5, 13, 19, 29] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_13, ⟨prime_19, ⟨prime_29, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_734647 : Nat.Prime 734647 :=
  certified 734647 3 20 [2, 3, 11, 11131] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_11, ⟨prime_11131, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_767131 : Nat.Prime 767131 :=
  certified 767131 31 20 [2, 3, 5, 7, 13, 281] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_13, ⟨prime_281, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_844489 : Nat.Prime 844489 :=
  certified 844489 17 20 [2, 2, 2, 3, 3, 37, 317] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_37, ⟨prime_317, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_954253 : Nat.Prime 954253 :=
  certified 954253 2 20 [2, 2, 3, 3, 13, 2039] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_13, ⟨prime_2039, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_978347 : Nat.Prime 978347 :=
  certified 978347 2 20 [2, 73, 6701] (by decide) (by decide)
    ⟨prime_2, ⟨prime_73, ⟨prime_6701, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1050961 : Nat.Prime 1050961 :=
  certified 1050961 13 21 [2, 2, 2, 2, 3, 5, 29, 151] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_29, ⟨prime_151, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1121101 : Nat.Prime 1121101 :=
  certified 1121101 2 21 [2, 2, 3, 5, 5, 37, 101] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_37, ⟨prime_101, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1160989 : Nat.Prime 1160989 :=
  certified 1160989 6 21 [2, 2, 3, 96749] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_96749, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1192391 : Nat.Prime 1192391 :=
  certified 1192391 7 21 [2, 5, 43, 47, 59] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_43, ⟨prime_47, ⟨prime_59, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1388593 : Nat.Prime 1388593 :=
  certified 1388593 5 21 [2, 2, 2, 2, 3, 3, 9643] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_9643, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1527287 : Nat.Prime 1527287 :=
  certified 1527287 5 21 [2, 37, 20639] (by decide) (by decide)
    ⟨prime_2, ⟨prime_37, ⟨prime_20639, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1789517 : Nat.Prime 1789517 :=
  certified 1789517 2 21 [2, 2, 631, 709] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_631, ⟨prime_709, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2038661 : Nat.Prime 2038661 :=
  certified 2038661 2 21 [2, 2, 5, 13, 7841] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_13, ⟨prime_7841, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2069101 : Nat.Prime 2069101 :=
  certified 2069101 2 21 [2, 2, 3, 3, 5, 5, 11, 11, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_11, ⟨prime_11, ⟨prime_19, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2240951 : Nat.Prime 2240951 :=
  certified 2240951 11 22 [2, 5, 5, 44819] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_44819, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2804257 : Nat.Prime 2804257 :=
  certified 2804257 15 22 [2, 2, 2, 2, 2, 3, 3, 7, 13, 107] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_7, ⟨prime_13, ⟨prime_107, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3494417 : Nat.Prime 3494417 :=
  certified 3494417 3 22 [2, 2, 2, 2, 218401] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_218401, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4785181 : Nat.Prime 4785181 :=
  certified 4785181 2 23 [2, 2, 3, 5, 173, 461] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_173, ⟨prime_461, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4826693 : Nat.Prime 4826693 :=
  certified 4826693 2 23 [2, 2, 13, 92821] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_13, ⟨prime_92821, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5064971 : Nat.Prime 5064971 :=
  certified 5064971 2 23 [2, 5, 43, 11779] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_43, ⟨prime_11779, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5241251 : Nat.Prime 5241251 :=
  certified 5241251 7 23 [2, 5, 5, 5, 5, 7, 599] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_5, ⟨prime_5, ⟨prime_7, ⟨prime_599, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5334559 : Nat.Prime 5334559 :=
  certified 5334559 3 23 [2, 3, 179, 4967] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_179, ⟨prime_4967, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5439349 : Nat.Prime 5439349 :=
  certified 5439349 6 23 [2, 2, 3, 3, 139, 1087] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_139, ⟨prime_1087, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6464041 : Nat.Prime 6464041 :=
  certified 6464041 7 23 [2, 2, 2, 3, 5, 11, 59, 83] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_11, ⟨prime_59, ⟨prime_83, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6920569 : Nat.Prime 6920569 :=
  certified 6920569 11 23 [2, 2, 2, 3, 3, 277, 347] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_277, ⟨prime_347, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_7123481 : Nat.Prime 7123481 :=
  certified 7123481 3 23 [2, 2, 2, 5, 7, 13, 19, 103] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_7, ⟨prime_13, ⟨prime_19, ⟨prime_103, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_7537913 : Nat.Prime 7537913 :=
  certified 7537913 3 23 [2, 2, 2, 29, 32491] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_29, ⟨prime_32491, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_7648163 : Nat.Prime 7648163 :=
  certified 7648163 2 23 [2, 103, 137, 271] (by decide) (by decide)
    ⟨prime_2, ⟨prime_103, ⟨prime_137, ⟨prime_271, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_8339831 : Nat.Prime 8339831 :=
  certified 8339831 17 23 [2, 5, 647, 1289] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_647, ⟨prime_1289, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_8468897 : Nat.Prime 8468897 :=
  certified 8468897 3 24 [2, 2, 2, 2, 2, 383, 691] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_383, ⟨prime_691, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_8524801 : Nat.Prime 8524801 :=
  certified 8524801 11 24 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 37] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_37, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_10673249 : Nat.Prime 10673249 :=
  certified 10673249 3 24 [2, 2, 2, 2, 2, 333539] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_333539, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_11569457 : Nat.Prime 11569457 :=
  certified 11569457 3 24 [2, 2, 2, 2, 37, 19543] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_37, ⟨prime_19543, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_11663101 : Nat.Prime 11663101 :=
  certified 11663101 6 24 [2, 2, 3, 3, 5, 5, 12959] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_12959, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_11936279 : Nat.Prime 11936279 :=
  certified 11936279 11 24 [2, 17, 17, 107, 193] (by decide) (by decide)
    ⟨prime_2, ⟨prime_17, ⟨prime_17, ⟨prime_107, ⟨prime_193, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_12836189 : Nat.Prime 12836189 :=
  certified 12836189 2 24 [2, 2, 37, 43, 2017] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_37, ⟨prime_43, ⟨prime_2017, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_13057039 : Nat.Prime 13057039 :=
  certified 13057039 6 24 [2, 3, 3, 3, 3, 80599] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_80599, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_14430049 : Nat.Prime 14430049 :=
  certified 14430049 11 24 [2, 2, 2, 2, 2, 3, 83, 1811] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_83, ⟨prime_1811, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_14678641 : Nat.Prime 14678641 :=
  certified 14678641 21 24 [2, 2, 2, 2, 3, 3, 5, 19, 29, 37] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_19, ⟨prime_29, ⟨prime_37, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_15069079 : Nat.Prime 15069079 :=
  certified 15069079 15 24 [2, 3, 3, 3, 3, 167, 557] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_167, ⟨prime_557, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_17230771 : Nat.Prime 17230771 :=
  certified 17230771 2 25 [2, 3, 3, 5, 191453] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_191453, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_19587367 : Nat.Prime 19587367 :=
  certified 19587367 3 25 [2, 3, 3, 3, 17, 19, 1123] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_17, ⟨prime_19, ⟨prime_1123, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_20270867 : Nat.Prime 20270867 :=
  certified 20270867 2 25 [2, 7, 11, 23, 59, 97] (by decide) (by decide)
    ⟨prime_2, ⟨prime_7, ⟨prime_11, ⟨prime_23, ⟨prime_59, ⟨prime_97, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_21323651 : Nat.Prime 21323651 :=
  certified 21323651 2 25 [2, 5, 5, 421, 1013] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_421, ⟨prime_1013, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_22467317 : Nat.Prime 22467317 :=
  certified 22467317 2 25 [2, 2, 47, 127, 941] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_47, ⟨prime_127, ⟨prime_941, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_22902073 : Nat.Prime 22902073 :=
  certified 22902073 5 25 [2, 2, 2, 3, 954253] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_954253, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_25672379 : Nat.Prime 25672379 :=
  certified 25672379 2 25 [2, 12836189] (by decide) (by decide)
    ⟨prime_2, ⟨prime_12836189, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_27239197 : Nat.Prime 27239197 :=
  certified 27239197 2 25 [2, 2, 3, 173, 13121] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_173, ⟨prime_13121, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_28711087 : Nat.Prime 28711087 :=
  certified 28711087 3 25 [2, 3, 4785181] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_4785181, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_29134601 : Nat.Prime 29134601 :=
  certified 29134601 3 25 [2, 2, 2, 5, 5, 11, 17, 19, 41] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_11, ⟨prime_17, ⟨prime_19, ⟨prime_41, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_31700167 : Nat.Prime 31700167 :=
  certified 31700167 3 25 [2, 3, 31, 131, 1301] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_31, ⟨prime_131, ⟨prime_1301, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_35084369 : Nat.Prime 35084369 :=
  certified 35084369 3 26 [2, 2, 2, 2, 11, 199343] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_11, ⟨prime_199343, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_35761381 : Nat.Prime 35761381 :=
  certified 35761381 6 26 [2, 2, 3, 5, 43, 83, 167] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_43, ⟨prime_83, ⟨prime_167, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_42314873 : Nat.Prime 42314873 :=
  certified 42314873 3 26 [2, 2, 2, 89, 103, 577] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_89, ⟨prime_103, ⟨prime_577, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_50232131 : Nat.Prime 50232131 :=
  certified 50232131 2 26 [2, 5, 13, 386401] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_13, ⟨prime_386401, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_51333367 : Nat.Prime 51333367 :=
  certified 51333367 5 26 [2, 3, 7, 419, 2917] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_419, ⟨prime_2917, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_51344759 : Nat.Prime 51344759 :=
  certified 51344759 7 26 [2, 25672379] (by decide) (by decide)
    ⟨prime_2, ⟨prime_25672379, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_51734341 : Nat.Prime 51734341 :=
  certified 51734341 2 26 [2, 2, 3, 3, 5, 7, 19, 2161] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_19, ⟨prime_2161, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_54018521 : Nat.Prime 54018521 :=
  certified 54018521 6 26 [2, 2, 2, 5, 17, 19, 37, 113] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_17, ⟨prime_19, ⟨prime_37, ⟨prime_113, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_55927129 : Nat.Prime 55927129 :=
  certified 55927129 7 26 [2, 2, 2, 3, 37, 62981] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_37, ⟨prime_62981, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_57495901 : Nat.Prime 57495901 :=
  certified 57495901 6 26 [2, 2, 3, 5, 5, 7, 11, 19, 131] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_7, ⟨prime_11, ⟨prime_19, ⟨prime_131, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_58320907 : Nat.Prime 58320907 :=
  certified 58320907 2 26 [2, 3, 7, 1388593] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_1388593, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_60623063 : Nat.Prime 60623063 :=
  certified 60623063 5 26 [2, 89, 340579] (by decide) (by decide)
    ⟨prime_2, ⟨prime_89, ⟨prime_340579, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_63640441 : Nat.Prime 63640441 :=
  certified 63640441 13 26 [2, 2, 2, 3, 3, 5, 176779] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_176779, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_67735001 : Nat.Prime 67735001 :=
  certified 67735001 3 27 [2, 2, 2, 5, 5, 5, 5, 19, 23, 31] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_5, ⟨prime_5, ⟨prime_19, ⟨prime_23, ⟨prime_31, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_70890713 : Nat.Prime 70890713 :=
  certified 70890713 3 27 [2, 2, 2, 347, 25537] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_347, ⟨prime_25537, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_82402657 : Nat.Prime 82402657 :=
  certified 82402657 10 27 [2, 2, 2, 2, 2, 3, 7, 47, 2609] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_47, ⟨prime_2609, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_85105799 : Nat.Prime 85105799 :=
  certified 85105799 7 27 [2, 3319, 12821] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3319, ⟨prime_12821, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_87382901 : Nat.Prime 87382901 :=
  certified 87382901 3 27 [2, 2, 5, 5, 11, 19, 37, 113] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_11, ⟨prime_19, ⟨prime_37, ⟨prime_113, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_88737601 : Nat.Prime 88737601 :=
  certified 88737601 53 27 [2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 19, 139] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_7, ⟨prime_19, ⟨prime_139, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_98210561 : Nat.Prime 98210561 :=
  certified 98210561 6 27 [2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 97, 113] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_7, ⟨prime_97, ⟨prime_113, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_100464263 : Nat.Prime 100464263 :=
  certified 100464263 5 27 [2, 50232131] (by decide) (by decide)
    ⟨prime_2, ⟨prime_50232131, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_102689519 : Nat.Prime 102689519 :=
  certified 102689519 7 27 [2, 51344759] (by decide) (by decide)
    ⟨prime_2, ⟨prime_51344759, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_108956789 : Nat.Prime 108956789 :=
  certified 108956789 2 27 [2, 2, 27239197] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_27239197, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_119130001 : Nat.Prime 119130001 :=
  certified 119130001 47 27 [2, 2, 2, 2, 3, 5, 5, 5, 5, 11, 19, 19] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_5, ⟨prime_5, ⟨prime_11, ⟨prime_19, ⟨prime_19, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_141568033 : Nat.Prime 141568033 :=
  certified 141568033 5 28 [2, 2, 2, 2, 2, 3, 131, 11257] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_131, ⟨prime_11257, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_170065099 : Nat.Prime 170065099 :=
  certified 170065099 7 28 [2, 3, 3, 7, 37, 36479] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_7, ⟨prime_37, ⟨prime_36479, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_186313849 : Nat.Prime 186313849 :=
  certified 186313849 11 28 [2, 2, 2, 3, 7, 19, 58369] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_19, ⟨prime_58369, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_198187291 : Nat.Prime 198187291 :=
  certified 198187291 2 28 [2, 3, 3, 3, 5, 7, 19, 5519] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_19, ⟨prime_5519, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_230680817 : Nat.Prime 230680817 :=
  certified 230680817 3 28 [2, 2, 2, 2, 1789, 8059] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_1789, ⟨prime_8059, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_370248451 : Nat.Prime 370248451 :=
  certified 370248451 3 29 [2, 3, 5, 5, 11, 13, 41, 421] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_11, ⟨prime_13, ⟨prime_41, ⟨prime_421, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_406849397 : Nat.Prime 406849397 :=
  certified 406849397 2 29 [2, 2, 41, 439, 5651] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_41, ⟨prime_439, ⟨prime_5651, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_411677941 : Nat.Prime 411677941 :=
  certified 411677941 6 29 [2, 2, 3, 5, 19, 331, 1091] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_19, ⟨prime_331, ⟨prime_1091, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_429478087 : Nat.Prime 429478087 :=
  certified 429478087 5 29 [2, 3, 1277, 56053] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_1277, ⟨prime_56053, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_541968061 : Nat.Prime 541968061 :=
  certified 541968061 6 30 [2, 2, 3, 5, 73, 123737] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_73, ⟨prime_123737, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_605548343 : Nat.Prime 605548343 :=
  certified 605548343 7 30 [2, 7, 61, 373, 1901] (by decide) (by decide)
    ⟨prime_2, ⟨prime_7, ⟨prime_61, ⟨prime_373, ⟨prime_1901, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_617853161 : Nat.Prime 617853161 :=
  certified 617853161 3 30 [2, 2, 2, 5, 607, 25447] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_607, ⟨prime_25447, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_748787341 : Nat.Prime 748787341 :=
  certified 748787341 2 30 [2, 2, 3, 5, 7, 19, 103, 911] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_19, ⟨prime_103, ⟨prime_911, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_766989733 : Nat.Prime 766989733 :=
  certified 766989733 7 30 [2, 2, 3, 277, 230743] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_277, ⟨prime_230743, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_782747561 : Nat.Prime 782747561 :=
  certified 782747561 3 30 [2, 2, 2, 5, 7, 7, 19, 21019] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_7, ⟨prime_7, ⟨prime_19, ⟨prime_21019, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1141613203 : Nat.Prime 1141613203 :=
  certified 1141613203 2 31 [2, 3, 311, 349, 1753] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_311, ⟨prime_349, ⟨prime_1753, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1153882127 : Nat.Prime 1153882127 :=
  certified 1153882127 5 31 [2, 283, 2038661] (by decide) (by decide)
    ⟨prime_2, ⟨prime_283, ⟨prime_2038661, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1390885541 : Nat.Prime 1390885541 :=
  certified 1390885541 7 31 [2, 2, 5, 11, 503, 12569] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_11, ⟨prime_503, ⟨prime_12569, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1655770201 : Nat.Prime 1655770201 :=
  certified 1655770201 46 31 [2, 2, 2, 3, 5, 5, 7, 19, 20749] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_7, ⟨prime_19, ⟨prime_20749, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1668457601 : Nat.Prime 1668457601 :=
  certified 1668457601 3 31 [2, 2, 2, 2, 2, 2, 2, 5, 5, 521393] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_521393, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3254795177 : Nat.Prime 3254795177 :=
  certified 3254795177 3 32 [2, 2, 2, 406849397] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_406849397, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3336915203 : Nat.Prime 3336915203 :=
  certified 3336915203 2 32 [2, 1668457601] (by decide) (by decide)
    ⟨prime_2, ⟨prime_1668457601, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3764947237 : Nat.Prime 3764947237 :=
  certified 3764947237 5 32 [2, 2, 3, 1373, 228511] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_1373, ⟨prime_228511, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4152254707 : Nat.Prime 4152254707 :=
  certified 4152254707 2 32 [2, 3, 3, 230680817] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_230680817, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4303046959 : Nat.Prime 4303046959 :=
  certified 4303046959 3 33 [2, 3, 7, 227, 451337] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_227, ⟨prime_451337, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4553577463 : Nat.Prime 4553577463 :=
  certified 4553577463 3 33 [2, 3, 7, 281, 385831] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_281, ⟨prime_385831, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6202401259 : Nat.Prime 6202401259 :=
  certified 6202401259 2 33 [2, 3, 83, 457, 27253] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_83, ⟨prime_457, ⟨prime_27253, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6870470209 : Nat.Prime 6870470209 :=
  certified 6870470209 39 33 [2, 2, 2, 2, 2, 2, 3, 7, 23, 37, 6007] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_23, ⟨prime_37, ⟨prime_6007, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_7519855771 : Nat.Prime 7519855771 :=
  certified 7519855771 3 33 [2, 3, 3, 5, 7, 11936279] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_11936279, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_7881555169 : Nat.Prime 7881555169 :=
  certified 7881555169 7 33 [2, 2, 2, 2, 2, 3, 3, 83, 329717] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_83, ⟨prime_329717, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_8288823481 : Nat.Prime 8288823481 :=
  certified 8288823481 17 33 [2, 2, 2, 3, 5, 7, 107, 92221] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_107, ⟨prime_92221, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_8336942267 : Nat.Prime 8336942267 :=
  certified 8336942267 2 33 [2, 823, 5064971] (by decide) (by decide)
    ⟨prime_2, ⟨prime_823, ⟨prime_5064971, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_10694421739 : Nat.Prime 10694421739 :=
  certified 10694421739 10 34 [2, 3, 3, 3, 3, 3, 7, 11, 13, 13, 19, 89] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_7, ⟨prime_11, ⟨prime_13, ⟨prime_13, ⟨prime_19, ⟨prime_89, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_11389205687 : Nat.Prime 11389205687 :=
  certified 11389205687 5 34 [2, 367, 1483, 10463] (by decide) (by decide)
    ⟨prime_2, ⟨prime_367, ⟨prime_1483, ⟨prime_10463, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_11586184889 : Nat.Prime 11586184889 :=
  certified 11586184889 3 34 [2, 2, 2, 907, 1019, 1567] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_907, ⟨prime_1019, ⟨prime_1567, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_12081384841 : Nat.Prime 12081384841 :=
  certified 12081384841 37 34 [2, 2, 2, 3, 5, 7, 19, 19, 39841] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_19, ⟨prime_19, ⟨prime_39841, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_12317523121 : Nat.Prime 12317523121 :=
  certified 12317523121 39 34 [2, 2, 2, 2, 3, 3, 3, 5, 7, 47, 17333] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_47, ⟨prime_17333, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_13317180257 : Nat.Prime 13317180257 :=
  certified 13317180257 5 34 [2, 2, 2, 2, 2, 19, 19, 53, 21751] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_19, ⟨prime_19, ⟨prime_53, ⟨prime_21751, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_16803036989 : Nat.Prime 16803036989 :=
  certified 16803036989 2 34 [2, 2, 197, 21323651] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_197, ⟨prime_21323651, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_17161847917 : Nat.Prime 17161847917 :=
  certified 17161847917 2 34 [2, 2, 3, 83, 17230771] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_83, ⟨prime_17230771, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_17432400827 : Nat.Prime 17432400827 :=
  certified 17432400827 2 35 [2, 1663, 5241251] (by decide) (by decide)
    ⟨prime_2, ⟨prime_1663, ⟨prime_5241251, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_27567178193 : Nat.Prime 27567178193 :=
  certified 27567178193 3 35 [2, 2, 2, 2, 397, 1019, 4259] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_397, ⟨prime_1019, ⟨prime_4259, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_35377948729 : Nat.Prime 35377948729 :=
  certified 35377948729 13 36 [2, 2, 2, 3, 3, 71, 6920569] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_71, ⟨prime_6920569, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_36076159309 : Nat.Prime 36076159309 :=
  certified 36076159309 2 36 [2, 2, 3, 7, 429478087] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_429478087, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_37987824569 : Nat.Prime 37987824569 :=
  certified 37987824569 3 36 [2, 2, 2, 109, 1279, 34061] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_109, ⟨prime_1279, ⟨prime_34061, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_45265597171 : Nat.Prime 45265597171 :=
  certified 45265597171 2 36 [2, 3, 5, 61, 331, 74729] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_61, ⟨prime_331, ⟨prime_74729, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_49789965779 : Nat.Prime 49789965779 :=
  certified 49789965779 2 36 [2, 7, 47, 103, 734647] (by decide) (by decide)
    ⟨prime_2, ⟨prime_7, ⟨prime_47, ⟨prime_103, ⟨prime_734647, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_52853650559 : Nat.Prime 52853650559 :=
  certified 52853650559 13 36 [2, 19, 1390885541] (by decide) (by decide)
    ⟨prime_2, ⟨prime_19, ⟨prime_1390885541, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_59580698393 : Nat.Prime 59580698393 :=
  certified 59580698393 3 36 [2, 2, 2, 1543, 4826693] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_1543, ⟨prime_4826693, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_64271886983 : Nat.Prime 64271886983 :=
  certified 64271886983 5 36 [2, 227, 141568033] (by decide) (by decide)
    ⟨prime_2, ⟨prime_227, ⟨prime_141568033, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_66881211191 : Nat.Prime 66881211191 :=
  certified 66881211191 11 36 [2, 5, 71, 79, 1192391] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_71, ⟨prime_79, ⟨prime_1192391, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_68825451199 : Nat.Prime 68825451199 :=
  certified 68825451199 3 37 [2, 3, 7, 97, 1567, 10781] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_97, ⟨prime_1567, ⟨prime_10781, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_81143477963 : Nat.Prime 81143477963 :=
  certified 81143477963 2 37 [2, 67, 605548343] (by decide) (by decide)
    ⟨prime_2, ⟨prime_67, ⟨prime_605548343, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_133862559361 : Nat.Prime 133862559361 :=
  certified 133862559361 17 37 [2, 2, 2, 2, 2, 2, 2, 3, 5, 71, 83, 11831] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_71, ⟨prime_83, ⟨prime_11831, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_179475597523 : Nat.Prime 179475597523 :=
  certified 179475597523 2 38 [2, 3, 3, 13, 766989733] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_13, ⟨prime_766989733, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_182592961921 : Nat.Prime 182592961921 :=
  certified 182592961921 13 38 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 31700167] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_31700167, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_232364535787 : Nat.Prime 232364535787 :=
  certified 232364535787 2 38 [2, 3, 3, 3, 4303046959] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_4303046959, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_245329617161 : Nat.Prime 245329617161 :=
  certified 245329617161 7 38 [2, 2, 2, 5, 83, 733, 100811] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_83, ⟨prime_733, ⟨prime_100811, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_265683045989 : Nat.Prime 265683045989 :=
  certified 265683045989 2 38 [2, 2, 3391, 19587367] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3391, ⟨prime_19587367, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_347187164531 : Nat.Prime 347187164531 :=
  certified 347187164531 2 39 [2, 5, 23, 181, 8339831] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_23, ⟨prime_181, ⟨prime_8339831, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_359881913119 : Nat.Prime 359881913119 :=
  certified 359881913119 3 39 [2, 3, 7, 13, 19, 29, 191, 6263] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_13, ⟨prime_19, ⟨prime_29, ⟨prime_191, ⟨prime_6263, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_360761593091 : Nat.Prime 360761593091 :=
  certified 360761593091 6 39 [2, 5, 36076159309] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_36076159309, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_425946595127 : Nat.Prime 425946595127 :=
  certified 425946595127 5 39 [2, 13, 13, 31, 1811, 22447] (by decide) (by decide)
    ⟨prime_2, ⟨prime_13, ⟨prime_13, ⟨prime_31, ⟨prime_1811, ⟨prime_22447, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_561434197549 : Nat.Prime 561434197549 :=
  certified 561434197549 26 40 [2, 2, 3, 7, 19, 8929, 39397] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_19, ⟨prime_8929, ⟨prime_39397, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_853815219293 : Nat.Prime 853815219293 :=
  certified 853815219293 2 40 [2, 2, 7, 503, 60623063] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_7, ⟨prime_503, ⟨prime_60623063, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_944190251237 : Nat.Prime 944190251237 :=
  certified 944190251237 2 40 [2, 2, 1693, 1949, 71537] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_1693, ⟨prime_1949, ⟨prime_71537, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1485873846619 : Nat.Prime 1485873846619 :=
  certified 1485873846619 3 41 [2, 3, 7, 35377948729] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_35377948729, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1580319544249 : Nat.Prime 1580319544249 :=
  certified 1580319544249 7 41 [2, 2, 2, 3, 3, 41, 41, 13057039] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_41, ⟨prime_41, ⟨prime_13057039, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1602024921619 : Nat.Prime 1602024921619 :=
  certified 1602024921619 2 41 [2, 3, 11, 31, 43, 2789, 6529] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_11, ⟨prime_31, ⟨prime_43, ⟨prime_2789, ⟨prime_6529, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2152958650459 : Nat.Prime 2152958650459 :=
  certified 2152958650459 7 41 [2, 3, 7, 7, 11, 11, 19, 19, 23, 37, 197] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_7, ⟨prime_11, ⟨prime_11, ⟨prime_19, ⟨prime_19, ⟨prime_23, ⟨prime_37, ⟨prime_197, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2752267212187 : Nat.Prime 2752267212187 :=
  certified 2752267212187 2 42 [2, 3, 61, 7519855771] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_61, ⟨prime_7519855771, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_8962193840221 : Nat.Prime 8962193840221 :=
  certified 8962193840221 10 44 [2, 2, 3, 3, 5, 49789965779] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_49789965779, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_20036021402893 : Nat.Prime 20036021402893 :=
  certified 20036021402893 7 45 [2, 2, 3, 11, 17923, 8468897] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_11, ⟨prime_17923, ⟨prime_8468897, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_22932323790823 : Nat.Prime 22932323790823 :=
  certified 22932323790823 5 45 [2, 3, 3, 3, 6673, 63640441] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_6673, ⟨prime_63640441, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_88397607256141 : Nat.Prime 88397607256141 :=
  certified 88397607256141 6 47 [2, 2, 3, 5, 7, 13, 19, 29, 31, 449, 2111] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_13, ⟨prime_19, ⟨prime_29, ⟨prime_31, ⟨prime_449, ⟨prime_2111, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_124134848933957 : Nat.Prime 124134848933957 :=
  certified 124134848933957 2 47 [2, 2, 7, 44129, 100464263] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_7, ⟨prime_44129, ⟨prime_100464263, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_135167800033993 : Nat.Prime 135167800033993 :=
  certified 135167800033993 5 47 [2, 2, 2, 3, 11, 8779, 58320907] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_11, ⟨prime_8779, ⟨prime_58320907, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_147169989968861 : Nat.Prime 147169989968861 :=
  certified 147169989968861 2 48 [2, 2, 5, 41, 179475597523] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_41, ⟨prime_179475597523, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_156857243918171 : Nat.Prime 156857243918171 :=
  certified 156857243918171 2 48 [2, 5, 569, 27567178193] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_569, ⟨prime_27567178193, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_174795553490801 : Nat.Prime 174795553490801 :=
  certified 174795553490801 7 48 [2, 2, 2, 2, 5, 5, 11, 19, 37, 37, 1527287] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_11, ⟨prime_19, ⟨prime_37, ⟨prime_37, ⟨prime_1527287, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_188838050247401 : Nat.Prime 188838050247401 :=
  certified 188838050247401 3 48 [2, 2, 2, 5, 5, 944190251237] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_944190251237, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_272347748226293 : Nat.Prime 272347748226293 :=
  certified 272347748226293 2 48 [2, 2, 331, 2417, 85105799] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_331, ⟨prime_2417, ⟨prime_85105799, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_281891079629011 : Nat.Prime 281891079629011 :=
  certified 281891079629011 3 49 [2, 3, 3, 3, 5, 631, 6353, 260441] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_631, ⟨prime_6353, ⟨prime_260441, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_294339979937723 : Nat.Prime 294339979937723 :=
  certified 294339979937723 2 49 [2, 147169989968861] (by decide) (by decide)
    ⟨prime_2, ⟨prime_147169989968861, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_351301301942501 : Nat.Prime 351301301942501 :=
  certified 351301301942501 2 49 [2, 2, 5, 5, 5, 5, 7, 13, 19, 547, 148579] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_5, ⟨prime_5, ⟨prime_7, ⟨prime_13, ⟨prime_19, ⟨prime_547, ⟨prime_148579, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_909513456992249 : Nat.Prime 909513456992249 :=
  certified 909513456992249 3 50 [2, 2, 2, 209771, 541968061] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_209771, ⟨prime_541968061, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1459000305513721 : Nat.Prime 1459000305513721 :=
  certified 1459000305513721 23 51 [2, 2, 2, 3, 3, 3, 5, 17, 19, 37, 107, 113, 9349] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_17, ⟨prime_19, ⟨prime_37, ⟨prime_107, ⟨prime_113, ⟨prime_9349, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2319746723034511 : Nat.Prime 2319746723034511 :=
  certified 2319746723034511 3 52 [2, 3, 5, 7, 11, 19, 52853650559] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_11, ⟨prime_19, ⟨prime_52853650559, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3427876820351323 : Nat.Prime 3427876820351323 :=
  certified 3427876820351323 2 52 [2, 3, 3, 2963, 64271886983] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_2963, ⟨prime_64271886983, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4219400297288557 : Nat.Prime 4219400297288557 :=
  certified 4219400297288557 2 52 [2, 2, 3, 3, 283, 4217, 98210561] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_283, ⟨prime_4217, ⟨prime_98210561, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_10341247759646081 : Nat.Prime 10341247759646081 :=
  certified 10341247759646081 3 54 [2, 2, 2, 2, 2, 2, 2, 5, 83, 301979, 644671] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_83, ⟨prime_301979, ⟨prime_644671, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_23731215217974001 : Nat.Prime 23731215217974001 :=
  certified 23731215217974001 17 55 [2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 11, 13317180257] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_5, ⟨prime_11, ⟨prime_13317180257, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_45126986526214291 : Nat.Prime 45126986526214291 :=
  certified 45126986526214291 3 56 [2, 3, 3, 3, 3, 5, 17117, 3254795177] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_17117, ⟨prime_3254795177, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_88206892917077483 : Nat.Prime 88206892917077483 :=
  certified 88206892917077483 2 57 [2, 1160989, 37987824569] (by decide) (by decide)
    ⟨prime_2, ⟨prime_1160989, ⟨prime_37987824569, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_99194853094755497 : Nat.Prime 99194853094755497 :=
  certified 99194853094755497 3 57 [2, 2, 2, 13, 29, 211, 421, 370248451] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_13, ⟨prime_29, ⟨prime_211, ⟨prime_421, ⟨prime_370248451, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_284774582615688013 : Nat.Prime 284774582615688013 :=
  certified 284774582615688013 2 58 [2, 2, 3, 23731215217974001] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_23731215217974001, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_385492362923734631 : Nat.Prime 385492362923734631 :=
  certified 385492362923734631 11 59 [2, 5, 41, 41, 22932323790823] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_41, ⟨prime_41, ⟨prime_22932323790823, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_482468732110093471 : Nat.Prime 482468732110093471 :=
  certified 482468732110093471 24 59 [2, 3, 5, 7, 7, 17, 19, 31, 14627, 2240951] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_7, ⟨prime_17, ⟨prime_19, ⟨prime_31, ⟨prime_14627, ⟨prime_2240951, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_955910752783986067 : Nat.Prime 955910752783986067 :=
  certified 955910752783986067 2 60 [2, 3, 463, 298211, 1153882127] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_463, ⟨prime_298211, ⟨prime_1153882127, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1394875849291996441 : Nat.Prime 1394875849291996441 :=
  certified 1394875849291996441 14 61 [2, 2, 2, 3, 5, 1297, 8962193840221] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_1297, ⟨prime_8962193840221, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3075623604727535993 : Nat.Prime 3075623604727535993 :=
  certified 3075623604727535993 3 62 [2, 2, 2, 13, 149, 1087, 182592961921] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_13, ⟨prime_149, ⟨prime_1087, ⟨prime_182592961921, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6095035837865668961 : Nat.Prime 6095035837865668961 :=
  certified 6095035837865668961 6 63 [2, 2, 2, 2, 2, 5, 7, 83, 5659, 11586184889] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_7, ⟨prime_83, ⟨prime_5659, ⟨prime_11586184889, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6958810824928070981 : Nat.Prime 6958810824928070981 :=
  certified 6958810824928070981 2 63 [2, 2, 5, 1049, 29123, 11389205687] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_1049, ⟨prime_29123, ⟨prime_11389205687, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_8369255095751978647 : Nat.Prime 8369255095751978647 :=
  certified 8369255095751978647 6 63 [2, 3, 1394875849291996441] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_1394875849291996441, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_12520797188822394503 : Nat.Prime 12520797188822394503 :=
  certified 12520797188822394503 5 64 [2, 191, 28711087, 1141613203] (by decide) (by decide)
    ⟨prime_2, ⟨prime_191, ⟨prime_28711087, ⟨prime_1141613203, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_90366827037481675823 : Nat.Prime 90366827037481675823 :=
  certified 90366827037481675823 5 67 [2, 170065099, 265683045989] (by decide) (by decide)
    ⟨prime_2, ⟨prime_170065099, ⟨prime_265683045989, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_127654132789883268521 : Nat.Prime 127654132789883268521 :=
  certified 127654132789883268521 3 67 [2, 2, 2, 5, 7, 7, 19, 3427876820351323] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_7, ⟨prime_7, ⟨prime_19, ⟨prime_3427876820351323, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_358936051481571102883 : Nat.Prime 358936051481571102883 :=
  certified 358936051481571102883 2 69 [2, 3, 7, 5334559, 1602024921619] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_5334559, ⟨prime_1602024921619, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_368041410331291672883 : Nat.Prime 368041410331291672883 :=
  certified 368041410331291672883 2 69 [2, 43613, 4219400297288557] (by decide) (by decide)
    ⟨prime_2, ⟨prime_43613, ⟨prime_4219400297288557, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1121340345616083901163 : Nat.Prime 1121340345616083901163 :=
  certified 1121340345616083901163 2 70 [2, 59, 127, 823, 1321, 68825451199] (by decide) (by decide)
    ⟨prime_2, ⟨prime_59, ⟨prime_127, ⟨prime_823, ⟨prime_1321, ⟨prime_68825451199, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2022330671443333634429 : Nat.Prime 2022330671443333634429 :=
  certified 2022330671443333634429 3 71 [2, 2, 19, 29, 20270867, 45265597171] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_19, ⟨prime_29, ⟨prime_20270867, ⟨prime_45265597171, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2193640713333425526451 : Nat.Prime 2193640713333425526451 :=
  certified 2193640713333425526451 12 71 [2, 3, 5, 5, 7, 19, 701, 156857243918171] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_7, ⟨prime_19, ⟨prime_701, ⟨prime_156857243918171, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2608509549583653221689 : Nat.Prime 2608509549583653221689 :=
  certified 2608509549583653221689 33 72 [2, 2, 2, 3, 7, 13, 19, 223, 281891079629011] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_13, ⟨prime_19, ⟨prime_223, ⟨prime_281891079629011, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_17464484451155972724617 : Nat.Prime 17464484451155972724617 :=
  certified 17464484451155972724617 3 74 [2, 2, 2, 108956789, 20036021402893] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_108956789, ⟨prime_20036021402893, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_224268069123216780232601 : Nat.Prime 224268069123216780232601 :=
  certified 224268069123216780232601 3 78 [2, 2, 2, 5, 5, 1121340345616083901163] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_1121340345616083901163, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_252171167457207277136719 : Nat.Prime 252171167457207277136719 :=
  certified 252171167457207277136719 3 78 [2, 3, 3, 7, 19, 70890713, 1485873846619] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_7, ⟨prime_19, ⟨prime_70890713, ⟨prime_1485873846619, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_324030036366534750795979 : Nat.Prime 324030036366534750795979 :=
  certified 324030036366534750795979 2 79 [2, 3, 157837, 82402657, 4152254707] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_157837, ⟨prime_82402657, ⟨prime_4152254707, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_680326596773551089829367 : Nat.Prime 680326596773551089829367 :=
  certified 680326596773551089829367 5 80 [2, 7537913, 45126986526214291] (by decide) (by decide)
    ⟨prime_2, ⟨prime_7537913, ⟨prime_45126986526214291, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1111894495442760489354833 : Nat.Prime 1111894495442760489354833 :=
  certified 1111894495442760489354833 3 80 [2, 2, 2, 2, 7, 283, 3257, 3467, 88547, 35084369] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_7, ⟨prime_283, ⟨prime_3257, ⟨prime_3467, ⟨prime_88547, ⟨prime_35084369, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4465882352533707662070287 : Nat.Prime 4465882352533707662070287 :=
  certified 4465882352533707662070287 5 82 [2, 6221, 358936051481571102883] (by decide) (by decide)
    ⟨prime_2, ⟨prime_6221, ⟨prime_358936051481571102883, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_13019459920725349645828189 : Nat.Prime 13019459920725349645828189 :=
  certified 13019459920725349645828189 2 84 [2, 2, 3, 127, 131, 229, 284774582615688013] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_127, ⟨prime_131, ⟨prime_229, ⟨prime_284774582615688013, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_29295954711224721764402201 : Nat.Prime 29295954711224721764402201 :=
  certified 29295954711224721764402201 3 85 [2, 2, 2, 5, 5, 7, 19, 2857, 385492362923734631] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_7, ⟨prime_19, ⟨prime_2857, ⟨prime_385492362923734631, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_352983812559035624969159057 : Nat.Prime 352983812559035624969159057 :=
  certified 352983812559035624969159057 3 89 [2, 2, 2, 2, 271, 1109, 5021, 17123, 853815219293] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_271, ⟨prime_1109, ⟨prime_5021, ⟨prime_17123, ⟨prime_853815219293, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_410229408189345385837653607 : Nat.Prime 410229408189345385837653607 :=
  certified 410229408189345385837653607 6 89 [2, 3, 17, 497411, 22467317, 359881913119] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_17, ⟨prime_497411, ⟨prime_22467317, ⟨prime_359881913119, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_532656529084975036911722281 : Nat.Prime 532656529084975036911722281 :=
  certified 532656529084975036911722281 29 89 [2, 2, 2, 3, 3, 3, 5, 7, 13, 19, 3494417, 7648163, 10673249] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_13, ⟨prime_19, ⟨prime_3494417, ⟨prime_7648163, ⟨prime_10673249, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_930507731557590226767593761 : Nat.Prime 930507731557590226767593761 :=
  certified 930507731557590226767593761 7 90 [2, 2, 2, 2, 2, 3, 3, 5, 37, 17464484451155972724617] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_37, ⟨prime_17464484451155972724617, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5489716876121831747985476219 : Nat.Prime 5489716876121831747985476219 :=
  certified 5489716876121831747985476219 2 93 [2, 43, 197, 324030036366534750795979] (by decide) (by decide)
    ⟨prime_2, ⟨prime_43, ⟨prime_197, ⟨prime_324030036366534750795979, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_15688588095182967088971359629 : Nat.Prime 15688588095182967088971359629 :=
  certified 15688588095182967088971359629 2 94 [2, 2, 3, 3, 113, 42677, 90366827037481675823] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_113, ⟨prime_42677, ⟨prime_90366827037481675823, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_956734616715046328502480330601 : Nat.Prime 956734616715046328502480330601 :=
  certified 956734616715046328502480330601 13 100 [2, 2, 2, 3, 5, 5, 11, 17, 19, 41, 3559, 3075623604727535993] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_11, ⟨prime_17, ⟨prime_19, ⟨prime_41, ⟨prime_3559, ⟨prime_3075623604727535993, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_44566024170973871368464275116992799 : Nat.Prime 44566024170973871368464275116992799 :=
  certified 44566024170973871368464275116992799 3 116 [2, 3, 3, 23, 37, 232364535787, 12520797188822394503] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_23, ⟨prime_37, ⟨prime_232364535787, ⟨prime_12520797188822394503, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_132504174752329911367595489255581841 : Nat.Prime 132504174752329911367595489255581841 :=
  certified 132504174752329911367595489255581841 3 117 [2, 2, 2, 2, 5, 7, 19, 2861, 4553577463, 955910752783986067] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_7, ⟨prime_19, ⟨prime_2861, ⟨prime_4553577463, ⟨prime_955910752783986067, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_247271174405139703098923335140718121 : Nat.Prime 247271174405139703098923335140718121 :=
  certified 247271174405139703098923335140718121 6 118 [2, 2, 2, 5, 15069079, 410229408189345385837653607] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_15069079, ⟨prime_410229408189345385837653607, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_653745898640081439497994347696773261 : Nat.Prime 653745898640081439497994347696773261 :=
  certified 653745898640081439497994347696773261 14 119 [2, 2, 3, 5, 7, 19, 14923, 5489716876121831747985476219] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_19, ⟨prime_14923, ⟨prime_5489716876121831747985476219, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_36395315073993703072805877343849459561 : Nat.Prime 36395315073993703072805877343849459561 :=
  certified 36395315073993703072805877343849459561 41 125 [2, 2, 2, 3, 3, 3, 5, 7, 11, 19, 2752267212187, 8369255095751978647] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_11, ⟨prime_19, ⟨prime_2752267212187, ⟨prime_8369255095751978647, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_121350293508255150886076715657270663061 : Nat.Prime 121350293508255150886076715657270663061 :=
  certified 121350293508255150886076715657270663061 11 127 [2, 2, 3, 3, 5, 7, 17, 19, 22902073, 13019459920725349645828189] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_17, ⟨prime_19, ⟨prime_22902073, ⟨prime_13019459920725349645828189, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_137030269539114363504274873169252098687 : Nat.Prime 137030269539114363504274873169252098687 :=
  certified 137030269539114363504274873169252098687 3 127 [2, 3, 164821, 617853161, 224268069123216780232601] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_164821, ⟨prime_617853161, ⟨prime_224268069123216780232601, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_775405377062528509427936710606993186433 : Nat.Prime 775405377062528509427936710606993186433 :=
  certified 775405377062528509427936710606993186433 3 130 [2, 2, 2, 2, 2, 2, 2, 17161847917, 352983812559035624969159057] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_17161847917, ⟨prime_352983812559035624969159057, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3353743906717460988849938276320562823821 : Nat.Prime 3353743906717460988849938276320562823821 :=
  certified 3353743906717460988849938276320562823821 2 132 [2, 2, 5, 47, 1789517, 2804257, 3764947237, 188838050247401] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_47, ⟨prime_1789517, ⟨prime_2804257, ⟨prime_3764947237, ⟨prime_188838050247401, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_8228672565068555947268935981252735539241 : Nat.Prime 8228672565068555947268935981252735539241 :=
  certified 8228672565068555947268935981252735539241 14 133 [2, 2, 2, 3, 3, 3, 3, 5, 37, 83, 102689519, 59580698393, 135167800033993] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_37, ⟨prime_83, ⟨prime_102689519, ⟨prime_59580698393, ⟨prime_135167800033993, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_19230305469787589277299037447438547820519 : Nat.Prime 19230305469787589277299037447438547820519 :=
  certified 19230305469787589277299037447438547820519 7 134 [2, 13, 1050961, 11569457, 66881211191, 909513456992249] (by decide) (by decide)
    ⟨prime_2, ⟨prime_13, ⟨prime_1050961, ⟨prime_11569457, ⟨prime_66881211191, ⟨prime_909513456992249, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1059009573400125529504166094598642626708730201 : Nat.Prime 1059009573400125529504166094598642626708730201 :=
  certified 1059009573400125529504166094598642626708730201 46 150 [2, 2, 2, 3, 5, 5, 7, 7, 11, 17, 19, 41, 247271174405139703098923335140718121] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_7, ⟨prime_7, ⟨prime_11, ⟨prime_17, ⟨prime_19, ⟨prime_41, ⟨prime_247271174405139703098923335140718121, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_148967700152315853216126289338238353460371874412131 : Nat.Prime 148967700152315853216126289338238353460371874412131 :=
  certified 148967700152315853216126289338238353460371874412131 10 167 [2, 3, 5, 1111894495442760489354833, 4465882352533707662070287] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_1111894495442760489354833, ⟨prime_4465882352533707662070287, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_7567021374058106659359186728103381991913687518709153 : Nat.Prime 7567021374058106659359186728103381991913687518709153 :=
  certified 7567021374058106659359186728103381991913687518709153 3 173 [2, 2, 2, 2, 2, 16803036989, 6958810824928070981, 2022330671443333634429] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_16803036989, ⟨prime_6958810824928070981, ⟨prime_2022330671443333634429, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_18373514800181277346853688764481080210506124730440041 : Nat.Prime 18373514800181277346853688764481080210506124730440041 :=
  certified 18373514800181277346853688764481080210506124730440041 13 174 [2, 2, 2, 3, 3, 3, 5, 7, 19, 19, 23, 377491, 775405377062528509427936710606993186433] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_19, ⟨prime_19, ⟨prime_23, ⟨prime_377491, ⟨prime_775405377062528509427936710606993186433, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_478286741180953486215177580426915868198699228119231597 : Nat.Prime 478286741180953486215177580426915868198699228119231597 :=
  certified 478286741180953486215177580426915868198699228119231597 2 179 [2, 2, 3, 13, 29311, 5439349, 19230305469787589277299037447438547820519] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_13, ⟨prime_29311, ⟨prime_5439349, ⟨prime_19230305469787589277299037447438547820519, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_929967340482033846923210210831820066103506705843823801 : Nat.Prime 929967340482033846923210210831820066103506705843823801 :=
  certified 929967340482033846923210210831820066103506705843823801 22 180 [2, 2, 2, 3, 5, 5, 7, 19, 19, 211, 14153, 42314873, 51333367, 347187164531, 272347748226293] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_5, ⟨prime_7, ⟨prime_19, ⟨prime_19, ⟨prime_211, ⟨prime_14153, ⟨prime_42314873, ⟨prime_51333367, ⟨prime_347187164531, ⟨prime_272347748226293, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6357090040121444945398435017501490775898013024840848765241 : Nat.Prime 6357090040121444945398435017501490775898013024840848765241 :=
  certified 6357090040121444945398435017501490775898013024840848765241 39 193 [2, 2, 2, 3, 5, 7, 19, 383, 1319, 17432400827, 425946595127, 360761593091, 294339979937723] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_19, ⟨prime_383, ⟨prime_1319, ⟨prime_17432400827, ⟨prime_425946595127, ⟨prime_360761593091, ⟨prime_294339979937723, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_32262303722684471772546099435072748846707694096996879136819 : Nat.Prime 32262303722684471772546099435072748846707694096996879136819 :=
  certified 32262303722684471772546099435072748846707694096996879136819 2 195 [2, 7, 434803, 1580319544249, 3353743906717460988849938276320562823821] (by decide) (by decide)
    ⟨prime_2, ⟨prime_7, ⟨prime_434803, ⟨prime_1580319544249, ⟨prime_3353743906717460988849938276320562823821, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2898359275327973923551652568173005670528366323255498278750161 : Nat.Prime 2898359275327973923551652568173005670528366323255498278750161 :=
  certified 2898359275327973923551652568173005670528366323255498278750161 13 201 [2, 2, 2, 2, 3, 5, 7, 19, 609533, 148967700152315853216126289338238353460371874412131] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_19, ⟨prime_609533, ⟨prime_148967700152315853216126289338238353460371874412131, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_129989700139273612116414419495592357123801363415054253843046721 : Nat.Prime 129989700139273612116414419495592357123801363415054253843046721 :=
  certified 129989700139273612116414419495592357123801363415054253843046721 11 207 [2, 2, 2, 2, 2, 2, 3, 5, 7, 19, 83, 1621, 7567021374058106659359186728103381991913687518709153] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_19, ⟨prime_83, ⟨prime_1621, ⟨prime_7567021374058106659359186728103381991913687518709153, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3542562803359306968528223771202195633542893296819842168040162903 : Nat.Prime 3542562803359306968528223771202195633542893296819842168040162903 :=
  certified 3542562803359306968528223771202195633542893296819842168040162903 5 212 [2, 19, 680326596773551089829367, 137030269539114363504274873169252098687] (by decide) (by decide)
    ⟨prime_2, ⟨prime_19, ⟨prime_680326596773551089829367, ⟨prime_137030269539114363504274873169252098687, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_13086707211705234218025732160204826818307458871850393119142588763 : Nat.Prime 13086707211705234218025732160204826818307458871850393119142588763 :=
  certified 13086707211705234218025732160204826818307458871850393119142588763 2 213 [2, 3, 17, 23, 11663101, 478286741180953486215177580426915868198699228119231597] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_17, ⟨prime_23, ⟨prime_11663101, ⟨prime_478286741180953486215177580426915868198699228119231597, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_105988422783602580639923894897223164339269362077290151041692696291971347276861 : Nat.Prime 105988422783602580639923894897223164339269362077290151041692696291971347276861 :=
  certified 105988422783602580639923894897223164339269362077290151041692696291971347276861 2 256 [2, 2, 3, 5, 7, 19, 1613, 629203, 13086707211705234218025732160204826818307458871850393119142588763] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_19, ⟨prime_1613, ⟨prime_629203, ⟨prime_13086707211705234218025732160204826818307458871850393119142588763, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1012299988213769450175559440307123237119636734024667706723845823400122209091140688160303 : Nat.Prime 1012299988213769450175559440307123237119636734024667706723845823400122209091140688160303 :=
  certified 1012299988213769450175559440307123237119636734024667706723845823400122209091140688160303 5 290 [2, 15688588095182967088971359629, 32262303722684471772546099435072748846707694096996879136819] (by decide +kernel) (by decide)
    ⟨prime_2, ⟨prime_15688588095182967088971359629, ⟨prime_32262303722684471772546099435072748846707694096996879136819, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)
private def value : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: tail => p^e * value tail

private def carries (n p : ℕ) : ℕ :=
  ((Finset.Ico 1 (Nat.log p (n+n)+1)).filter (fun j => p^j ≤ n%p^j+n%p^j)).card

private def primes : List (ℕ × ℕ) → Prop
  | [] => True
  | (p,_) :: tail => p.Prime ∧ primes tail

private def checked (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,e) :: tail =>
    decide (e ≤ carries n p) &&
      decide ((p^e).Coprime (value tail)) && checked n tail

private theorem dvd_of_checked (n : ℕ) (f : List (ℕ × ℕ)) :
    primes f → checked n f = true → value f ∣ n.centralBinom := by
  induction f with
  | nil => simp [value]
  | cons pe tail ih =>
    obtain ⟨p,e⟩ := pe
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq, value]
    rintro ⟨hp,hps⟩ ⟨⟨he,hcop⟩,ht⟩
    apply hcop.mul_dvd_of_dvd_of_dvd _ (ih hps ht)
    apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose hp (show n ≤ n+n by omega) (Nat.lt_succ_self _)]
    simpa [carries] using he


def n : ℕ := 89858989914035330009919381623472897338016014811533983788140567645619138520313452482262764205839150935203822639904686209099323668639545339035185129645115597743215813748754197367661495406392511282581727464207587584478755894700458548766795787035427996371859657996828283222137586126

private def factors : List (ℕ × ℕ) := [
  (2, 7),
  (3, 5),
  (5, 4),
  (7, 1),
  (11, 2),
  (13, 2),
  (17, 1),
  (19, 1),
  (29, 2),
  (31, 1),
  (37, 2),
  (41, 1),
  (47, 1),
  (61, 1),
  (71, 2),
  (73, 1),
  (107, 1),
  (113, 2),
  (149, 1),
  (191, 2),
  (211, 1),
  (229, 1),
  (281, 1),
  (421, 1),
  (443, 1),
  (571, 1),
  (761, 2),
  (797, 1),
  (911, 2),
  (1327, 1),
  (1999, 1),
  (2221, 1),
  (2281, 1),
  (3457, 2),
  (4441, 1),
  (4561, 1),
  (9349, 2),
  (11987, 1),
  (12653, 1),
  (21211, 1),
  (28729, 1),
  (29641, 2),
  (32491, 1),
  (39901, 1),
  (41611, 2),
  (42293, 2),
  (54833, 1),
  (95419, 1),
  (97607, 1),
  (141961, 2),
  (146521, 1),
  (519499, 1),
  (767131, 1),
  (844489, 1),
  (978347, 1),
  (1121101, 1),
  (2069101, 1),
  (6464041, 1),
  (7123481, 2),
  (8524801, 1),
  (14430049, 1),
  (14678641, 1),
  (29134601, 1),
  (35761381, 1),
  (51734341, 2),
  (54018521, 1),
  (55927129, 1),
  (57495901, 1),
  (67735001, 2),
  (87382901, 2),
  (88737601, 1),
  (119130001, 1),
  (186313849, 1),
  (198187291, 1),
  (411677941, 1),
  (748787341, 2),
  (782747561, 1),
  (1655770201, 2),
  (3336915203, 1),
  (6202401259, 1),
  (6870470209, 1),
  (7881555169, 1),
  (8288823481, 1),
  (8336942267, 1),
  (10694421739, 2),
  (12081384841, 1),
  (12317523121, 1),
  (81143477963, 1),
  (133862559361, 1),
  (245329617161, 1),
  (561434197549, 1),
  (2152958650459, 2),
  (88397607256141, 1),
  (124134848933957, 1),
  (174795553490801, 1),
  (351301301942501, 2),
  (1459000305513721, 1),
  (2319746723034511, 1),
  (10341247759646081, 1),
  (88206892917077483, 1),
  (99194853094755497, 1),
  (482468732110093471, 1),
  (6095035837865668961, 1),
  (127654132789883268521, 2),
  (368041410331291672883, 1),
  (2193640713333425526451, 1),
  (2608509549583653221689, 1),
  (252171167457207277136719, 1),
  (29295954711224721764402201, 1),
  (532656529084975036911722281, 1),
  (930507731557590226767593761, 1),
  (956734616715046328502480330601, 1),
  (44566024170973871368464275116992799, 1),
  (132504174752329911367595489255581841, 1),
  (653745898640081439497994347696773261, 2),
  (36395315073993703072805877343849459561, 1),
  (121350293508255150886076715657270663061, 2),
  (8228672565068555947268935981252735539241, 1),
  (1059009573400125529504166094598642626708730201, 1),
  (18373514800181277346853688764481080210506124730440041, 1),
  (929967340482033846923210210831820066103506705843823801, 2),
  (6357090040121444945398435017501490775898013024840848765241, 1),
  (2898359275327973923551652568173005670528366323255498278750161, 1),
  (129989700139273612116414419495592357123801363415054253843046721, 1),
  (3542562803359306968528223771202195633542893296819842168040162903, 1),
  (105988422783602580639923894897223164339269362077290151041692696291971347276861, 1),
  (1012299988213769450175559440307123237119636734024667706723845823400122209091140688160303, 1)]

private theorem prime_factors : primes factors :=
  ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_11, ⟨prime_13, ⟨prime_17, ⟨prime_19, ⟨prime_29, ⟨prime_31, ⟨prime_37, ⟨prime_41, ⟨prime_47, ⟨prime_61, ⟨prime_71, ⟨prime_73, ⟨prime_107, ⟨prime_113, ⟨prime_149, ⟨prime_191, ⟨prime_211, ⟨prime_229, ⟨prime_281, ⟨prime_421, ⟨prime_443, ⟨prime_571, ⟨prime_761, ⟨prime_797, ⟨prime_911, ⟨prime_1327, ⟨prime_1999, ⟨prime_2221, ⟨prime_2281, ⟨prime_3457, ⟨prime_4441, ⟨prime_4561, ⟨prime_9349, ⟨prime_11987, ⟨prime_12653, ⟨prime_21211, ⟨prime_28729, ⟨prime_29641, ⟨prime_32491, ⟨prime_39901, ⟨prime_41611, ⟨prime_42293, ⟨prime_54833, ⟨prime_95419, ⟨prime_97607, ⟨prime_141961, ⟨prime_146521, ⟨prime_519499, ⟨prime_767131, ⟨prime_844489, ⟨prime_978347, ⟨prime_1121101, ⟨prime_2069101, ⟨prime_6464041, ⟨prime_7123481, ⟨prime_8524801, ⟨prime_14430049, ⟨prime_14678641, ⟨prime_29134601, ⟨prime_35761381, ⟨prime_51734341, ⟨prime_54018521, ⟨prime_55927129, ⟨prime_57495901, ⟨prime_67735001, ⟨prime_87382901, ⟨prime_88737601, ⟨prime_119130001, ⟨prime_186313849, ⟨prime_198187291, ⟨prime_411677941, ⟨prime_748787341, ⟨prime_782747561, ⟨prime_1655770201, ⟨prime_3336915203, ⟨prime_6202401259, ⟨prime_6870470209, ⟨prime_7881555169, ⟨prime_8288823481, ⟨prime_8336942267, ⟨prime_10694421739, ⟨prime_12081384841, ⟨prime_12317523121, ⟨prime_81143477963, ⟨prime_133862559361, ⟨prime_245329617161, ⟨prime_561434197549, ⟨prime_2152958650459, ⟨prime_88397607256141, ⟨prime_124134848933957, ⟨prime_174795553490801, ⟨prime_351301301942501, ⟨prime_1459000305513721, ⟨prime_2319746723034511, ⟨prime_10341247759646081, ⟨prime_88206892917077483, ⟨prime_99194853094755497, ⟨prime_482468732110093471, ⟨prime_6095035837865668961, ⟨prime_127654132789883268521, ⟨prime_368041410331291672883, ⟨prime_2193640713333425526451, ⟨prime_2608509549583653221689, ⟨prime_252171167457207277136719, ⟨prime_29295954711224721764402201, ⟨prime_532656529084975036911722281, ⟨prime_930507731557590226767593761, ⟨prime_956734616715046328502480330601, ⟨prime_44566024170973871368464275116992799, ⟨prime_132504174752329911367595489255581841, ⟨prime_653745898640081439497994347696773261, ⟨prime_36395315073993703072805877343849459561, ⟨prime_121350293508255150886076715657270663061, ⟨prime_8228672565068555947268935981252735539241, ⟨prime_1059009573400125529504166094598642626708730201, ⟨prime_18373514800181277346853688764481080210506124730440041, ⟨prime_929967340482033846923210210831820066103506705843823801, ⟨prime_6357090040121444945398435017501490775898013024840848765241, ⟨prime_2898359275327973923551652568173005670528366323255498278750161, ⟨prime_129989700139273612116414419495592357123801363415054253843046721, ⟨prime_3542562803359306968528223771202195633542893296819842168040162903, ⟨prime_105988422783602580639923894897223164339269362077290151041692696291971347276861, ⟨prime_1012299988213769450175559440307123237119636734024667706723845823400122209091140688160303, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem orbit_index : n = 2*Nat.fib 1331 - Nat.fib 1330 + 3 := by norm_num [n]

theorem seven_consecutive : n.descFactorial 7 ∣ n.centralBinom := by
  rw [show n.descFactorial 7 = value factors by decide +kernel]
  exact dvd_of_checked n factors prime_factors (by decide +kernel)

#print axioms orbit_index
#print axioms seven_consecutive
end Erdos396FibonacciWitness
