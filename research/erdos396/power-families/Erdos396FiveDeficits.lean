import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-! Lucas and Kummer certificates for five isolated prime deficits in four consecutive factors. -/

namespace Erdos396FiveDeficits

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
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_163 : Nat.Prime 163 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_191 : Nat.Prime 191 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_223 : Nat.Prime 223 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_233 : Nat.Prime 233 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_401 : Nat.Prime 401 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_479 : Nat.Prime 479 := by norm_num
private theorem prime_487 : Nat.Prime 487 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_503 : Nat.Prime 503 := by norm_num
private theorem prime_547 : Nat.Prime 547 := by norm_num
private theorem prime_557 : Nat.Prime 557 := by norm_num
private theorem prime_563 : Nat.Prime 563 := by norm_num
private theorem prime_569 : Nat.Prime 569 := by norm_num
private theorem prime_571 : Nat.Prime 571 := by norm_num
private theorem prime_587 : Nat.Prime 587 := by norm_num
private theorem prime_599 : Nat.Prime 599 := by norm_num
private theorem prime_601 : Nat.Prime 601 := by norm_num
private theorem prime_613 : Nat.Prime 613 := by norm_num
private theorem prime_653 : Nat.Prime 653 := by norm_num
private theorem prime_673 : Nat.Prime 673 := by norm_num
private theorem prime_733 : Nat.Prime 733 := by norm_num
private theorem prime_739 : Nat.Prime 739 := by norm_num
private theorem prime_751 : Nat.Prime 751 := by norm_num
private theorem prime_757 : Nat.Prime 757 := by norm_num
private theorem prime_773 : Nat.Prime 773 := by norm_num
private theorem prime_787 : Nat.Prime 787 := by norm_num
private theorem prime_797 : Nat.Prime 797 := by norm_num
private theorem prime_811 : Nat.Prime 811 := by norm_num
private theorem prime_829 : Nat.Prime 829 := by norm_num
private theorem prime_859 : Nat.Prime 859 := by norm_num
private theorem prime_877 : Nat.Prime 877 := by norm_num
private theorem prime_887 : Nat.Prime 887 := by norm_num
private theorem prime_911 : Nat.Prime 911 := by norm_num
private theorem prime_919 : Nat.Prime 919 := by norm_num
private theorem prime_971 : Nat.Prime 971 := by norm_num
private theorem prime_991 : Nat.Prime 991 := by norm_num

private theorem prime_1013 : Nat.Prime 1013 :=
  certified 1013 3 10 [2, 2, 11, 23] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_11, prime_23, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1021 : Nat.Prime 1021 :=
  certified 1021 10 10 [2, 2, 3, 5, 17] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_5, prime_17, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1031 : Nat.Prime 1031 :=
  certified 1031 14 11 [2, 5, 103] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_103, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1033 : Nat.Prime 1033 :=
  certified 1033 5 11 [2, 2, 2, 3, 43] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_3, prime_43, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1049 : Nat.Prime 1049 :=
  certified 1049 3 11 [2, 2, 2, 131] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_131, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1061 : Nat.Prime 1061 :=
  certified 1061 2 11 [2, 2, 5, 53] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_53, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1063 : Nat.Prime 1063 :=
  certified 1063 3 11 [2, 3, 3, 59] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_59, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1087 : Nat.Prime 1087 :=
  certified 1087 3 11 [2, 3, 181] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_181, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1091 : Nat.Prime 1091 :=
  certified 1091 2 11 [2, 5, 109] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_109, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1193 : Nat.Prime 1193 :=
  certified 1193 3 11 [2, 2, 2, 149] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_149, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1213 : Nat.Prime 1213 :=
  certified 1213 2 11 [2, 2, 3, 101] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_101, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1217 : Nat.Prime 1217 :=
  certified 1217 3 11 [2, 2, 2, 2, 2, 2, 19] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_19, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1229 : Nat.Prime 1229 :=
  certified 1229 2 11 [2, 2, 307] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_307, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1231 : Nat.Prime 1231 :=
  certified 1231 3 11 [2, 3, 5, 41] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_5, prime_41, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1249 : Nat.Prime 1249 :=
  certified 1249 7 11 [2, 2, 2, 2, 2, 3, 13] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_13, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1289 : Nat.Prime 1289 :=
  certified 1289 6 11 [2, 2, 2, 7, 23] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_7, prime_23, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1301 : Nat.Prime 1301 :=
  certified 1301 2 11 [2, 2, 5, 5, 13] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_5, prime_13, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1303 : Nat.Prime 1303 :=
  certified 1303 6 11 [2, 3, 7, 31] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_7, prime_31, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1307 : Nat.Prime 1307 :=
  certified 1307 2 11 [2, 653] (by decide) (by decide)
    ⟨prime_2, prime_653, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1381 : Nat.Prime 1381 :=
  certified 1381 2 11 [2, 2, 3, 5, 23] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_5, prime_23, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1433 : Nat.Prime 1433 :=
  certified 1433 3 11 [2, 2, 2, 179] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_179, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1459 : Nat.Prime 1459 :=
  certified 1459 3 11 [2, 3, 3, 3, 3, 3, 3] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1511 : Nat.Prime 1511 :=
  certified 1511 11 11 [2, 5, 151] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_151, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1709 : Nat.Prime 1709 :=
  certified 1709 3 11 [2, 2, 7, 61] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_7, prime_61, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1733 : Nat.Prime 1733 :=
  certified 1733 2 11 [2, 2, 433] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_433, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1777 : Nat.Prime 1777 :=
  certified 1777 5 11 [2, 2, 2, 2, 3, 37] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_37, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1787 : Nat.Prime 1787 :=
  certified 1787 2 11 [2, 19, 47] (by decide) (by decide)
    ⟨prime_2, prime_19, prime_47, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1877 : Nat.Prime 1877 :=
  certified 1877 2 11 [2, 2, 7, 67] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_7, prime_67, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1901 : Nat.Prime 1901 :=
  certified 1901 2 11 [2, 2, 5, 5, 19] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_5, prime_19, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1951 : Nat.Prime 1951 :=
  certified 1951 3 11 [2, 3, 5, 5, 13] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_5, prime_5, prime_13, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1973 : Nat.Prime 1973 :=
  certified 1973 2 11 [2, 2, 17, 29] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_17, prime_29, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2069 : Nat.Prime 2069 :=
  certified 2069 2 12 [2, 2, 11, 47] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_11, prime_47, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2113 : Nat.Prime 2113 :=
  certified 2113 5 12 [2, 2, 2, 2, 2, 2, 3, 11] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_11, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2221 : Nat.Prime 2221 :=
  certified 2221 2 12 [2, 2, 3, 5, 37] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_5, prime_37, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2269 : Nat.Prime 2269 :=
  certified 2269 2 12 [2, 2, 3, 3, 3, 3, 7] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_3, prime_7, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2297 : Nat.Prime 2297 :=
  certified 2297 5 12 [2, 2, 2, 7, 41] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_7, prime_41, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2351 : Nat.Prime 2351 :=
  certified 2351 13 12 [2, 5, 5, 47] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_5, prime_47, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2389 : Nat.Prime 2389 :=
  certified 2389 2 12 [2, 2, 3, 199] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_199, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2543 : Nat.Prime 2543 :=
  certified 2543 5 12 [2, 31, 41] (by decide) (by decide)
    ⟨prime_2, prime_31, prime_41, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2551 : Nat.Prime 2551 :=
  certified 2551 6 12 [2, 3, 5, 5, 17] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_5, prime_5, prime_17, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2557 : Nat.Prime 2557 :=
  certified 2557 2 12 [2, 2, 3, 3, 71] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_3, prime_71, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2609 : Nat.Prime 2609 :=
  certified 2609 3 12 [2, 2, 2, 2, 163] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_163, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2633 : Nat.Prime 2633 :=
  certified 2633 3 12 [2, 2, 2, 7, 47] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_7, prime_47, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2647 : Nat.Prime 2647 :=
  certified 2647 3 12 [2, 3, 3, 3, 7, 7] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_3, prime_7, prime_7, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2707 : Nat.Prime 2707 :=
  certified 2707 2 12 [2, 3, 11, 41] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_11, prime_41, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2741 : Nat.Prime 2741 :=
  certified 2741 2 12 [2, 2, 5, 137] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_137, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3023 : Nat.Prime 3023 :=
  certified 3023 5 12 [2, 1511] (by decide) (by decide)
    ⟨prime_2, prime_1511, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3037 : Nat.Prime 3037 :=
  certified 3037 2 12 [2, 2, 3, 11, 23] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_11, prime_23, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3079 : Nat.Prime 3079 :=
  certified 3079 6 12 [2, 3, 3, 3, 3, 19] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_3, prime_3, prime_19, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3259 : Nat.Prime 3259 :=
  certified 3259 3 12 [2, 3, 3, 181] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_181, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3461 : Nat.Prime 3461 :=
  certified 3461 2 12 [2, 2, 5, 173] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_173, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3467 : Nat.Prime 3467 :=
  certified 3467 2 12 [2, 1733] (by decide) (by decide)
    ⟨prime_2, prime_1733, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3581 : Nat.Prime 3581 :=
  certified 3581 2 12 [2, 2, 5, 179] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_179, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3607 : Nat.Prime 3607 :=
  certified 3607 5 12 [2, 3, 601] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_601, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3631 : Nat.Prime 3631 :=
  certified 3631 15 12 [2, 3, 5, 11, 11] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_5, prime_11, prime_11, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3821 : Nat.Prime 3821 :=
  certified 3821 3 12 [2, 2, 5, 191] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_191, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3823 : Nat.Prime 3823 :=
  certified 3823 3 12 [2, 3, 7, 7, 13] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_7, prime_7, prime_13, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3853 : Nat.Prime 3853 :=
  certified 3853 2 12 [2, 2, 3, 3, 107] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_3, prime_107, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3917 : Nat.Prime 3917 :=
  certified 3917 2 12 [2, 2, 11, 89] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_11, prime_89, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3923 : Nat.Prime 3923 :=
  certified 3923 2 12 [2, 37, 53] (by decide) (by decide)
    ⟨prime_2, prime_37, prime_53, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4021 : Nat.Prime 4021 :=
  certified 4021 2 12 [2, 2, 3, 5, 67] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_5, prime_67, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4093 : Nat.Prime 4093 :=
  certified 4093 2 12 [2, 2, 3, 11, 31] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_11, prime_31, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4241 : Nat.Prime 4241 :=
  certified 4241 3 13 [2, 2, 2, 2, 5, 53] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_5, prime_53, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4391 : Nat.Prime 4391 :=
  certified 4391 14 13 [2, 5, 439] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_439, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4421 : Nat.Prime 4421 :=
  certified 4421 3 13 [2, 2, 5, 13, 17] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_13, prime_17, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4703 : Nat.Prime 4703 :=
  certified 4703 5 13 [2, 2351] (by decide) (by decide)
    ⟨prime_2, prime_2351, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4801 : Nat.Prime 4801 :=
  certified 4801 7 13 [2, 2, 2, 2, 2, 2, 3, 5, 5] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_5, prime_5, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4831 : Nat.Prime 4831 :=
  certified 4831 3 13 [2, 3, 5, 7, 23] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_5, prime_7, prime_23, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4931 : Nat.Prime 4931 :=
  certified 4931 6 13 [2, 5, 17, 29] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_17, prime_29, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4951 : Nat.Prime 4951 :=
  certified 4951 6 13 [2, 3, 3, 5, 5, 11] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_5, prime_5, prime_11, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4999 : Nat.Prime 4999 :=
  certified 4999 3 13 [2, 3, 7, 7, 17] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_7, prime_7, prime_17, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5023 : Nat.Prime 5023 :=
  certified 5023 3 13 [2, 3, 3, 3, 3, 31] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_3, prime_3, prime_31, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5197 : Nat.Prime 5197 :=
  certified 5197 7 13 [2, 2, 3, 433] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_433, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5279 : Nat.Prime 5279 :=
  certified 5279 7 13 [2, 7, 13, 29] (by decide) (by decide)
    ⟨prime_2, prime_7, prime_13, prime_29, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5437 : Nat.Prime 5437 :=
  certified 5437 5 13 [2, 2, 3, 3, 151] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_3, prime_151, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5483 : Nat.Prime 5483 :=
  certified 5483 2 13 [2, 2741] (by decide) (by decide)
    ⟨prime_2, prime_2741, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5669 : Nat.Prime 5669 :=
  certified 5669 3 13 [2, 2, 13, 109] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_13, prime_109, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5981 : Nat.Prime 5981 :=
  certified 5981 3 13 [2, 2, 5, 13, 23] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_13, prime_23, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6073 : Nat.Prime 6073 :=
  certified 6073 10 13 [2, 2, 2, 3, 11, 23] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_3, prime_11, prime_23, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6131 : Nat.Prime 6131 :=
  certified 6131 2 13 [2, 5, 613] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_613, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6221 : Nat.Prime 6221 :=
  certified 6221 3 13 [2, 2, 5, 311] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_311, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6359 : Nat.Prime 6359 :=
  certified 6359 13 13 [2, 11, 17, 17] (by decide) (by decide)
    ⟨prime_2, prime_11, prime_17, prime_17, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6547 : Nat.Prime 6547 :=
  certified 6547 2 13 [2, 3, 1091] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_1091, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6551 : Nat.Prime 6551 :=
  certified 6551 17 13 [2, 5, 5, 131] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_5, prime_131, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6637 : Nat.Prime 6637 :=
  certified 6637 2 13 [2, 2, 3, 7, 79] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_7, prime_79, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6883 : Nat.Prime 6883 :=
  certified 6883 2 13 [2, 3, 31, 37] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_31, prime_37, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_7193 : Nat.Prime 7193 :=
  certified 7193 3 13 [2, 2, 2, 29, 31] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_29, prime_31, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_7507 : Nat.Prime 7507 :=
  certified 7507 2 13 [2, 3, 3, 3, 139] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_3, prime_139, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_7603 : Nat.Prime 7603 :=
  certified 7603 2 13 [2, 3, 7, 181] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_7, prime_181, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_8209 : Nat.Prime 8209 :=
  certified 8209 7 14 [2, 2, 2, 2, 3, 3, 3, 19] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_3, prime_19, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_8377 : Nat.Prime 8377 :=
  certified 8377 5 14 [2, 2, 2, 3, 349] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_3, prime_349, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_8689 : Nat.Prime 8689 :=
  certified 8689 13 14 [2, 2, 2, 2, 3, 181] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_181, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_8893 : Nat.Prime 8893 :=
  certified 8893 5 14 [2, 2, 3, 3, 13, 19] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_3, prime_13, prime_19, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_8971 : Nat.Prime 8971 :=
  certified 8971 2 14 [2, 3, 5, 13, 23] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_5, prime_13, prime_23, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_9283 : Nat.Prime 9283 :=
  certified 9283 2 14 [2, 3, 7, 13, 17] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_7, prime_13, prime_17, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_10177 : Nat.Prime 10177 :=
  certified 10177 7 14 [2, 2, 2, 2, 2, 2, 3, 53] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_53, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_10831 : Nat.Prime 10831 :=
  certified 10831 7 14 [2, 3, 5, 19, 19] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_5, prime_19, prime_19, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_10957 : Nat.Prime 10957 :=
  certified 10957 5 14 [2, 2, 3, 11, 83] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_11, prime_83, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_11059 : Nat.Prime 11059 :=
  certified 11059 10 14 [2, 3, 19, 97] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_19, prime_97, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_12263 : Nat.Prime 12263 :=
  certified 12263 5 14 [2, 6131] (by decide) (by decide)
    ⟨prime_2, prime_6131, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_12757 : Nat.Prime 12757 :=
  certified 12757 2 14 [2, 2, 3, 1063] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_1063, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_13103 : Nat.Prime 13103 :=
  certified 13103 5 14 [2, 6551] (by decide) (by decide)
    ⟨prime_2, prime_6551, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_13879 : Nat.Prime 13879 :=
  certified 13879 6 14 [2, 3, 3, 3, 257] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_3, prime_257, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_14197 : Nat.Prime 14197 :=
  certified 14197 11 14 [2, 2, 3, 7, 13, 13] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_7, prime_13, prime_13, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_14369 : Nat.Prime 14369 :=
  certified 14369 3 14 [2, 2, 2, 2, 2, 449] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_449, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_15739 : Nat.Prime 15739 :=
  certified 15739 2 14 [2, 3, 43, 61] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_43, prime_61, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_15887 : Nat.Prime 15887 :=
  certified 15887 5 14 [2, 13, 13, 47] (by decide) (by decide)
    ⟨prime_2, prime_13, prime_13, prime_47, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_16831 : Nat.Prime 16831 :=
  certified 16831 6 15 [2, 3, 3, 5, 11, 17] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_5, prime_11, prime_17, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_16987 : Nat.Prime 16987 :=
  certified 16987 3 15 [2, 3, 19, 149] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_19, prime_149, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_17291 : Nat.Prime 17291 :=
  certified 17291 6 15 [2, 5, 7, 13, 19] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_7, prime_13, prime_19, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_18233 : Nat.Prime 18233 :=
  certified 18233 3 15 [2, 2, 2, 43, 53] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_43, prime_53, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_19891 : Nat.Prime 19891 :=
  certified 19891 2 15 [2, 3, 3, 5, 13, 17] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_5, prime_13, prime_17, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_23041 : Nat.Prime 23041 :=
  certified 23041 11 15 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_5, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_24061 : Nat.Prime 24061 :=
  certified 24061 10 15 [2, 2, 3, 5, 401] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_5, prime_401, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_24071 : Nat.Prime 24071 :=
  certified 24071 11 15 [2, 5, 29, 83] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_29, prime_83, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_26189 : Nat.Prime 26189 :=
  certified 26189 2 15 [2, 2, 6547] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_6547, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_26263 : Nat.Prime 26263 :=
  certified 26263 3 15 [2, 3, 3, 1459] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_1459, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_26321 : Nat.Prime 26321 :=
  certified 26321 3 15 [2, 2, 2, 2, 5, 7, 47] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_5, prime_7, prime_47, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_26339 : Nat.Prime 26339 :=
  certified 26339 2 15 [2, 13, 1013] (by decide) (by decide)
    ⟨prime_2, prime_13, prime_1013, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_27737 : Nat.Prime 27737 :=
  certified 27737 3 15 [2, 2, 2, 3467] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_3467, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_28151 : Nat.Prime 28151 :=
  certified 28151 7 15 [2, 5, 5, 563] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_5, prime_563, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_31543 : Nat.Prime 31543 :=
  certified 31543 3 15 [2, 3, 7, 751] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_7, prime_751, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_34231 : Nat.Prime 34231 :=
  certified 34231 6 16 [2, 3, 5, 7, 163] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_5, prime_7, prime_163, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_34283 : Nat.Prime 34283 :=
  certified 34283 2 16 [2, 61, 281] (by decide) (by decide)
    ⟨prime_2, prime_61, prime_281, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_35081 : Nat.Prime 35081 :=
  certified 35081 3 16 [2, 2, 2, 5, 877] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_5, prime_877, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_35603 : Nat.Prime 35603 :=
  certified 35603 2 16 [2, 7, 2543] (by decide) (by decide)
    ⟨prime_2, prime_7, prime_2543, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_37363 : Nat.Prime 37363 :=
  certified 37363 3 16 [2, 3, 13, 479] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_13, prime_479, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_39499 : Nat.Prime 39499 :=
  certified 39499 2 16 [2, 3, 29, 227] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_29, prime_227, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_39679 : Nat.Prime 39679 :=
  certified 39679 6 16 [2, 3, 17, 389] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_17, prime_389, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_40709 : Nat.Prime 40709 :=
  certified 40709 2 16 [2, 2, 10177] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_10177, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_42649 : Nat.Prime 42649 :=
  certified 42649 11 16 [2, 2, 2, 3, 1777] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_3, prime_1777, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_44917 : Nat.Prime 44917 :=
  certified 44917 5 16 [2, 2, 3, 19, 197] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_19, prime_197, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_45853 : Nat.Prime 45853 :=
  certified 45853 5 16 [2, 2, 3, 3821] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_3821, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_46061 : Nat.Prime 46061 :=
  certified 46061 2 16 [2, 2, 5, 7, 7, 47] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_7, prime_7, prime_47, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_47903 : Nat.Prime 47903 :=
  certified 47903 7 16 [2, 43, 557] (by decide) (by decide)
    ⟨prime_2, prime_43, prime_557, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_48823 : Nat.Prime 48823 :=
  certified 48823 5 16 [2, 3, 79, 103] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_79, prime_103, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_49877 : Nat.Prime 49877 :=
  certified 49877 2 16 [2, 2, 37, 337] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_37, prime_337, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_49919 : Nat.Prime 49919 :=
  certified 49919 7 16 [2, 11, 2269] (by decide) (by decide)
    ⟨prime_2, prime_11, prime_2269, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_52379 : Nat.Prime 52379 :=
  certified 52379 2 16 [2, 26189] (by decide) (by decide)
    ⟨prime_2, prime_26189, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_53149 : Nat.Prime 53149 :=
  certified 53149 6 16 [2, 2, 3, 43, 103] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_43, prime_103, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_69221 : Nat.Prime 69221 :=
  certified 69221 2 17 [2, 2, 5, 3461] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_3461, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_70163 : Nat.Prime 70163 :=
  certified 70163 2 17 [2, 35081] (by decide) (by decide)
    ⟨prime_2, prime_35081, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_71069 : Nat.Prime 71069 :=
  certified 71069 2 17 [2, 2, 109, 163] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_109, prime_163, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_77141 : Nat.Prime 77141 :=
  certified 77141 3 17 [2, 2, 5, 7, 19, 29] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_7, prime_19, prime_29, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_78311 : Nat.Prime 78311 :=
  certified 78311 14 17 [2, 5, 41, 191] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_41, prime_191, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_86927 : Nat.Prime 86927 :=
  certified 86927 5 17 [2, 7, 7, 887] (by decide) (by decide)
    ⟨prime_2, prime_7, prime_7, prime_887, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_88747 : Nat.Prime 88747 :=
  certified 88747 7 17 [2, 3, 7, 2113] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_7, prime_2113, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_89983 : Nat.Prime 89983 :=
  certified 89983 3 17 [2, 3, 3, 4999] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_4999, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_94777 : Nat.Prime 94777 :=
  certified 94777 10 17 [2, 2, 2, 3, 11, 359] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_3, prime_11, prime_359, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_98321 : Nat.Prime 98321 :=
  certified 98321 3 17 [2, 2, 2, 2, 5, 1229] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_5, prime_1229, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_100987 : Nat.Prime 100987 :=
  certified 100987 2 17 [2, 3, 16831] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_16831, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_108929 : Nat.Prime 108929 :=
  certified 108929 3 17 [2, 2, 2, 2, 2, 2, 2, 23, 37] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_23, prime_37, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_121271 : Nat.Prime 121271 :=
  certified 121271 13 17 [2, 5, 67, 181] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_67, prime_181, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_125551 : Nat.Prime 125551 :=
  certified 125551 3 17 [2, 3, 3, 3, 3, 5, 5, 31] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_3, prime_3, prime_5, prime_5, prime_31, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_139813 : Nat.Prime 139813 :=
  certified 139813 5 18 [2, 2, 3, 61, 191] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_61, prime_191, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_140473 : Nat.Prime 140473 :=
  certified 140473 13 18 [2, 2, 2, 3, 3, 1951] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_3, prime_3, prime_1951, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_142559 : Nat.Prime 142559 :=
  certified 142559 7 18 [2, 13, 5483] (by decide) (by decide)
    ⟨prime_2, prime_13, prime_5483, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_144161 : Nat.Prime 144161 :=
  certified 144161 3 18 [2, 2, 2, 2, 2, 5, 17, 53] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_5, prime_17, prime_53, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_152839 : Nat.Prime 152839 :=
  certified 152839 3 18 [2, 3, 3, 7, 1213] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_7, prime_1213, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_195709 : Nat.Prime 195709 :=
  certified 195709 6 18 [2, 2, 3, 47, 347] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_47, prime_347, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_196541 : Nat.Prime 196541 :=
  certified 196541 2 18 [2, 2, 5, 31, 317] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_31, prime_317, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_218629 : Nat.Prime 218629 :=
  certified 218629 2 18 [2, 2, 3, 3, 6073] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_3, prime_6073, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_218797 : Nat.Prime 218797 :=
  certified 218797 5 18 [2, 2, 3, 18233] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_18233, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_229627 : Nat.Prime 229627 :=
  certified 229627 2 18 [2, 3, 3, 12757] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_12757, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_238657 : Nat.Prime 238657 :=
  certified 238657 5 18 [2, 2, 2, 2, 2, 2, 3, 11, 113] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_11, prime_113, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_257707 : Nat.Prime 257707 :=
  certified 257707 5 18 [2, 3, 3, 103, 139] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_103, prime_139, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_285119 : Nat.Prime 285119 :=
  certified 285119 7 19 [2, 142559] (by decide) (by decide)
    ⟨prime_2, prime_142559, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_293173 : Nat.Prime 293173 :=
  certified 293173 5 19 [2, 2, 3, 11, 2221] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_11, prime_2221, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_295819 : Nat.Prime 295819 :=
  certified 295819 2 19 [2, 3, 47, 1049] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_47, prime_1049, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_308597 : Nat.Prime 308597 :=
  certified 308597 2 19 [2, 2, 179, 431] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_179, prime_431, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_366077 : Nat.Prime 366077 :=
  certified 366077 2 19 [2, 2, 71, 1289] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_71, prime_1289, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_380591 : Nat.Prime 380591 :=
  certified 380591 7 19 [2, 5, 7, 5437] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_7, prime_5437, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_393083 : Nat.Prime 393083 :=
  certified 393083 2 19 [2, 196541] (by decide) (by decide)
    ⟨prime_2, prime_196541, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_413719 : Nat.Prime 413719 :=
  certified 413719 3 19 [2, 3, 53, 1301] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_53, prime_1301, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_475637 : Nat.Prime 475637 :=
  certified 475637 2 19 [2, 2, 7, 16987] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_7, prime_16987, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_566537 : Nat.Prime 566537 :=
  certified 566537 3 20 [2, 2, 2, 23, 3079] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_23, prime_3079, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_721709 : Nat.Prime 721709 :=
  certified 721709 2 20 [2, 2, 13, 13879] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_13, prime_13879, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_730567 : Nat.Prime 730567 :=
  certified 730567 3 20 [2, 3, 3, 3, 83, 163] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_3, prime_83, prime_163, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_797309 : Nat.Prime 797309 :=
  certified 797309 2 20 [2, 2, 47, 4241] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_47, prime_4241, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_866477 : Nat.Prime 866477 :=
  certified 866477 2 20 [2, 2, 13, 19, 877] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_13, prime_19, prime_877, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_925679 : Nat.Prime 925679 :=
  certified 925679 17 20 [2, 13, 35603] (by decide) (by decide)
    ⟨prime_2, prime_13, prime_35603, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_950927 : Nat.Prime 950927 :=
  certified 950927 5 20 [2, 53, 8971] (by decide) (by decide)
    ⟨prime_2, prime_53, prime_8971, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1094461 : Nat.Prime 1094461 :=
  certified 1094461 2 21 [2, 2, 3, 5, 17, 29, 37] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_5, prime_17, prime_29, prime_37, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1280183 : Nat.Prime 1280183 :=
  certified 1280183 5 21 [2, 19, 59, 571] (by decide) (by decide)
    ⟨prime_2, prime_19, prime_59, prime_571, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1339057 : Nat.Prime 1339057 :=
  certified 1339057 5 21 [2, 2, 2, 2, 3, 3, 17, 547] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_17, prime_547, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1392451 : Nat.Prime 1392451 :=
  certified 1392451 2 21 [2, 3, 5, 5, 9283] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_5, prime_5, prime_9283, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1627627 : Nat.Prime 1627627 :=
  certified 1627627 3 21 [2, 3, 7, 11, 13, 271] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_7, prime_11, prime_13, prime_271, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1670531 : Nat.Prime 1670531 :=
  certified 1670531 2 21 [2, 5, 89, 1877] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_89, prime_1877, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1693169 : Nat.Prime 1693169 :=
  certified 1693169 3 21 [2, 2, 2, 2, 23, 43, 107] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_23, prime_43, prime_107, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1703323 : Nat.Prime 1703323 :=
  certified 1703323 2 21 [2, 3, 3, 3, 31543] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_3, prime_31543, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1728361 : Nat.Prime 1728361 :=
  certified 1728361 7 21 [2, 2, 2, 3, 3, 5, 4801] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_3, prime_3, prime_5, prime_4801, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1755179 : Nat.Prime 1755179 :=
  certified 1755179 2 21 [2, 101, 8689] (by decide) (by decide)
    ⟨prime_2, prime_101, prime_8689, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1866409 : Nat.Prime 1866409 :=
  certified 1866409 21 21 [2, 2, 2, 3, 19, 4093] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_3, prime_19, prime_4093, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1925827 : Nat.Prime 1925827 :=
  certified 1925827 7 21 [2, 3, 7, 45853] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_7, prime_45853, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2039339 : Nat.Prime 2039339 :=
  certified 2039339 2 21 [2, 7, 29, 5023] (by decide) (by decide)
    ⟨prime_2, prime_7, prime_29, prime_5023, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2186291 : Nat.Prime 2186291 :=
  certified 2186291 2 22 [2, 5, 218629] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_218629, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2296271 : Nat.Prime 2296271 :=
  certified 2296271 19 22 [2, 5, 229627] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_229627, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2550467 : Nat.Prime 2550467 :=
  certified 2550467 2 22 [2, 53, 24061] (by decide) (by decide)
    ⟨prime_2, prime_53, prime_24061, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2560367 : Nat.Prime 2560367 :=
  certified 2560367 5 22 [2, 1280183] (by decide) (by decide)
    ⟨prime_2, prime_1280183, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2611937 : Nat.Prime 2611937 :=
  certified 2611937 3 22 [2, 2, 2, 2, 2, 31, 2633] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_31, prime_2633, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2703413 : Nat.Prime 2703413 :=
  certified 2703413 2 22 [2, 2, 113, 5981] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_113, prime_5981, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3638953 : Nat.Prime 3638953 :=
  certified 3638953 5 22 [2, 2, 2, 3, 3, 3, 17, 991] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_3, prime_3, prime_3, prime_17, prime_991, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3754721 : Nat.Prime 3754721 :=
  certified 3754721 6 22 [2, 2, 2, 2, 2, 5, 31, 757] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_5, prime_31, prime_757, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4198631 : Nat.Prime 4198631 :=
  certified 4198631 17 23 [2, 5, 61, 6883] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_61, prime_6883, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4592543 : Nat.Prime 4592543 :=
  certified 4592543 5 23 [2, 2296271] (by decide) (by decide)
    ⟨prime_2, prime_2296271, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4593923 : Nat.Prime 4593923 :=
  certified 4593923 2 23 [2, 67, 34283] (by decide) (by decide)
    ⟨prime_2, prime_67, prime_34283, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4658579 : Nat.Prime 4658579 :=
  certified 4658579 2 23 [2, 17, 181, 757] (by decide) (by decide)
    ⟨prime_2, prime_17, prime_181, prime_757, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5352649 : Nat.Prime 5352649 :=
  certified 5352649 51 23 [2, 2, 2, 3, 7, 151, 211] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_3, prime_7, prime_151, prime_211, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5406827 : Nat.Prime 5406827 :=
  certified 5406827 2 23 [2, 2703413] (by decide) (by decide)
    ⟨prime_2, prime_2703413, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5411171 : Nat.Prime 5411171 :=
  certified 5411171 2 23 [2, 5, 179, 3023] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_179, prime_3023, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5872147 : Nat.Prime 5872147 :=
  certified 5872147 2 23 [2, 3, 7, 139813] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_7, prime_139813, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6408113 : Nat.Prime 6408113 :=
  certified 6408113 3 23 [2, 2, 2, 2, 157, 2551] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_157, prime_2551, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6813293 : Nat.Prime 6813293 :=
  certified 6813293 2 23 [2, 2, 1703323] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_1703323, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_9185087 : Nat.Prime 9185087 :=
  certified 9185087 5 24 [2, 4592543] (by decide) (by decide)
    ⟨prime_2, prime_4592543, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_10568287 : Nat.Prime 10568287 :=
  certified 10568287 3 24 [2, 3, 3, 3, 195709] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_3, prime_195709, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_13410167 : Nat.Prime 13410167 :=
  certified 13410167 5 24 [2, 7, 11, 31, 53, 53] (by decide) (by decide)
    ⟨prime_2, prime_7, prime_11, prime_31, prime_53, prime_53, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_15657923 : Nat.Prime 15657923 :=
  certified 15657923 2 24 [2, 7, 919, 1217] (by decide) (by decide)
    ⟨prime_2, prime_7, prime_919, prime_1217, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_16057099 : Nat.Prime 16057099 :=
  certified 16057099 2 24 [2, 3, 3, 733, 1217] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_733, prime_1217, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_21124699 : Nat.Prime 21124699 :=
  certified 21124699 2 25 [2, 3, 7, 67, 7507] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_7, prime_67, prime_7507, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_22934771 : Nat.Prime 22934771 :=
  certified 22934771 2 25 [2, 5, 67, 34231] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_67, prime_34231, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_23112989 : Nat.Prime 23112989 :=
  certified 23112989 2 25 [2, 2, 1307, 4421] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_1307, prime_4421, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_23305717 : Nat.Prime 23305717 :=
  certified 23305717 5 25 [2, 2, 3, 3, 7, 23, 4021] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_3, prime_7, prime_23, prime_4021, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_25880189 : Nat.Prime 25880189 :=
  certified 25880189 2 25 [2, 2, 17, 380591] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_17, prime_380591, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_37391443 : Nat.Prime 37391443 :=
  certified 37391443 2 26 [2, 3, 11, 566537] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_11, prime_566537, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_45869543 : Nat.Prime 45869543 :=
  certified 45869543 5 26 [2, 22934771] (by decide) (by decide)
    ⟨prime_2, prime_22934771, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_47741777 : Nat.Prime 47741777 :=
  certified 47741777 3 26 [2, 2, 2, 2, 1249, 2389] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_1249, prime_2389, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_56552779 : Nat.Prime 56552779 :=
  certified 56552779 2 26 [2, 3, 3, 17, 19, 71, 137] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_17, prime_19, prime_71, prime_137, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_60076267 : Nat.Prime 60076267 :=
  certified 60076267 2 26 [2, 3, 17, 739, 797] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_17, prime_739, prime_797, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_60702949 : Nat.Prime 60702949 :=
  certified 60702949 2 26 [2, 2, 3, 3, 19, 88747] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_3, prime_19, prime_88747, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_65182613 : Nat.Prime 65182613 :=
  certified 65182613 2 26 [2, 2, 11, 829, 1787] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_11, prime_829, prime_1787, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_87663347 : Nat.Prime 87663347 :=
  certified 87663347 2 27 [2, 29, 571, 2647] (by decide) (by decide)
    ⟨prime_2, prime_29, prime_571, prime_2647, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_88095023 : Nat.Prime 88095023 :=
  certified 88095023 5 27 [2, 571, 77141] (by decide) (by decide)
    ⟨prime_2, prime_571, prime_77141, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_107423383 : Nat.Prime 107423383 :=
  certified 107423383 3 27 [2, 3, 11, 1627627] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_11, prime_1627627, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_117758279 : Nat.Prime 117758279 :=
  certified 117758279 7 27 [2, 11, 5352649] (by decide) (by decide)
    ⟨prime_2, prime_11, prime_5352649, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_158184581 : Nat.Prime 158184581 :=
  certified 158184581 2 28 [2, 2, 5, 151, 52379] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_151, prime_52379, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_160648463 : Nat.Prime 160648463 :=
  certified 160648463 5 28 [2, 13, 859, 7193] (by decide) (by decide)
    ⟨prime_2, prime_13, prime_859, prime_7193, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_167100457 : Nat.Prime 167100457 :=
  certified 167100457 5 28 [2, 2, 2, 3, 131, 53149] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_3, prime_131, prime_53149, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_181486367 : Nat.Prime 181486367 :=
  certified 181486367 5 28 [2, 19, 71, 137, 491] (by decide) (by decide)
    ⟨prime_2, prime_19, prime_71, prime_137, prime_491, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_194841011 : Nat.Prime 194841011 :=
  certified 194841011 7 28 [2, 5, 7, 13, 19, 59, 191] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_7, prime_13, prime_19, prime_59, prime_191, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_235516559 : Nat.Prime 235516559 :=
  certified 235516559 11 28 [2, 117758279] (by decide) (by decide)
    ⟨prime_2, prime_117758279, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_250734227 : Nat.Prime 250734227 :=
  certified 250734227 2 28 [2, 109, 673, 1709] (by decide) (by decide)
    ⟨prime_2, prime_109, prime_673, prime_1709, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_257126423 : Nat.Prime 257126423 :=
  certified 257126423 5 28 [2, 7, 7, 109, 24071] (by decide) (by decide)
    ⟨prime_2, prime_7, prime_7, prime_109, prime_24071, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_280228393 : Nat.Prime 280228393 :=
  certified 280228393 5 29 [2, 2, 2, 3, 3, 29, 103, 1303] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_3, prime_3, prime_29, prime_103, prime_1303, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_487172669 : Nat.Prime 487172669 :=
  certified 487172669 2 29 [2, 2, 4391, 27737] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_4391, prime_27737, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_542852657 : Nat.Prime 542852657 :=
  certified 542852657 3 30 [2, 2, 2, 2, 31, 1094461] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_31, prime_1094461, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_738555283 : Nat.Prime 738555283 :=
  certified 738555283 2 30 [2, 3, 3, 163, 211, 1193] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_163, prime_211, prime_1193, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1517058833 : Nat.Prime 1517058833 :=
  certified 1517058833 3 31 [2, 2, 2, 2, 1901, 49877] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_1901, prime_49877, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1714055699 : Nat.Prime 1714055699 :=
  certified 1714055699 2 31 [2, 3917, 218797] (by decide) (by decide)
    ⟨prime_2, prime_3917, prime_218797, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1930835801 : Nat.Prime 1930835801 :=
  certified 1930835801 3 31 [2, 2, 2, 5, 5, 419, 23041] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_5, prime_5, prime_419, prime_23041, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3017949397 : Nat.Prime 3017949397 :=
  certified 3017949397 2 32 [2, 2, 3, 7, 7, 11, 457, 1021] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_7, prime_7, prime_11, prime_457, prime_1021, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3428111399 : Nat.Prime 3428111399 :=
  certified 3428111399 11 32 [2, 1714055699] (by decide) (by decide)
    ⟨prime_2, prime_1714055699, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5198430437 : Nat.Prime 5198430437 :=
  certified 5198430437 2 33 [2, 2, 83, 15657923] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_83, prime_15657923, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6011053663 : Nat.Prime 6011053663 :=
  certified 6011053663 3 33 [2, 3, 157, 487, 13103] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_157, prime_487, prime_13103, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6364064753 : Nat.Prime 6364064753 :=
  certified 6364064753 3 33 [2, 2, 2, 2, 5669, 70163] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_5669, prime_70163, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6624499339 : Nat.Prime 6624499339 :=
  certified 6624499339 2 33 [2, 3, 3, 79, 4658579] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_79, prime_4658579, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6761159417 : Nat.Prime 6761159417 :=
  certified 6761159417 3 33 [2, 2, 2, 11, 83, 925679] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_11, prime_83, prime_925679, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6995387591 : Nat.Prime 6995387591 :=
  certified 6995387591 11 33 [2, 5, 67, 79, 149, 887] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_67, prime_79, prime_149, prime_887, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_9076712779 : Nat.Prime 9076712779 :=
  certified 9076712779 3 34 [2, 3, 3, 7, 23, 199, 15739] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_7, prime_23, prime_199, prime_15739, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_9417463511 : Nat.Prime 9417463511 :=
  certified 9417463511 11 34 [2, 5, 7, 13, 2707, 3823] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_7, prime_13, prime_2707, prime_3823, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_11310238427 : Nat.Prime 11310238427 :=
  certified 11310238427 2 34 [2, 1231, 4593923] (by decide) (by decide)
    ⟨prime_2, prime_1231, prime_4593923, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_16751185531 : Nat.Prime 16751185531 :=
  certified 16751185531 3 34 [2, 3, 5, 401, 1392451] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_5, prime_401, prime_1392451, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_24000176633 : Nat.Prime 24000176633 :=
  certified 24000176633 3 35 [2, 2, 2, 17, 47, 3754721] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_17, prime_47, prime_3754721, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_25110879623 : Nat.Prime 25110879623 :=
  certified 25110879623 5 35 [2, 17, 738555283] (by decide) (by decide)
    ⟨prime_2, prime_17, prime_738555283, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_38066645993 : Nat.Prime 38066645993 :=
  certified 38066645993 3 36 [2, 2, 2, 73, 65182613] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_73, prime_65182613, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_39536274763 : Nat.Prime 39536274763 :=
  certified 39536274763 3 36 [2, 3, 3, 31, 4931, 14369] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_31, prime_4931, prime_14369, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_40785004751 : Nat.Prime 40785004751 :=
  certified 40785004751 14 36 [2, 5, 5, 5, 7, 23305717] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_5, prime_5, prime_7, prime_23305717, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_45117123391 : Nat.Prime 45117123391 :=
  certified 45117123391 3 36 [2, 3, 3, 3, 5, 167100457] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_3, prime_5, prime_167100457, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_48000353267 : Nat.Prime 48000353267 :=
  certified 48000353267 2 36 [2, 24000176633] (by decide) (by decide)
    ⟨prime_2, prime_24000176633, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_55194654433 : Nat.Prime 55194654433 :=
  certified 55194654433 11 36 [2, 2, 2, 2, 2, 3, 23, 97, 257707] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_23, prime_97, prime_257707, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_62354240107 : Nat.Prime 62354240107 :=
  certified 62354240107 2 36 [2, 3, 6221, 1670531] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_6221, prime_1670531, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_71754188017 : Nat.Prime 71754188017 :=
  certified 71754188017 5 37 [2, 2, 2, 2, 3, 7, 7, 107, 285119] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_7, prime_7, prime_107, prime_285119, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_81570009503 : Nat.Prime 81570009503 :=
  certified 81570009503 5 37 [2, 40785004751] (by decide) (by decide)
    ⟨prime_2, prime_40785004751, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_86718938827 : Nat.Prime 86718938827 :=
  certified 86718938827 2 37 [2, 3, 13, 14197, 78311] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_13, prime_14197, prime_78311, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_89086155883 : Nat.Prime 89086155883 :=
  certified 89086155883 3 37 [2, 3, 311, 47741777] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_311, prime_47741777, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_104137504637 : Nat.Prime 104137504637 :=
  certified 104137504637 2 37 [2, 2, 11, 47, 211, 238657] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_11, prime_47, prime_211, prime_238657, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_107659437209 : Nat.Prime 107659437209 :=
  certified 107659437209 3 37 [2, 2, 2, 23, 53, 127, 86927] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_23, prime_53, prime_127, prime_86927, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_157808130499 : Nat.Prime 157808130499 :=
  certified 157808130499 10 38 [2, 3, 3, 3, 1433, 2039339] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_3, prime_1433, prime_2039339, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_228314419199 : Nat.Prime 228314419199 :=
  certified 228314419199 11 38 [2, 557, 1459, 140473] (by decide) (by decide)
    ⟨prime_2, prime_557, prime_1459, prime_140473, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_280525630157 : Nat.Prime 280525630157 :=
  certified 280525630157 2 39 [2, 2, 31, 37, 487, 125551] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_31, prime_37, prime_487, prime_125551, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_285659541659 : Nat.Prime 285659541659 :=
  certified 285659541659 2 39 [2, 787, 181486367] (by decide) (by decide)
    ⟨prime_2, prime_787, prime_181486367, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_462009876101 : Nat.Prime 462009876101 :=
  certified 462009876101 2 39 [2, 2, 5, 5, 503, 9185087] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_5, prime_503, prime_9185087, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_574163608241 : Nat.Prime 574163608241 :=
  certified 574163608241 3 40 [2, 2, 2, 2, 5, 100987, 71069] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_5, prime_100987, prime_71069, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_579179560931 : Nat.Prime 579179560931 :=
  certified 579179560931 6 40 [2, 5, 3607, 16057099] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_3607, prime_16057099, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_668319689203 : Nat.Prime 668319689203 :=
  certified 668319689203 2 40 [2, 3, 11, 139, 199, 366077] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_11, prime_139, prime_199, prime_366077, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_678136612891 : Nat.Prime 678136612891 :=
  certified 678136612891 10 40 [2, 3, 5, 11, 101, 773, 26321] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_5, prime_11, prime_101, prime_773, prime_26321, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_774536260343 : Nat.Prime 774536260343 :=
  certified 774536260343 5 40 [2, 13, 37363, 797309] (by decide) (by decide)
    ⟨prime_2, prime_13, prime_37363, prime_797309, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1030368620933 : Nat.Prime 1030368620933 :=
  certified 1030368620933 2 40 [2, 2, 7, 103, 8377, 42649] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_7, prime_103, prime_8377, prime_42649, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1214399761117 : Nat.Prime 1214399761117 :=
  certified 1214399761117 5 41 [2, 2, 3, 39679, 2550467] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_39679, prime_2550467, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1768186702987 : Nat.Prime 1768186702987 :=
  certified 1768186702987 3 41 [2, 3, 11, 4951, 5411171] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_11, prime_4951, prime_5411171, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1940709733451 : Nat.Prime 1940709733451 :=
  certified 1940709733451 6 41 [2, 5, 5, 19, 5197, 393083] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_5, prime_19, prime_5197, prime_393083, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2031720761503 : Nat.Prime 2031720761503 :=
  certified 2031720761503 3 41 [2, 3, 3, 19, 443, 13410167] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_19, prime_443, prime_13410167, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3927358822199 : Nat.Prime 3927358822199 :=
  certified 3927358822199 7 42 [2, 7, 280525630157] (by decide) (by decide)
    ⟨prime_2, prime_7, prime_280525630157, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6113517686489 : Nat.Prime 6113517686489 :=
  certified 6113517686489 3 43 [2, 2, 2, 4831, 158184581] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_4831, prime_158184581, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_19515444827713 : Nat.Prime 19515444827713 :=
  certified 19515444827713 10 45 [2, 2, 2, 2, 2, 2, 3, 67, 1517058833] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_67, prime_1517058833, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_34451019906881 : Nat.Prime 34451019906881 :=
  certified 34451019906881 3 45 [2, 2, 2, 2, 2, 2, 5, 107659437209] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_5, prime_107659437209, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_42677397504611 : Nat.Prime 42677397504611 :=
  certified 42677397504611 2 46 [2, 5, 11, 17, 26339, 866477] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_11, prime_17, prime_26339, prime_866477, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_47444664265919 : Nat.Prime 47444664265919 :=
  certified 47444664265919 7 46 [2, 3581, 6624499339] (by decide) (by decide)
    ⟨prime_2, prime_3581, prime_6624499339, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_64273621186109 : Nat.Prime 64273621186109 :=
  certified 64273621186109 2 46 [2, 2, 2297, 6995387591] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2297, prime_6995387591, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_94889328531839 : Nat.Prime 94889328531839 :=
  certified 94889328531839 7 47 [2, 47444664265919] (by decide) (by decide)
    ⟨prime_2, prime_47444664265919, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_135223188340001 : Nat.Prime 135223188340001 :=
  certified 135223188340001 3 47 [2, 2, 2, 2, 2, 5, 5, 5, 5, 6761159417] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_5, prime_5, prime_5, prime_5, prime_6761159417, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_185104567907801 : Nat.Prime 185104567907801 :=
  certified 185104567907801 3 48 [2, 2, 2, 5, 5, 31, 587, 2557, 19891] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_5, prime_5, prime_31, prime_587, prime_2557, prime_19891, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_372379960137407 : Nat.Prime 372379960137407 :=
  certified 372379960137407 10 49 [2, 13, 31, 462009876101] (by decide) (by decide)
    ⟨prime_2, prime_13, prime_31, prime_462009876101, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_632671373105027 : Nat.Prime 632671373105027 :=
  certified 632671373105027 2 50 [2, 163, 1940709733451] (by decide) (by decide)
    ⟨prime_2, prime_163, prime_1940709733451, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_813365883374021 : Nat.Prime 813365883374021 :=
  certified 813365883374021 3 50 [2, 2, 5, 23, 1768186702987] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_23, prime_1768186702987, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2630224215355213 : Nat.Prime 2630224215355213 :=
  certified 2630224215355213 2 52 [2, 2, 3, 3, 7, 19, 173, 10831, 293173] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_3, prime_7, prime_19, prime_173, prime_10831, prime_293173, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2738426831480789 : Nat.Prime 2738426831480789 :=
  certified 2738426831480789 3 52 [2, 2, 7, 29, 47, 71754188017] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_7, prime_29, prime_47, prime_71754188017, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3531801375324881 : Nat.Prime 3531801375324881 :=
  certified 3531801375324881 6 52 [2, 2, 2, 2, 5, 7, 991, 6364064753] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_5, prime_7, prime_991, prime_6364064753, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_63098954582934703 : Nat.Prime 63098954582934703 :=
  certified 63098954582934703 5 56 [2, 3, 121271, 86718938827] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_121271, prime_86718938827, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_123983117338145383 : Nat.Prime 123983117338145383 :=
  certified 123983117338145383 3 57 [2, 3, 3, 8893, 774536260343] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_8893, prime_774536260343, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_196521140484764657 : Nat.Prime 196521140484764657 :=
  certified 196521140484764657 5 58 [2, 2, 2, 2, 11, 23, 53, 475637, 1925827] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_11, prime_23, prime_53, prime_475637, prime_1925827, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_410643990064736947 : Nat.Prime 410643990064736947 :=
  certified 410643990064736947 2 59 [2, 3, 3, 7, 167, 19515444827713] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_3, prime_7, prime_167, prime_19515444827713, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_499758334682686283 : Nat.Prime 499758334682686283 :=
  certified 499758334682686283 2 59 [2, 7, 17, 17, 67, 163, 11310238427] (by decide) (by decide)
    ⟨prime_2, prime_7, prime_17, prime_17, prime_67, prime_163, prime_11310238427, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_830547096139045723 : Nat.Prime 830547096139045723 :=
  certified 830547096139045723 2 60 [2, 3, 28151, 721709, 6813293] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_28151, prime_721709, prime_6813293, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_974055208574542351 : Nat.Prime 974055208574542351 :=
  certified 974055208574542351 3 60 [2, 3, 5, 5, 127, 8209, 89983, 69221] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_5, prime_5, prime_127, prime_8209, prime_89983, prime_69221, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1651132743249262639 : Nat.Prime 1651132743249262639 :=
  certified 1651132743249262639 6 61 [2, 3, 739, 372379960137407] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_739, prime_372379960137407, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2201510321014587137 : Nat.Prime 2201510321014587137 :=
  certified 2201510321014587137 3 61 [2, 2, 2, 2, 2, 2, 2, 2, 101, 227, 1249, 7603, 39499] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_101, prime_227, prime_1249, prime_7603, prime_39499, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3043596632244520901 : Nat.Prime 3043596632244520901 :=
  certified 3043596632244520901 3 62 [2, 2, 5, 5, 61, 11059, 45117123391] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_5, prime_5, prime_61, prime_11059, prime_45117123391, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4407599822013884423 : Nat.Prime 4407599822013884423 :=
  certified 4407599822013884423 5 62 [2, 811, 10568287, 257126423] (by decide) (by decide)
    ⟨prime_2, prime_811, prime_10568287, prime_257126423, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4563681831206706031 : Nat.Prime 4563681831206706031 :=
  certified 4563681831206706031 6 62 [2, 3, 5, 280228393, 542852657] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_5, prime_280228393, prime_542852657, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_38205166422396103259 : Nat.Prime 38205166422396103259 :=
  certified 38205166422396103259 2 66 [2, 23, 830547096139045723] (by decide) (by decide)
    ⟨prime_2, prime_23, prime_830547096139045723, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_76224936678220653847 : Nat.Prime 76224936678220653847 :=
  certified 76224936678220653847 3 67 [2, 3, 353, 1381, 295819, 88095023] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_353, prime_1381, prime_295819, prime_88095023, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_119007880063018074439 : Nat.Prime 119007880063018074439 :=
  certified 119007880063018074439 3 67 [2, 3, 308597, 64273621186109] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_308597, prime_64273621186109, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_176303992854842734631 : Nat.Prime 176303992854842734631 :=
  certified 176303992854842734631 14 68 [2, 5, 7, 439, 1973, 47903, 60702949] (by decide) (by decide)
    ⟨prime_2, prime_5, prime_7, prime_439, prime_1973, prime_47903, prime_60702949, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1086474619600159979243 : Nat.Prime 1086474619600159979243 :=
  certified 1086474619600159979243 2 70 [2, 1087, 499758334682686283] (by decide) (by decide)
    ⟨prime_2, prime_1087, prime_499758334682686283, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1149554450444516887747 : Nat.Prime 1149554450444516887747 :=
  certified 1149554450444516887747 3 70 [2, 3, 911, 2609, 413719, 194841011] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_911, prime_2609, prime_413719, prime_194841011, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_42533514664849623397531 : Nat.Prime 42533514664849623397531 :=
  certified 42533514664849623397531 3 76 [2, 3, 5, 109, 10957, 25880189, 45869543] (by decide) (by decide)
    ⟨prime_2, prime_3, prime_5, prime_109, prime_10957, prime_25880189, prime_45869543, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_96086616888399135740681 : Nat.Prime 96086616888399135740681 :=
  certified 96086616888399135740681 3 77 [2, 2, 2, 5, 19, 223, 241, 599, 3927358822199] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_2, prime_5, prime_19, prime_223, prime_241, prime_599, prime_3927358822199, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_145321297162199437135084373 : Nat.Prime 145321297162199437135084373 :=
  certified 145321297162199437135084373 2 87 [2, 2, 950927, 38205166422396103259] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_950927, prime_38205166422396103259, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_189725026850667047397542629 : Nat.Prime 189725026850667047397542629 :=
  certified 189725026850667047397542629 2 88 [2, 2, 3, 6011053663, 2630224215355213] (by decide) (by decide)
    ⟨prime_2, prime_2, prime_3, prime_6011053663, prime_2630224215355213, trivial⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_401770645095530218018325567 : Nat.Prime 401770645095530218018325567 :=
  certified 401770645095530218018325567 5 89 [2, 29, 1866409, 6408113, 579179560931] (by decide) (by decide)
    ⟨prime_2, prime_29, prime_1866409, prime_6408113, prime_579179560931, trivial⟩ (by decide +kernel) (by decide +kernel)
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


def endpoint (k : ℕ) : ℕ :=
  let t := 18269+1658880000*k
  let x := (t^2-3961)/240
  (x^3+180-61*x)/120

def isolated (k p : ℕ) : Prop :=
  let n := endpoint k
  p.Prime ∧ p ∣ n.descFactorial 4 ∧ ¬p^2 ∣ n.descFactorial 4 ∧
    ¬p ∣ n.centralBinom ∧ (n.descFactorial 4/p) ∣ n.centralBinom

private theorem no_supply (n p : ℕ) (hp : p.Prime) (h : carries n p = 0) :
    ¬p ∣ n.centralBinom := by
  intro hd
  have hh := (hp.pow_dvd_iff_le_factorization n.centralBinom_ne_zero).mp
    (show p^1 ∣ n.centralBinom by simpa using hd)
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
    Nat.factorization_choose hp (show n ≤ n+n by omega) (Nat.lt_succ_self _)] at hh
  simp only [Nat.add_sub_cancel_left] at hh
  change 1 ≤ carries n p at hh
  omega

private def factors_95 : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 2), (13, 1), (17, 1), (29, 1), (41, 1), (43, 1), (67, 1), (127, 1), (193, 1), (239, 1), (313, 1), (569, 1), (773, 1), (2069, 1), (3037, 1), (3853, 1), (3923, 1), (4703, 1), (5279, 1), (48823, 1), (98321, 1), (108929, 1), (152839, 1), (1339057, 1), (1693169, 1), (2560367, 1), (4198631, 1), (5406827, 1), (23112989, 1), (37391443, 1), (107423383, 1), (250734227, 1), (38066645993, 1), (39536274763, 1), (285659541659, 1), (34451019906881, 1), (63098954582934703, 1), (3043596632244520901, 1)]

theorem isolated_95 : isolated 95 410643990064736947 := by
  have ps : primes factors_95 := ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_17, prime_29, prime_41, prime_43, prime_67, prime_127, prime_193, prime_239, prime_313, prime_569, prime_773, prime_2069, prime_3037, prime_3853, prime_3923, prime_4703, prime_5279, prime_48823, prime_98321, prime_108929, prime_152839, prime_1339057, prime_1693169, prime_2560367, prime_4198631, prime_5406827, prime_23112989, prime_37391443, prime_107423383, prime_250734227, prime_38066645993, prime_39536274763, prime_285659541659, prime_34451019906881, prime_63098954582934703, prime_3043596632244520901, trivial⟩
  refine ⟨prime_410643990064736947, (by decide +kernel), (by decide +kernel),
    no_supply _ _ prime_410643990064736947 (by decide +kernel), ?_⟩
  rw [show (endpoint 95).descFactorial 4/410643990064736947 = value factors_95 by decide +kernel]
  exact dvd_of_checked _ _ ps (by decide +kernel)

#print axioms isolated_95

private def factors_124 : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 2), (11, 1), (29, 2), (41, 1), (47, 1), (53, 1), (73, 1), (79, 1), (101, 1), (107, 1), (181, 1), (233, 1), (241, 1), (277, 1), (317, 1), (439, 1), (1063, 1), (1973, 1), (3259, 1), (3631, 1), (6637, 1), (47903, 1), (49919, 1), (730567, 1), (2611937, 1), (21124699, 1), (60076267, 1), (60702949, 1), (487172669, 1), (89086155883, 1), (94889328531839, 1), (135223188340001, 1), (3531801375324881, 1), (974055208574542351, 1), (4407599822013884423, 1), (176303992854842734631, 1)]

theorem isolated_124 : isolated 124 123983117338145383 := by
  have ps : primes factors_124 := ⟨prime_2, prime_3, prime_5, prime_7, prime_11, prime_29, prime_41, prime_47, prime_53, prime_73, prime_79, prime_101, prime_107, prime_181, prime_233, prime_241, prime_277, prime_317, prime_439, prime_1063, prime_1973, prime_3259, prime_3631, prime_6637, prime_47903, prime_49919, prime_730567, prime_2611937, prime_21124699, prime_60076267, prime_60702949, prime_487172669, prime_89086155883, prime_94889328531839, prime_135223188340001, prime_3531801375324881, prime_974055208574542351, prime_4407599822013884423, prime_176303992854842734631, trivial⟩
  refine ⟨prime_123983117338145383, (by decide +kernel), (by decide +kernel),
    no_supply _ _ prime_123983117338145383 (by decide +kernel), ?_⟩
  rw [show (endpoint 124).descFactorial 4/123983117338145383 = value factors_124 by decide +kernel]
  exact dvd_of_checked _ _ ps (by decide +kernel)

#print axioms isolated_124

private def factors_1926 : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (47, 1), (53, 1), (61, 1), (89, 1), (113, 1), (179, 1), (227, 1), (233, 1), (449, 1), (971, 1), (1033, 1), (1061, 1), (1193, 1), (12263, 1), (26263, 1), (144161, 1), (1728361, 1), (1755179, 1), (2186291, 1), (3638953, 1), (160648463, 1), (235516559, 1), (9076712779, 1), (48000353267, 1), (104137504637, 1), (228314419199, 1), (574163608241, 1), (668319689203, 1), (632671373105027, 1), (4563681831206706031, 1), (76224936678220653847, 1), (42533514664849623397531, 1)]

theorem isolated_1926 : isolated 1926 1149554450444516887747 := by
  have ps : primes factors_1926 := ⟨prime_2, prime_3, prime_5, prime_7, prime_11, prime_13, prime_23, prime_29, prime_31, prime_37, prime_41, prime_47, prime_53, prime_61, prime_89, prime_113, prime_179, prime_227, prime_233, prime_449, prime_971, prime_1033, prime_1061, prime_1193, prime_12263, prime_26263, prime_144161, prime_1728361, prime_1755179, prime_2186291, prime_3638953, prime_160648463, prime_235516559, prime_9076712779, prime_48000353267, prime_104137504637, prime_228314419199, prime_574163608241, prime_668319689203, prime_632671373105027, prime_4563681831206706031, prime_76224936678220653847, prime_42533514664849623397531, trivial⟩
  refine ⟨prime_1149554450444516887747, (by decide +kernel), (by decide +kernel),
    no_supply _ _ prime_1149554450444516887747 (by decide +kernel), ?_⟩
  rw [show (endpoint 1926).descFactorial 4/1149554450444516887747 = value factors_1926 by decide +kernel]
  exact dvd_of_checked _ _ ps (by decide +kernel)

#print axioms isolated_1926

private def factors_771799 : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (47, 1), (59, 1), (89, 1), (107, 1), (131, 1), (179, 1), (233, 1), (439, 1), (1031, 1), (40709, 1), (46061, 1), (94777, 1), (1930835801, 1), (3017949397, 1), (3428111399, 1), (16751185531, 1), (62354240107, 1), (81570009503, 1), (157808130499, 1), (678136612891, 1), (1214399761117, 1), (42677397504611, 1), (2738426831480789, 1), (196521140484764657, 1), (119007880063018074439, 1), (1086474619600159979243, 1), (96086616888399135740681, 1), (189725026850667047397542629, 1), (401770645095530218018325567, 1)]

theorem isolated_771799 : isolated 771799 145321297162199437135084373 := by
  have ps : primes factors_771799 := ⟨prime_2, prime_3, prime_5, prime_7, prime_11, prime_13, prime_17, prime_47, prime_59, prime_89, prime_107, prime_131, prime_179, prime_233, prime_439, prime_1031, prime_40709, prime_46061, prime_94777, prime_1930835801, prime_3017949397, prime_3428111399, prime_16751185531, prime_62354240107, prime_81570009503, prime_157808130499, prime_678136612891, prime_1214399761117, prime_42677397504611, prime_2738426831480789, prime_196521140484764657, prime_119007880063018074439, prime_1086474619600159979243, prime_96086616888399135740681, prime_189725026850667047397542629, prime_401770645095530218018325567, trivial⟩
  refine ⟨prime_145321297162199437135084373, (by decide +kernel), (by decide +kernel),
    no_supply _ _ prime_145321297162199437135084373 (by decide +kernel), ?_⟩
  rw [show (endpoint 771799).descFactorial 4/145321297162199437135084373 = value factors_771799 by decide +kernel]
  exact dvd_of_checked _ _ ps (by decide +kernel)

#print axioms isolated_771799

private def factors_12 : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 2), (11, 1), (17, 1), (19, 1), (29, 1), (37, 1), (47, 1), (113, 1), (181, 1), (223, 1), (239, 1), (487, 1), (1087, 1), (6359, 1), (15887, 1), (17291, 1), (44917, 1), (5872147, 1), (56552779, 1), (87663347, 1), (5198430437, 1), (9417463511, 1), (25110879623, 1), (55194654433, 1), (1030368620933, 1), (2031720761503, 1), (6113517686489, 1), (185104567907801, 1), (813365883374021, 1), (1651132743249262639, 1)]

theorem isolated_12 : isolated 12 2201510321014587137 := by
  have ps : primes factors_12 := ⟨prime_2, prime_3, prime_5, prime_7, prime_11, prime_17, prime_19, prime_29, prime_37, prime_47, prime_113, prime_181, prime_223, prime_239, prime_487, prime_1087, prime_6359, prime_15887, prime_17291, prime_44917, prime_5872147, prime_56552779, prime_87663347, prime_5198430437, prime_9417463511, prime_25110879623, prime_55194654433, prime_1030368620933, prime_2031720761503, prime_6113517686489, prime_185104567907801, prime_813365883374021, prime_1651132743249262639, trivial⟩
  refine ⟨prime_2201510321014587137, (by decide +kernel), (by decide +kernel),
    no_supply _ _ prime_2201510321014587137 (by decide +kernel), ?_⟩
  rw [show (endpoint 12).descFactorial 4/2201510321014587137 = value factors_12 by decide +kernel]
  exact dvd_of_checked _ _ ps (by decide +kernel)

#print axioms isolated_12
end Erdos396FiveDeficits
