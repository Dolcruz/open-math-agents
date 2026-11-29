import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-! Lucas primality certificates and a Kummer divisibility certificate for the nineteen-row forward endpoint. -/

namespace Erdos396ForwardEndpoint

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

private theorem prime_41 : Nat.Prime 41 := by norm_num

private theorem prime_43 : Nat.Prime 43 := by norm_num

private theorem prime_47 : Nat.Prime 47 := by norm_num

private theorem prime_71 : Nat.Prime 71 := by norm_num

private theorem prime_79 : Nat.Prime 79 := by norm_num

private theorem prime_89 : Nat.Prime 89 := by norm_num

private theorem prime_107 : Nat.Prime 107 := by norm_num

private theorem prime_127 : Nat.Prime 127 := by norm_num

private theorem prime_137 : Nat.Prime 137 := by norm_num

private theorem prime_151 : Nat.Prime 151 := by norm_num

private theorem prime_157 : Nat.Prime 157 := by norm_num

private theorem prime_163 : Nat.Prime 163 := by norm_num

private theorem prime_191 : Nat.Prime 191 := by norm_num

private theorem prime_293 : Nat.Prime 293 := by norm_num

private theorem prime_311 : Nat.Prime 311 := by norm_num

private theorem prime_347 : Nat.Prime 347 := by norm_num

private theorem prime_379 : Nat.Prime 379 := by norm_num

private theorem prime_563 : Nat.Prime 563 := by norm_num

private theorem prime_829 : Nat.Prime 829 := by norm_num

private theorem prime_1373 : Nat.Prime 1373 := by norm_num

private theorem prime_4201 : Nat.Prime 4201 := by norm_num

private theorem prime_4817 : Nat.Prime 4817 := by norm_num

private theorem prime_5009 : Nat.Prime 5009 := by norm_num

private theorem prime_5351 : Nat.Prime 5351 := by norm_num

private theorem prime_5503 : Nat.Prime 5503 := by norm_num

private theorem prime_6481 : Nat.Prime 6481 := by norm_num

private theorem prime_7129 : Nat.Prime 7129 := by norm_num

private theorem prime_8963 : Nat.Prime 8963 := by norm_num

private theorem prime_103 : Nat.Prime 103 := by norm_num

private theorem prime_10301 : Nat.Prime 10301 :=
  certified 10301 2 14 [2, 2, 5, 5, 103] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_103, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_359 : Nat.Prime 359 := by norm_num

private theorem prime_11489 : Nat.Prime 11489 :=
  certified 11489 3 14 [2, 2, 2, 2, 2, 359] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_359, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_233 : Nat.Prime 233 := by norm_num

private theorem prime_12583 : Nat.Prime 12583 :=
  certified 12583 5 14 [2, 3, 3, 3, 233] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_233, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_881 : Nat.Prime 881 := by norm_num

private theorem prime_22907 : Nat.Prime 22907 :=
  certified 22907 5 15 [2, 13, 881] (by decide) (by decide)
    ⟨prime_2, ⟨prime_13, ⟨prime_881, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1949 : Nat.Prime 1949 := by norm_num

private theorem prime_35083 : Nat.Prime 35083 :=
  certified 35083 2 16 [2, 3, 3, 1949] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_1949, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_521 : Nat.Prime 521 := by norm_num

private theorem prime_40639 : Nat.Prime 40639 :=
  certified 40639 7 16 [2, 3, 13, 521] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_13, ⟨prime_521, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_53 : Nat.Prime 53 := by norm_num

private theorem prime_41023 : Nat.Prime 41023 :=
  certified 41023 5 16 [2, 3, 3, 43, 53] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_43, ⟨prime_53, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1117 : Nat.Prime 1117 := by norm_num

private theorem prime_51383 : Nat.Prime 51383 :=
  certified 51383 5 16 [2, 23, 1117] (by decide) (by decide)
    ⟨prime_2, ⟨prime_23, ⟨prime_1117, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2221 : Nat.Prime 2221 := by norm_num

private theorem prime_13327 : Nat.Prime 13327 :=
  certified 13327 3 14 [2, 3, 2221] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_2221, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_53309 : Nat.Prime 53309 :=
  certified 53309 2 16 [2, 2, 13327] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_13327, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_997 : Nat.Prime 997 := by norm_num

private theorem prime_23929 : Nat.Prime 23929 :=
  certified 23929 7 15 [2, 2, 2, 3, 997] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_997, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_95717 : Nat.Prime 95717 :=
  certified 95717 2 17 [2, 2, 23929] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_23929, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_140729 : Nat.Prime 140729 :=
  certified 140729 3 18 [2, 2, 2, 7, 7, 359] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_7, ⟨prime_7, ⟨prime_359, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_73 : Nat.Prime 73 := by norm_num

private theorem prime_144103 : Nat.Prime 144103 :=
  certified 144103 3 18 [2, 3, 7, 47, 73] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_47, ⟨prime_73, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2207 : Nat.Prime 2207 := by norm_num

private theorem prime_150077 : Nat.Prime 150077 :=
  certified 150077 2 18 [2, 2, 17, 2207] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_17, ⟨prime_2207, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6577 : Nat.Prime 6577 := by norm_num

private theorem prime_184157 : Nat.Prime 184157 :=
  certified 184157 5 18 [2, 2, 7, 6577] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_7, ⟨prime_6577, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4217 : Nat.Prime 4217 := by norm_num

private theorem prime_227719 : Nat.Prime 227719 :=
  certified 227719 3 18 [2, 3, 3, 3, 4217] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_4217, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_230203 : Nat.Prime 230203 :=
  certified 230203 2 18 [2, 3, 3, 3, 3, 7, 7, 29] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_7, ⟨prime_7, ⟨prime_29, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4441 : Nat.Prime 4441 := by norm_num

private theorem prime_390809 : Nat.Prime 390809 :=
  certified 390809 3 19 [2, 2, 2, 11, 4441] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_11, ⟨prime_4441, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5227 : Nat.Prime 5227 := by norm_num

private theorem prime_407707 : Nat.Prime 407707 :=
  certified 407707 3 19 [2, 3, 13, 5227] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_13, ⟨prime_5227, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_7757 : Nat.Prime 7757 := by norm_num

private theorem prime_667103 : Nat.Prime 667103 :=
  certified 667103 5 20 [2, 43, 7757] (by decide) (by decide)
    ⟨prime_2, ⟨prime_43, ⟨prime_7757, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_31 : Nat.Prime 31 := by norm_num

private theorem prime_262819 : Nat.Prime 262819 :=
  certified 262819 7 19 [2, 3, 3, 3, 31, 157] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_31, ⟨prime_157, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1051277 : Nat.Prime 1051277 :=
  certified 1051277 2 21 [2, 2, 262819] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_262819, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4111 : Nat.Prime 4111 := by norm_num

private theorem prime_49333 : Nat.Prime 49333 :=
  certified 49333 2 16 [2, 2, 3, 4111] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_4111, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1183993 : Nat.Prime 1183993 :=
  certified 1183993 10 21 [2, 2, 2, 3, 49333] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_49333, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_797 : Nat.Prime 797 := by norm_num

private theorem prime_87671 : Nat.Prime 87671 :=
  certified 87671 11 17 [2, 5, 11, 797] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_11, ⟨prime_797, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2279447 : Nat.Prime 2279447 :=
  certified 2279447 7 22 [2, 13, 87671] (by decide) (by decide)
    ⟨prime_2, ⟨prime_13, ⟨prime_87671, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_97 : Nat.Prime 97 := by norm_num

private theorem prime_4036171 : Nat.Prime 4036171 :=
  certified 4036171 2 22 [2, 3, 5, 19, 73, 97] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_19, ⟨prime_73, ⟨prime_97, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_743 : Nat.Prime 743 := by norm_num

private theorem prime_40123 : Nat.Prime 40123 :=
  certified 40123 2 16 [2, 3, 3, 3, 743] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_743, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_401231 : Nat.Prime 401231 :=
  certified 401231 17 19 [2, 5, 40123] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_40123, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_802463 : Nat.Prime 802463 :=
  certified 802463 5 20 [2, 401231] (by decide) (by decide)
    ⟨prime_2, ⟨prime_401231, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4814779 : Nat.Prime 4814779 :=
  certified 4814779 2 23 [2, 3, 802463] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_802463, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1493 : Nat.Prime 1493 := by norm_num

private theorem prime_20903 : Nat.Prime 20903 :=
  certified 20903 5 15 [2, 7, 1493] (by decide) (by decide)
    ⟨prime_2, ⟨prime_7, ⟨prime_1493, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2382943 : Nat.Prime 2382943 :=
  certified 2382943 3 22 [2, 3, 19, 20903] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_19, ⟨prime_20903, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_9531773 : Nat.Prime 9531773 :=
  certified 9531773 2 24 [2, 2, 2382943] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2382943, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_27551 : Nat.Prime 27551 :=
  certified 27551 17 15 [2, 5, 5, 19, 29] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_19, ⟨prime_29, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_55103 : Nat.Prime 55103 :=
  certified 55103 5 16 [2, 27551] (by decide) (by decide)
    ⟨prime_2, ⟨prime_27551, trivial⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1432679 : Nat.Prime 1432679 :=
  certified 1432679 23 21 [2, 13, 55103] (by decide) (by decide)
    ⟨prime_2, ⟨prime_13, ⟨prime_55103, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_11461433 : Nat.Prime 11461433 :=
  certified 11461433 3 24 [2, 2, 2, 1432679] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_1432679, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1381 : Nat.Prime 1381 := by norm_num

private theorem prime_1969307 : Nat.Prime 1969307 :=
  certified 1969307 2 21 [2, 23, 31, 1381] (by decide) (by decide)
    ⟨prime_2, ⟨prime_23, ⟨prime_31, ⟨prime_1381, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_15754457 : Nat.Prime 15754457 :=
  certified 15754457 3 24 [2, 2, 2, 1969307] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_1969307, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4129 : Nat.Prime 4129 := by norm_num

private theorem prime_49549 : Nat.Prime 49549 :=
  certified 49549 6 16 [2, 2, 3, 4129] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_4129, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_28837519 : Nat.Prime 28837519 :=
  certified 28837519 7 25 [2, 3, 97, 49549] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_97, ⟨prime_49549, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1733 : Nat.Prime 1733 := by norm_num

private theorem prime_242621 : Nat.Prime 242621 :=
  certified 242621 2 18 [2, 2, 5, 7, 1733] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_7, ⟨prime_1733, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_31055489 : Nat.Prime 31055489 :=
  certified 31055489 3 25 [2, 2, 2, 2, 2, 2, 2, 242621] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_242621, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_9811 : Nat.Prime 9811 := by norm_num

private theorem prime_56040433 : Nat.Prime 56040433 :=
  certified 56040433 5 26 [2, 2, 2, 2, 3, 7, 17, 9811] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_7, ⟨prime_17, ⟨prime_9811, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_83 : Nat.Prime 83 := by norm_num

private theorem prime_6133 : Nat.Prime 6133 := by norm_num

private theorem prime_245321 : Nat.Prime 245321 :=
  certified 245321 3 18 [2, 2, 2, 5, 6133] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_6133, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_203616431 : Nat.Prime 203616431 :=
  certified 203616431 7 28 [2, 5, 83, 245321] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_83, ⟨prime_245321, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_37 : Nat.Prime 37 := by norm_num

private theorem prime_81551 : Nat.Prime 81551 :=
  certified 81551 7 17 [2, 5, 5, 7, 233] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_5, ⟨prime_7, ⟨prime_233, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_416399407 : Nat.Prime 416399407 :=
  certified 416399407 3 29 [2, 3, 23, 37, 81551] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_23, ⟨prime_37, ⟨prime_81551, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4001 : Nat.Prime 4001 := by norm_num

private theorem prime_72019 : Nat.Prime 72019 :=
  certified 72019 2 17 [2, 3, 3, 4001] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_4001, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_489009011 : Nat.Prime 489009011 :=
  certified 489009011 7 29 [2, 5, 7, 97, 72019] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_7, ⟨prime_97, ⟨prime_72019, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_463 : Nat.Prime 463 := by norm_num

private theorem prime_4861 : Nat.Prime 4861 := by norm_num

private theorem prime_499642747 : Nat.Prime 499642747 :=
  certified 499642747 3 29 [2, 3, 37, 463, 4861] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_37, ⟨prime_463, ⟨prime_4861, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_173 : Nat.Prime 173 := by norm_num

private theorem prime_2407469 : Nat.Prime 2407469 :=
  certified 2407469 2 22 [2, 2, 7, 7, 71, 173] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_7, ⟨prime_7, ⟨prime_71, ⟨prime_173, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1040026609 : Nat.Prime 1040026609 :=
  certified 1040026609 7 30 [2, 2, 2, 2, 3, 3, 3, 2407469] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_2407469, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1447 : Nat.Prime 1447 := by norm_num

private theorem prime_4789 : Nat.Prime 4789 := by norm_num

private theorem prime_19157 : Nat.Prime 19157 :=
  certified 19157 2 15 [2, 2, 4789] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_4789, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_221761433 : Nat.Prime 221761433 :=
  certified 221761433 3 28 [2, 2, 2, 1447, 19157] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_1447, ⟨prime_19157, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1330568599 : Nat.Prime 1330568599 :=
  certified 1330568599 3 31 [2, 3, 221761433] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_221761433, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_229 : Nat.Prime 229 := by norm_num

private theorem prime_6737 : Nat.Prime 6737 := by norm_num

private theorem prime_3085547 : Nat.Prime 3085547 :=
  certified 3085547 2 22 [2, 229, 6737] (by decide) (by decide)
    ⟨prime_2, ⟨prime_229, ⟨prime_6737, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2579517293 : Nat.Prime 2579517293 :=
  certified 2579517293 2 32 [2, 2, 11, 19, 3085547] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_11, ⟨prime_19, ⟨prime_3085547, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_421 : Nat.Prime 421 := by norm_num

private theorem prime_773 : Nat.Prime 773 := by norm_num

private theorem prime_18553 : Nat.Prime 18553 :=
  certified 18553 5 15 [2, 2, 2, 3, 773] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_773, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_31243253 : Nat.Prime 31243253 :=
  certified 31243253 2 25 [2, 2, 421, 18553] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_421, ⟨prime_18553, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2811892771 : Nat.Prime 2811892771 :=
  certified 2811892771 2 32 [2, 3, 3, 5, 31243253] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_31243253, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_389 : Nat.Prime 389 := by norm_num

private theorem prime_3809089 : Nat.Prime 3809089 :=
  certified 3809089 13 22 [2, 2, 2, 2, 2, 2, 3, 3, 17, 389] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_17, ⟨prime_389, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_15236357 : Nat.Prime 15236357 :=
  certified 15236357 2 24 [2, 2, 3809089] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3809089, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_4205234533 : Nat.Prime 4205234533 :=
  certified 4205234533 2 32 [2, 2, 3, 23, 15236357] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_23, ⟨prime_15236357, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2081 : Nat.Prime 2081 := by norm_num

private theorem prime_3719 : Nat.Prime 3719 := by norm_num

private theorem prime_216698693 : Nat.Prime 216698693 :=
  certified 216698693 2 28 [2, 2, 7, 2081, 3719] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_7, ⟨prime_2081, ⟨prime_3719, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_5634166019 : Nat.Prime 5634166019 :=
  certified 5634166019 2 33 [2, 13, 216698693] (by decide) (by decide)
    ⟨prime_2, ⟨prime_13, ⟨prime_216698693, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_149 : Nat.Prime 149 := by norm_num

private theorem prime_5153 : Nat.Prime 5153 := by norm_num

private theorem prime_428523481 : Nat.Prime 428523481 :=
  certified 428523481 17 29 [2, 2, 2, 3, 3, 3, 5, 7, 11, 5153] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_11, ⟨prime_5153, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_127699997339 : Nat.Prime 127699997339 :=
  certified 127699997339 2 37 [2, 149, 428523481] (by decide) (by decide)
    ⟨prime_2, ⟨prime_149, ⟨prime_428523481, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3541 : Nat.Prime 3541 := by norm_num

private theorem prime_4519 : Nat.Prime 4519 := by norm_num

private theorem prime_18077 : Nat.Prime 18077 :=
  certified 18077 2 15 [2, 2, 4519] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_4519, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_152601406289 : Nat.Prime 152601406289 :=
  certified 152601406289 3 38 [2, 2, 2, 2, 149, 3541, 18077] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_149, ⟨prime_3541, ⟨prime_18077, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1627 : Nat.Prime 1627 := by norm_num

private theorem prime_30941 : Nat.Prime 30941 :=
  certified 30941 2 15 [2, 2, 5, 7, 13, 17] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_7, ⟨prime_13, ⟨prime_17, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_341614073503 : Nat.Prime 341614073503 :=
  certified 341614073503 3 39 [2, 3, 3, 13, 29, 1627, 30941] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_13, ⟨prime_29, ⟨prime_1627, ⟨prime_30941, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3416140735031 : Nat.Prime 3416140735031 :=
  certified 3416140735031 13 42 [2, 5, 341614073503] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_341614073503, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_853 : Nat.Prime 853 := by norm_num

private theorem prime_877 : Nat.Prime 877 := by norm_num

private theorem prime_2699 : Nat.Prime 2699 := by norm_num

private theorem prime_3759509492579 : Nat.Prime 3759509492579 :=
  certified 3759509492579 6 42 [2, 7, 7, 19, 853, 877, 2699] (by decide) (by decide)
    ⟨prime_2, ⟨prime_7, ⟨prime_7, ⟨prime_19, ⟨prime_853, ⟨prime_877, ⟨prime_2699, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6011 : Nat.Prime 6011 := by norm_num

private theorem prime_3461 : Nat.Prime 3461 := by norm_num

private theorem prime_69221 : Nat.Prime 69221 :=
  certified 69221 2 17 [2, 2, 5, 3461] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_5, ⟨prime_3461, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2630399 : Nat.Prime 2630399 :=
  certified 2630399 7 22 [2, 19, 69221] (by decide) (by decide)
    ⟨prime_2, ⟨prime_19, ⟨prime_69221, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_3763096156583 : Nat.Prime 3763096156583 :=
  certified 3763096156583 5 42 [2, 7, 17, 6011, 2630399] (by decide) (by decide)
    ⟨prime_2, ⟨prime_7, ⟨prime_17, ⟨prime_6011, ⟨prime_2630399, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_223 : Nat.Prime 223 := by norm_num

private theorem prime_92413 : Nat.Prime 92413 :=
  certified 92413 2 17 [2, 2, 3, 3, 17, 151] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_17, ⟨prime_151, trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_82432397 : Nat.Prime 82432397 :=
  certified 82432397 2 27 [2, 2, 223, 92413] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_223, ⟨prime_92413, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_93478338199 : Nat.Prime 93478338199 :=
  certified 93478338199 12 37 [2, 3, 3, 3, 3, 7, 82432397] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_7, ⟨prime_82432397, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6543483673931 : Nat.Prime 6543483673931 :=
  certified 6543483673931 2 43 [2, 5, 7, 93478338199] (by decide) (by decide)
    ⟨prime_2, ⟨prime_5, ⟨prime_7, ⟨prime_93478338199, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_6832281470059 : Nat.Prime 6832281470059 :=
  certified 6832281470059 2 43 [2, 3, 3, 3, 11, 19, 4201, 144103] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_3, ⟨prime_11, ⟨prime_19, ⟨prime_4201, ⟨prime_144103, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_733 : Nat.Prime 733 := by norm_num

private theorem prime_3469 : Nat.Prime 3469 := by norm_num

private theorem prime_1519423 : Nat.Prime 1519423 :=
  certified 1519423 3 21 [2, 3, 73, 3469] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_73, ⟨prime_3469, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_10228561149857 : Nat.Prime 10228561149857 :=
  certified 10228561149857 3 44 [2, 2, 2, 2, 2, 7, 41, 733, 1519423] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_7, ⟨prime_41, ⟨prime_733, ⟨prime_1519423, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_2267 : Nat.Prime 2267 := by norm_num

private theorem prime_4933 : Nat.Prime 4933 := by norm_num

private theorem prime_59197 : Nat.Prime 59197 :=
  certified 59197 2 16 [2, 2, 3, 4933] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_3, ⟨prime_4933, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_1815799 : Nat.Prime 1815799 :=
  certified 1815799 6 21 [2, 3, 47, 47, 137] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_47, ⟨prime_47, ⟨prime_137, trivial⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_32684383 : Nat.Prime 32684383 :=
  certified 32684383 5 25 [2, 3, 3, 1815799] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_3, ⟨prime_1815799, trivial⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_196106299 : Nat.Prime 196106299 :=
  certified 196106299 3 28 [2, 3, 32684383] (by decide) (by decide)
    ⟨prime_2, ⟨prime_3, ⟨prime_32684383, trivial⟩⟩⟩ (by decide +kernel) (by decide +kernel)

private theorem prime_7789946459403533897 : Nat.Prime 7789946459403533897 :=
  certified 7789946459403533897 3 63 [2, 2, 2, 37, 2267, 59197, 196106299] (by decide) (by decide)
    ⟨prime_2, ⟨prime_2, ⟨prime_2, ⟨prime_37, ⟨prime_2267, ⟨prime_59197, ⟨prime_196106299, trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel) (by decide +kernel)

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


def base : ℕ := 70020105129170771310930252

def endpoint : ℕ := 70020109024144003450363103

private def factors : List (ℕ × ℕ) := [
  (2,20),
  (3,10),
  (5,6),
  (7,3),
  (11,2),
  (13,1),
  (17,1),
  (19,1),
  (23,1),
  (29,1),
  (41,1),
  (43,2),
  (47,1),
  (71,1),
  (79,1),
  (89,1),
  (107,1),
  (127,1),
  (137,1),
  (151,1),
  (157,1),
  (163,1),
  (191,1),
  (293,1),
  (311,1),
  (347,1),
  (379,1),
  (563,1),
  (829,1),
  (1373,1),
  (4201,1),
  (4817,1),
  (5009,1),
  (5351,1),
  (5503,1),
  (6481,1),
  (7129,1),
  (8963,1),
  (10301,1),
  (11489,1),
  (12583,1),
  (22907,1),
  (35083,1),
  (40639,1),
  (41023,1),
  (51383,1),
  (53309,1),
  (95717,1),
  (140729,1),
  (144103,1),
  (150077,1),
  (184157,1),
  (227719,1),
  (230203,1),
  (390809,1),
  (407707,1),
  (667103,1),
  (1051277,1),
  (1183993,1),
  (2279447,1),
  (4036171,1),
  (4814779,1),
  (9531773,1),
  (11461433,1),
  (15754457,1),
  (28837519,1),
  (31055489,1),
  (56040433,1),
  (203616431,1),
  (416399407,1),
  (489009011,1),
  (499642747,1),
  (1040026609,1),
  (1330568599,1),
  (2579517293,1),
  (2811892771,1),
  (4205234533,1),
  (5634166019,1),
  (127699997339,1),
  (152601406289,1),
  (341614073503,1),
  (3416140735031,1),
  (3759509492579,1),
  (3763096156583,1),
  (6543483673931,1),
  (6832281470059,1),
  (10228561149857,1),
  (7789946459403533897,1)]

private theorem prime_factors : primes factors :=
  ⟨prime_2, ⟨prime_3, ⟨prime_5, ⟨prime_7, ⟨prime_11, ⟨prime_13, ⟨prime_17, ⟨prime_19, ⟨prime_23, ⟨prime_29, ⟨prime_41, ⟨prime_43, ⟨prime_47, ⟨prime_71, ⟨prime_79, ⟨prime_89, ⟨prime_107, ⟨prime_127, ⟨prime_137, ⟨prime_151, ⟨prime_157, ⟨prime_163, ⟨prime_191, ⟨prime_293, ⟨prime_311, ⟨prime_347, ⟨prime_379, ⟨prime_563, ⟨prime_829, ⟨prime_1373, ⟨prime_4201, ⟨prime_4817, ⟨prime_5009, ⟨prime_5351, ⟨prime_5503, ⟨prime_6481, ⟨prime_7129, ⟨prime_8963, ⟨prime_10301, ⟨prime_11489, ⟨prime_12583, ⟨prime_22907, ⟨prime_35083, ⟨prime_40639, ⟨prime_41023, ⟨prime_51383, ⟨prime_53309, ⟨prime_95717, ⟨prime_140729, ⟨prime_144103, ⟨prime_150077, ⟨prime_184157, ⟨prime_227719, ⟨prime_230203, ⟨prime_390809, ⟨prime_407707, ⟨prime_667103, ⟨prime_1051277, ⟨prime_1183993, ⟨prime_2279447, ⟨prime_4036171, ⟨prime_4814779, ⟨prime_9531773, ⟨prime_11461433, ⟨prime_15754457, ⟨prime_28837519, ⟨prime_31055489, ⟨prime_56040433, ⟨prime_203616431, ⟨prime_416399407, ⟨prime_489009011, ⟨prime_499642747, ⟨prime_1040026609, ⟨prime_1330568599, ⟨prime_2579517293, ⟨prime_2811892771, ⟨prime_4205234533, ⟨prime_5634166019, ⟨prime_127699997339, ⟨prime_152601406289, ⟨prime_341614073503, ⟨prime_3416140735031, ⟨prime_3759509492579, ⟨prime_3763096156583, ⟨prime_6543483673931, ⟨prime_6832281470059, ⟨prime_10228561149857, ⟨prime_7789946459403533897, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem pays : base.descFactorial 19 ∣ endpoint.centralBinom := by
  rw [show base.descFactorial 19 = value factors by decide +kernel]
  exact dvd_of_checked endpoint factors prime_factors (by decide +kernel)

/-- A single base-p cut cannot reach the upper half anywhere in a certified interval. -/
theorem no_cut {q lo hi m : ℕ} (bounds : lo ≤ m ∧ m < hi)
    (endpointBound : 2*(hi-1) < 2*(q*(lo/q))+q) : 2*(m%q)<q := by
  have hdiv : lo / q ≤ m / q := Nat.div_le_div_right bounds.1
  have hmul := Nat.mul_le_mul_left q hdiv
  have h := Nat.mod_add_div m q
  omega

/-- Each cut stays in one lower-half interval, so the prime cannot divide any B(m). -/
theorem misses {p lo hi : ℕ} (hp : p.Prime)
    (tests : ∀ j : Fin (Nat.log p (hi+hi)+1), 0<j.val →
      2*(hi-1)<2*(p^j.val*(lo/p^j.val))+p^j.val)
    {m : ℕ} (hm : lo ≤ m ∧ m < hi) : ¬p ∣ m.centralBinom := by
  intro h
  have hv := (hp.pow_dvd_iff_le_factorization m.centralBinom_ne_zero).mp
    (show p^1 ∣ m.centralBinom by simpa using h)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose hp (show m ≤ m+m by omega) (Nat.lt_succ_self _)] at hv
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hv
  obtain ⟨hb,hc⟩ := Finset.mem_filter.mp hj
  obtain ⟨hpos,hmax⟩ := Finset.mem_Ico.mp hb
  have hlog := Nat.log_mono_right (b := p) (show m+m ≤ hi+hi by omega)
  have hlow := no_cut hm (tests ⟨j, by omega⟩ hpos)
  simp only [Nat.add_sub_cancel_left] at hc
  change 2*(m%p^j)<p^j at hlow
  omega

theorem first : IsLeast {m : ℕ | base ≤ m ∧ base.descFactorial 19 ∣ m.centralBinom} endpoint := by
  refine ⟨⟨by decide, pays⟩, ?_⟩
  intro m hm
  obtain ⟨lower, divides⟩ := hm
  change 70020105129170771310930252 ≤ m at lower
  change 70020109024144003450363103 ≤ m
  by_contra! small
  by_cases h0 : m < 70020109024144001012697183
  · have hd : 7789946459403533897 ∣ base.descFactorial 19 := by decide +kernel
    exact misses (lo := 70020105129170771310930252) (hi := 70020109024144001012697183) prime_7789946459403533897 (by decide +kernel)
      (show 70020105129170771310930252 ≤ m ∧ m < 70020109024144001012697183 by omega) (hd.trans divides)
  by_cases h1 : m < 70020109024144002488997572
  · have hd : 4205234533 ∣ base.descFactorial 19 := by decide +kernel
    exact misses (lo := 70020109024144001012697183) (hi := 70020109024144002488997572) prime_4205234533 (by decide +kernel)
      (show 70020109024144001012697183 ≤ m ∧ m < 70020109024144002488997572 by omega) (hd.trans divides)
  by_cases h2 : m < 70020109024144003450362780
  · have hd : 2811892771 ∣ base.descFactorial 19 := by decide +kernel
    exact misses (lo := 70020109024144002488997572) (hi := 70020109024144003450362780) prime_2811892771 (by decide +kernel)
      (show 70020109024144002488997572 ≤ m ∧ m < 70020109024144003450362780 by omega) (hd.trans divides)
  by_cases h3 : m < 70020109024144003450363103
  · have hd : 11489 ∣ base.descFactorial 19 := by decide +kernel
    exact misses (lo := 70020109024144003450362780) (hi := 70020109024144003450363103) prime_11489 (by decide +kernel)
      (show 70020109024144003450362780 ≤ m ∧ m < 70020109024144003450363103 by omega) (hd.trans divides)
  omega

#print axioms no_cut
#print axioms misses
#print axioms pays
#print axioms first

/-- At a doubled integer one above an odd prime power, all cuts through its exponent carry. -/
theorem least_prime_power {p r s : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hs : 2*s=p^r+1) : IsLeast {m : ℕ | p^r ∣ m.centralBinom} s := by
  constructor
  · change p^r ∣ s.centralBinom
    apply (hp.pow_dvd_iff_le_factorization s.centralBinom_ne_zero).mpr
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
      Nat.factorization_choose hp (show s ≤ s+s by omega) (Nat.lt_succ_self _)]
    have hlog := Nat.le_log_of_pow_le hp.one_lt (show p^r ≤ s+s by omega)
    have hsub : Finset.Ico 1 (r+1) ⊆
        (Finset.Ico 1 (Nat.log p (s+s)+1)).filter
          (fun j => p^j ≤ s%p^j + (s+s-s)%p^j) := by
      intro j hj
      obtain ⟨hj1,hjr⟩ := Finset.mem_Ico.mp hj
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, ?_⟩
      have hq : 1 < p^j := one_lt_pow₀ hp.one_lt (by omega)
      have hd := pow_dvd_pow p (show j ≤ r by omega)
      have hred : (s%p^j+s%p^j)%p^j=1 := by
        rw [← Nat.add_mod]
        rw [show s+s=p^r+1 by omega,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,
          Nat.mod_mod,Nat.mod_eq_of_lt hq]
      simp only [Nat.add_sub_cancel_left]
      by_contra! small
      rw [Nat.mod_eq_of_lt small] at hred
      omega
    simpa using Finset.card_le_card hsub
  · intro m hm
    change p^r ∣ m.centralBinom at hm
    have hv := (hp.pow_dvd_iff_le_factorization m.centralBinom_ne_zero).mp hm
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
      Nat.factorization_choose hp (show m ≤ m+m by omega) (Nat.lt_succ_self _)] at hv
    have hcard := Finset.card_filter_le (Finset.Ico 1 (Nat.log p (m+m)+1))
      (fun j => p^j ≤ m%p^j+(m+m-m)%p^j)
    change r ≤ ((Finset.Ico 1 (Nat.log p (m+m)+1)).filter (fun j => p^j ≤ m%p^j+(m+m-m)%p^j)).card at hv
    rw [Nat.card_Ico] at hcard
    have bound : r ≤ Nat.log p (m+m) := by omega
    have hn : m+m ≠ 0 := by
      intro h
      simp [h] at bound
      omega
    have := Nat.pow_le_of_le_log hn bound
    omega

#print axioms least_prime_power

/- The valuation transfer below is from Erdos396WindowCapacity.lean. -/
private theorem mulVal {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (a*b).factorization p = a.factorization p + b.factorization p := by
  simp [Nat.factorization_mul ha hb]

/-- Moving a multiple of p fewer than p/2 positions preserves its binomial valuation. -/
theorem intrinsic_transfer {p x : ℕ} (hx : p ∣ x) (i : ℕ) (hi : 2*i<p) :
    (x+i).centralBinom.factorization p = x.centralBinom.factorization p := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : ¬ p ∣ x+i+1 := by
      rw [Nat.add_assoc, Nat.dvd_add_right hx]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have h2 : ¬ p ∣ 2*(x+i)+1 := by
      rw [Nat.mul_add, Nat.add_assoc, Nat.dvd_add_right (dvd_mul_of_dvd_right hx 2)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have h3 : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hv := congrArg (fun a : ℕ => a.factorization p) (Nat.succ_mul_centralBinom_succ (x+i))
    simp only [mulVal (Nat.succ_ne_zero _) (Nat.centralBinom_ne_zero _),
      mulVal (Nat.mul_ne_zero (by decide : (2:ℕ) ≠ 0) (Nat.succ_ne_zero _)) (Nat.centralBinom_ne_zero _),
      mulVal (by decide : (2:ℕ) ≠ 0) (Nat.succ_ne_zero _), Nat.factorization_eq_zero_of_not_dvd h1,
      Nat.factorization_eq_zero_of_not_dvd h2, Nat.factorization_eq_zero_of_not_dvd h3, zero_add] at hv
    exact hv.trans (ih (by omega))

private lemma row_of_prime {p n L : ℕ} (prime : p.Prime) (h : p ∣ n.descFactorial L) :
    ∃ i < L, p ∣ n-i := by
  induction L with
  | zero => exact (prime.not_dvd_one h).elim
  | succ L ih =>
    rw [Nat.descFactorial_succ] at h
    rcases prime.dvd_mul.mp h with last | prev
    · exact ⟨L, by omega, last⟩
    · obtain ⟨i,hi,hd⟩ := ih prev
      exact ⟨i, by omega, hd⟩

/-- A forward witness recovers the exact unit-window conclusion if the early endpoint
already pays all primes up to twice the displacement plus the window length. -/
theorem recover_endpoint {n L d : ℕ} (hlen : L ≤ n)
    (shifted : n.descFactorial L ∣ (n+d).centralBinom)
    (small : ∀ p, p.Prime → p ≤ 2*(d+L) →
      (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p) :
    n.descFactorial L ∣ n.centralBinom := by
  have nonzero := (Nat.descFactorial_pos.mpr hlen).ne'
  apply (Nat.factorization_le_iff_dvd nonzero n.centralBinom_ne_zero).mp
  intro p
  by_cases pr : p.Prime
  · by_cases bound : p ≤ 2*(d+L)
    · exact small p pr bound
    · by_cases hd : p ∣ n.descFactorial L
      · obtain ⟨i,hi,div⟩ := row_of_prime pr hd
        have eqn : n-i+i=n := by omega
        have left := intrinsic_transfer div i (show 2*i<p by omega)
        have right := intrinsic_transfer div (i+d) (show 2*(i+d)<p by omega)
        rw [eqn] at left
        rw [← Nat.add_assoc,eqn] at right
        have paid := (Nat.factorization_le_iff_dvd nonzero (n+d).centralBinom_ne_zero).mpr shifted p
        rwa [right,← left] at paid
      · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · simp [Nat.factorization_eq_zero_of_not_prime _ pr]

#print axioms recover_endpoint

end Erdos396ForwardEndpoint
