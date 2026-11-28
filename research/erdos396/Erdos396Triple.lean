import Mathlib

/-! Exact Lucas certificates for the six prime factors of three consecutive residuals. -/

namespace Erdos396Triple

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

private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_41 : Nat.Prime 41 := by
  apply certificate 41 6 [2, 2, 2, 5] (by decide)
  · rw [residue_spec 41 6 6 (41-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 41)^(((41 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 41 6 6 ((41-1)/2) (by decide)]
      decide +kernel
    have h5 : ((6 : ℕ) : ZMod 41)^(((41 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 41 6 6 ((41-1)/5) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, trivial⟩⟩⟩⟩

private theorem prime_83 : Nat.Prime 83 := by
  apply certificate 83 2 [2, 41] (by decide)
  · rw [residue_spec 83 2 7 (83-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 83)^(((83 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 83 2 7 ((83-1)/2) (by decide)]
      decide +kernel
    have h41 : ((2 : ℕ) : ZMod 83)^(((83 : ℕ)-1)/41) ≠ 1 := by
      rw [residue_spec 83 2 7 ((83-1)/41) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_41, h41⟩, trivial⟩⟩

private theorem prime_17 : Nat.Prime 17 := by
  apply certificate 17 3 [2, 2, 2, 2] (by decide)
  · rw [residue_spec 17 3 5 (17-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 17)^(((17 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 17 3 5 ((17-1)/2) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, trivial⟩⟩⟩⟩

private theorem prime_137 : Nat.Prime 137 := by
  apply certificate 137 3 [2, 2, 2, 17] (by decide)
  · rw [residue_spec 137 3 8 (137-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 137)^(((137 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 137 3 8 ((137-1)/2) (by decide)]
      decide +kernel
    have h17 : ((3 : ℕ) : ZMod 137)^(((137 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 137 3 8 ((137-1)/17) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_17, h17⟩, trivial⟩⟩⟩⟩

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_613 : Nat.Prime 613 := by
  apply certificate 613 2 [2, 2, 3, 3, 17] (by decide)
  · rw [residue_spec 613 2 10 (613-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 613)^(((613 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 613 2 10 ((613-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 613)^(((613 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 613 2 10 ((613-1)/3) (by decide)]
      decide +kernel
    have h17 : ((2 : ℕ) : ZMod 613)^(((613 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 613 2 10 ((613-1)/17) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_17, h17⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_13 : Nat.Prime 13 := by norm_num

private theorem prime_79 : Nat.Prime 79 := by
  apply certificate 79 3 [2, 3, 13] (by decide)
  · rw [residue_spec 79 3 7 (79-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 79)^(((79 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 79 3 7 ((79-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 79)^(((79 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 79 3 7 ((79-1)/3) (by decide)]
      decide +kernel
    have h13 : ((3 : ℕ) : ZMod 79)^(((79 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 79 3 7 ((79-1)/13) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_13, h13⟩, trivial⟩⟩⟩

private theorem prime_317 : Nat.Prime 317 := by
  apply certificate 317 2 [2, 2, 79] (by decide)
  · rw [residue_spec 317 2 9 (317-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 317)^(((317 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 317 2 9 ((317-1)/2) (by decide)]
      decide +kernel
    have h79 : ((2 : ℕ) : ZMod 317)^(((317 : ℕ)-1)/79) ≠ 1 := by
      rw [residue_spec 317 2 9 ((317-1)/79) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_79, h79⟩, trivial⟩⟩⟩

private theorem prime_44381 : Nat.Prime 44381 := by
  apply certificate 44381 2 [2, 2, 5, 7, 317] (by decide)
  · rw [residue_spec 44381 2 16 (44381-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 44381)^(((44381 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 44381 2 16 ((44381-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 44381)^(((44381 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 44381 2 16 ((44381-1)/5) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 44381)^(((44381 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 44381 2 16 ((44381-1)/7) (by decide)]
      decide +kernel
    have h317 : ((2 : ℕ) : ZMod 44381)^(((44381 : ℕ)-1)/317) ≠ 1 := by
      rw [residue_spec 44381 2 16 ((44381-1)/317) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_317, h317⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_17713 : Nat.Prime 17713 := by
  apply certificate 17713 7 [2, 2, 2, 2, 3, 3, 3, 41] (by decide)
  · rw [residue_spec 17713 7 15 (17713-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 17713)^(((17713 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 17713 7 15 ((17713-1)/2) (by decide)]
      decide +kernel
    have h3 : ((7 : ℕ) : ZMod 17713)^(((17713 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 17713 7 15 ((17713-1)/3) (by decide)]
      decide +kernel
    have h41 : ((7 : ℕ) : ZMod 17713)^(((17713 : ℕ)-1)/41) ≠ 1 := by
      rw [residue_spec 17713 7 15 ((17713-1)/41) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_41, h41⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_29 : Nat.Prime 29 := by
  apply certificate 29 2 [2, 2, 7] (by decide)
  · rw [residue_spec 29 2 5 (29-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 29)^(((29 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 29 2 5 ((29-1)/2) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 29)^(((29 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 29 2 5 ((29-1)/7) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, trivial⟩⟩⟩

private theorem prime_523 : Nat.Prime 523 := by
  apply certificate 523 2 [2, 3, 3, 29] (by decide)
  · rw [residue_spec 523 2 10 (523-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 523)^(((523 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 523 2 10 ((523-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 523)^(((523 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 523 2 10 ((523-1)/3) (by decide)]
      decide +kernel
    have h29 : ((2 : ℕ) : ZMod 523)^(((523 : ℕ)-1)/29) ≠ 1 := by
      rw [residue_spec 523 2 10 ((523-1)/29) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_29, h29⟩, trivial⟩⟩⟩⟩

private theorem prime_43 : Nat.Prime 43 := by
  apply certificate 43 3 [2, 3, 7] (by decide)
  · rw [residue_spec 43 3 6 (43-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 43)^(((43 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 43 3 6 ((43-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 43)^(((43 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 43 3 6 ((43-1)/3) (by decide)]
      decide +kernel
    have h7 : ((3 : ℕ) : ZMod 43)^(((43 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 43 3 6 ((43-1)/7) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, trivial⟩⟩⟩

private theorem prime_947 : Nat.Prime 947 := by
  apply certificate 947 2 [2, 11, 43] (by decide)
  · rw [residue_spec 947 2 10 (947-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 947)^(((947 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 947 2 10 ((947-1)/2) (by decide)]
      decide +kernel
    have h11 : ((2 : ℕ) : ZMod 947)^(((947 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 947 2 10 ((947-1)/11) (by decide)]
      decide +kernel
    have h43 : ((2 : ℕ) : ZMod 947)^(((947 : ℕ)-1)/43) ≠ 1 := by
      rw [residue_spec 947 2 10 ((947-1)/43) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_43, h43⟩, trivial⟩⟩⟩

private theorem prime_28411 : Nat.Prime 28411 := by
  apply certificate 28411 2 [2, 3, 5, 947] (by decide)
  · rw [residue_spec 28411 2 15 (28411-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 28411)^(((28411 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 28411 2 15 ((28411-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 28411)^(((28411 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 28411 2 15 ((28411-1)/3) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 28411)^(((28411 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 28411 2 15 ((28411-1)/5) (by decide)]
      decide +kernel
    have h947 : ((2 : ℕ) : ZMod 28411)^(((28411 : ℕ)-1)/947) ≠ 1 := by
      rw [residue_spec 28411 2 15 ((28411-1)/947) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_947, h947⟩, trivial⟩⟩⟩⟩

private theorem prime_284111 : Nat.Prime 284111 := by
  apply certificate 284111 11 [2, 5, 28411] (by decide)
  · rw [residue_spec 284111 11 19 (284111-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 284111)^(((284111 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 284111 11 19 ((284111-1)/2) (by decide)]
      decide +kernel
    have h5 : ((11 : ℕ) : ZMod 284111)^(((284111 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 284111 11 19 ((284111-1)/5) (by decide)]
      decide +kernel
    have h28411 : ((11 : ℕ) : ZMod 284111)^(((284111 : ℕ)-1)/28411) ≠ 1 := by
      rw [residue_spec 284111 11 19 ((284111-1)/28411) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_28411, h28411⟩, trivial⟩⟩⟩

private theorem prime_23 : Nat.Prime 23 := by
  apply certificate 23 5 [2, 11] (by decide)
  · rw [residue_spec 23 5 5 (23-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 23)^(((23 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 23 5 5 ((23-1)/2) (by decide)]
      decide +kernel
    have h11 : ((5 : ℕ) : ZMod 23)^(((23 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 23 5 5 ((23-1)/11) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, trivial⟩⟩

private theorem prime_47 : Nat.Prime 47 := by
  apply certificate 47 5 [2, 23] (by decide)
  · rw [residue_spec 47 5 6 (47-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 47)^(((47 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 47 5 6 ((47-1)/2) (by decide)]
      decide +kernel
    have h23 : ((5 : ℕ) : ZMod 47)^(((47 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 47 5 6 ((47-1)/23) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_23, h23⟩, trivial⟩⟩

private theorem prime_1129 : Nat.Prime 1129 := by
  apply certificate 1129 11 [2, 2, 2, 3, 47] (by decide)
  · rw [residue_spec 1129 11 11 (1129-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 1129)^(((1129 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1129 11 11 ((1129-1)/2) (by decide)]
      decide +kernel
    have h3 : ((11 : ℕ) : ZMod 1129)^(((1129 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1129 11 11 ((1129-1)/3) (by decide)]
      decide +kernel
    have h47 : ((11 : ℕ) : ZMod 1129)^(((1129 : ℕ)-1)/47) ≠ 1 := by
      rw [residue_spec 1129 11 11 ((1129-1)/47) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_47, h47⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_4517 : Nat.Prime 4517 := by
  apply certificate 4517 2 [2, 2, 1129] (by decide)
  · rw [residue_spec 4517 2 13 (4517-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 4517)^(((4517 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 4517 2 13 ((4517-1)/2) (by decide)]
      decide +kernel
    have h1129 : ((2 : ℕ) : ZMod 4517)^(((4517 : ℕ)-1)/1129) ≠ 1 := by
      rw [residue_spec 4517 2 13 ((4517-1)/1129) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_1129, h1129⟩, trivial⟩⟩⟩

private theorem prime_794993 : Nat.Prime 794993 := by
  apply certificate 794993 3 [2, 2, 2, 2, 11, 4517] (by decide)
  · rw [residue_spec 794993 3 20 (794993-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 794993)^(((794993 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 794993 3 20 ((794993-1)/2) (by decide)]
      decide +kernel
    have h11 : ((3 : ℕ) : ZMod 794993)^(((794993 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 794993 3 20 ((794993-1)/11) (by decide)]
      decide +kernel
    have h4517 : ((3 : ℕ) : ZMod 794993)^(((794993 : ℕ)-1)/4517) ≠ 1 := by
      rw [residue_spec 794993 3 20 ((794993-1)/4517) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_4517, h4517⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_472512208018517 : Nat.Prime 472512208018517 := by
  apply certificate 472512208018517 2 [2, 2, 523, 284111, 794993] (by decide)
  · rw [residue_spec 472512208018517 2 49 (472512208018517-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 472512208018517)^(((472512208018517 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 472512208018517 2 49 ((472512208018517-1)/2) (by decide)]
      decide +kernel
    have h523 : ((2 : ℕ) : ZMod 472512208018517)^(((472512208018517 : ℕ)-1)/523) ≠ 1 := by
      rw [residue_spec 472512208018517 2 49 ((472512208018517-1)/523) (by decide)]
      decide +kernel
    have h284111 : ((2 : ℕ) : ZMod 472512208018517)^(((472512208018517 : ℕ)-1)/284111) ≠ 1 := by
      rw [residue_spec 472512208018517 2 49 ((472512208018517-1)/284111) (by decide)]
      decide +kernel
    have h794993 : ((2 : ℕ) : ZMod 472512208018517)^(((472512208018517 : ℕ)-1)/794993) ≠ 1 := by
      rw [residue_spec 472512208018517 2 49 ((472512208018517-1)/794993) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_523, h523⟩, ⟨⟨prime_284111, h284111⟩, ⟨⟨prime_794993, h794993⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_398732921431385063202522094132343 : Nat.Prime 398732921431385063202522094132343 := by
  apply certificate 398732921431385063202522094132343 7 [2, 7, 11, 83, 137, 613, 44381, 17713, 472512208018517] (by decide)
  · rw [residue_spec 398732921431385063202522094132343 7 109 (398732921431385063202522094132343-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 398732921431385063202522094132343)^(((398732921431385063202522094132343 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 398732921431385063202522094132343 7 109 ((398732921431385063202522094132343-1)/2) (by decide)]
      decide +kernel
    have h7 : ((7 : ℕ) : ZMod 398732921431385063202522094132343)^(((398732921431385063202522094132343 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 398732921431385063202522094132343 7 109 ((398732921431385063202522094132343-1)/7) (by decide)]
      decide +kernel
    have h11 : ((7 : ℕ) : ZMod 398732921431385063202522094132343)^(((398732921431385063202522094132343 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 398732921431385063202522094132343 7 109 ((398732921431385063202522094132343-1)/11) (by decide)]
      decide +kernel
    have h83 : ((7 : ℕ) : ZMod 398732921431385063202522094132343)^(((398732921431385063202522094132343 : ℕ)-1)/83) ≠ 1 := by
      rw [residue_spec 398732921431385063202522094132343 7 109 ((398732921431385063202522094132343-1)/83) (by decide)]
      decide +kernel
    have h137 : ((7 : ℕ) : ZMod 398732921431385063202522094132343)^(((398732921431385063202522094132343 : ℕ)-1)/137) ≠ 1 := by
      rw [residue_spec 398732921431385063202522094132343 7 109 ((398732921431385063202522094132343-1)/137) (by decide)]
      decide +kernel
    have h613 : ((7 : ℕ) : ZMod 398732921431385063202522094132343)^(((398732921431385063202522094132343 : ℕ)-1)/613) ≠ 1 := by
      rw [residue_spec 398732921431385063202522094132343 7 109 ((398732921431385063202522094132343-1)/613) (by decide)]
      decide +kernel
    have h44381 : ((7 : ℕ) : ZMod 398732921431385063202522094132343)^(((398732921431385063202522094132343 : ℕ)-1)/44381) ≠ 1 := by
      rw [residue_spec 398732921431385063202522094132343 7 109 ((398732921431385063202522094132343-1)/44381) (by decide)]
      decide +kernel
    have h17713 : ((7 : ℕ) : ZMod 398732921431385063202522094132343)^(((398732921431385063202522094132343 : ℕ)-1)/17713) ≠ 1 := by
      rw [residue_spec 398732921431385063202522094132343 7 109 ((398732921431385063202522094132343-1)/17713) (by decide)]
      decide +kernel
    have h472512208018517 : ((7 : ℕ) : ZMod 398732921431385063202522094132343)^(((398732921431385063202522094132343 : ℕ)-1)/472512208018517) ≠ 1 := by
      rw [residue_spec 398732921431385063202522094132343 7 109 ((398732921431385063202522094132343-1)/472512208018517) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_83, h83⟩, ⟨⟨prime_137, h137⟩, ⟨⟨prime_613, h613⟩, ⟨⟨prime_44381, h44381⟩, ⟨⟨prime_17713, h17713⟩, ⟨⟨prime_472512208018517, h472512208018517⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_577 : Nat.Prime 577 := by
  apply certificate 577 5 [2, 2, 2, 2, 2, 2, 3, 3] (by decide)
  · rw [residue_spec 577 5 10 (577-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 577)^(((577 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 577 5 10 ((577-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 577)^(((577 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 577 5 10 ((577-1)/3) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_769 : Nat.Prime 769 := by
  apply certificate 769 11 [2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide)
  · rw [residue_spec 769 11 10 (769-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 769)^(((769 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 769 11 10 ((769-1)/2) (by decide)]
      decide +kernel
    have h3 : ((11 : ℕ) : ZMod 769)^(((769 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 769 11 10 ((769-1)/3) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_859 : Nat.Prime 859 := by
  apply certificate 859 2 [2, 3, 11, 13] (by decide)
  · rw [residue_spec 859 2 10 (859-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 859)^(((859 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 859 2 10 ((859-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 859)^(((859 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 859 2 10 ((859-1)/3) (by decide)]
      decide +kernel
    have h11 : ((2 : ℕ) : ZMod 859)^(((859 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 859 2 10 ((859-1)/11) (by decide)]
      decide +kernel
    have h13 : ((2 : ℕ) : ZMod 859)^(((859 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 859 2 10 ((859-1)/13) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_13, h13⟩, trivial⟩⟩⟩⟩

private theorem prime_46239971 : Nat.Prime 46239971 := by
  apply certificate 46239971 6 [2, 5, 7, 769, 859] (by decide)
  · rw [residue_spec 46239971 6 26 (46239971-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 46239971)^(((46239971 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 46239971 6 26 ((46239971-1)/2) (by decide)]
      decide +kernel
    have h5 : ((6 : ℕ) : ZMod 46239971)^(((46239971 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 46239971 6 26 ((46239971-1)/5) (by decide)]
      decide +kernel
    have h7 : ((6 : ℕ) : ZMod 46239971)^(((46239971 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 46239971 6 26 ((46239971-1)/7) (by decide)]
      decide +kernel
    have h769 : ((6 : ℕ) : ZMod 46239971)^(((46239971 : ℕ)-1)/769) ≠ 1 := by
      rw [residue_spec 46239971 6 26 ((46239971-1)/769) (by decide)]
      decide +kernel
    have h859 : ((6 : ℕ) : ZMod 46239971)^(((46239971 : ℕ)-1)/859) ≠ 1 := by
      rw [residue_spec 46239971 6 26 ((46239971-1)/859) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_769, h769⟩, ⟨⟨prime_859, h859⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_173 : Nat.Prime 173 := by
  apply certificate 173 2 [2, 2, 43] (by decide)
  · rw [residue_spec 173 2 8 (173-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 173)^(((173 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 173 2 8 ((173-1)/2) (by decide)]
      decide +kernel
    have h43 : ((2 : ℕ) : ZMod 173)^(((173 : ℕ)-1)/43) ≠ 1 := by
      rw [residue_spec 173 2 8 ((173-1)/43) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_43, h43⟩, trivial⟩⟩⟩

private theorem prime_1039 : Nat.Prime 1039 := by
  apply certificate 1039 3 [2, 3, 173] (by decide)
  · rw [residue_spec 1039 3 11 (1039-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 1039)^(((1039 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1039 3 11 ((1039-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 1039)^(((1039 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1039 3 11 ((1039-1)/3) (by decide)]
      decide +kernel
    have h173 : ((3 : ℕ) : ZMod 1039)^(((1039 : ℕ)-1)/173) ≠ 1 := by
      rw [residue_spec 1039 3 11 ((1039-1)/173) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_173, h173⟩, trivial⟩⟩⟩

private theorem prime_10391 : Nat.Prime 10391 := by
  apply certificate 10391 19 [2, 5, 1039] (by decide)
  · rw [residue_spec 10391 19 14 (10391-1) (by decide)]
    decide +kernel
  · have h2 : ((19 : ℕ) : ZMod 10391)^(((10391 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 10391 19 14 ((10391-1)/2) (by decide)]
      decide +kernel
    have h5 : ((19 : ℕ) : ZMod 10391)^(((10391 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 10391 19 14 ((10391-1)/5) (by decide)]
      decide +kernel
    have h1039 : ((19 : ℕ) : ZMod 10391)^(((10391 : ℕ)-1)/1039) ≠ 1 := by
      rw [residue_spec 10391 19 14 ((10391-1)/1039) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_1039, h1039⟩, trivial⟩⟩⟩

private theorem prime_62347 : Nat.Prime 62347 := by
  apply certificate 62347 3 [2, 3, 10391] (by decide)
  · rw [residue_spec 62347 3 16 (62347-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 62347)^(((62347 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 62347 3 16 ((62347-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 62347)^(((62347 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 62347 3 16 ((62347-1)/3) (by decide)]
      decide +kernel
    have h10391 : ((3 : ℕ) : ZMod 62347)^(((62347 : ℕ)-1)/10391) ≠ 1 := by
      rw [residue_spec 62347 3 16 ((62347-1)/10391) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_10391, h10391⟩, trivial⟩⟩⟩

private theorem prime_19 : Nat.Prime 19 := by
  apply certificate 19 2 [2, 3, 3] (by decide)
  · rw [residue_spec 19 2 5 (19-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 19)^(((19 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 19 2 5 ((19-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 19)^(((19 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 19 2 5 ((19-1)/3) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, trivial⟩⟩⟩

private theorem prime_31 : Nat.Prime 31 := by
  apply certificate 31 3 [2, 3, 5] (by decide)
  · rw [residue_spec 31 3 5 (31-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 31)^(((31 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 31 3 5 ((31-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 31)^(((31 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 31 3 5 ((31-1)/3) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 31)^(((31 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 31 3 5 ((31-1)/5) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, trivial⟩⟩⟩

private theorem prime_199 : Nat.Prime 199 := by
  apply certificate 199 3 [2, 3, 3, 11] (by decide)
  · rw [residue_spec 199 3 8 (199-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 199)^(((199 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 199 3 8 ((199-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 199)^(((199 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 199 3 8 ((199-1)/3) (by decide)]
      decide +kernel
    have h11 : ((3 : ℕ) : ZMod 199)^(((199 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 199 3 8 ((199-1)/11) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_11, h11⟩, trivial⟩⟩⟩⟩

private theorem prime_797 : Nat.Prime 797 := by
  apply certificate 797 2 [2, 2, 199] (by decide)
  · rw [residue_spec 797 2 10 (797-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 797)^(((797 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 797 2 10 ((797-1)/2) (by decide)]
      decide +kernel
    have h199 : ((2 : ℕ) : ZMod 797)^(((797 : ℕ)-1)/199) ≠ 1 := by
      rw [residue_spec 797 2 10 ((797-1)/199) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_199, h199⟩, trivial⟩⟩⟩

private theorem prime_35069 : Nat.Prime 35069 := by
  apply certificate 35069 2 [2, 2, 11, 797] (by decide)
  · rw [residue_spec 35069 2 16 (35069-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 35069)^(((35069 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 35069 2 16 ((35069-1)/2) (by decide)]
      decide +kernel
    have h11 : ((2 : ℕ) : ZMod 35069)^(((35069 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 35069 2 16 ((35069-1)/11) (by decide)]
      decide +kernel
    have h797 : ((2 : ℕ) : ZMod 35069)^(((35069 : ℕ)-1)/797) ≠ 1 := by
      rw [residue_spec 35069 2 16 ((35069-1)/797) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_797, h797⟩, trivial⟩⟩⟩⟩

private theorem prime_70139 : Nat.Prime 70139 := by
  apply certificate 70139 2 [2, 35069] (by decide)
  · rw [residue_spec 70139 2 17 (70139-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 70139)^(((70139 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 70139 2 17 ((70139-1)/2) (by decide)]
      decide +kernel
    have h35069 : ((2 : ℕ) : ZMod 70139)^(((70139 : ℕ)-1)/35069) ≠ 1 := by
      rw [residue_spec 70139 2 17 ((70139-1)/35069) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_35069, h35069⟩, trivial⟩⟩

private theorem prime_487 : Nat.Prime 487 := by
  apply certificate 487 3 [2, 3, 3, 3, 3, 3] (by decide)
  · rw [residue_spec 487 3 9 (487-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 487)^(((487 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 487 3 9 ((487-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 487)^(((487 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 487 3 9 ((487-1)/3) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_4871 : Nat.Prime 4871 := by
  apply certificate 4871 11 [2, 5, 487] (by decide)
  · rw [residue_spec 4871 11 13 (4871-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 4871)^(((4871 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 4871 11 13 ((4871-1)/2) (by decide)]
      decide +kernel
    have h5 : ((11 : ℕ) : ZMod 4871)^(((4871 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 4871 11 13 ((4871-1)/5) (by decide)]
      decide +kernel
    have h487 : ((11 : ℕ) : ZMod 4871)^(((4871 : ℕ)-1)/487) ≠ 1 := by
      rw [residue_spec 4871 11 13 ((4871-1)/487) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_487, h487⟩, trivial⟩⟩⟩

private theorem prime_10521361 : Nat.Prime 10521361 := by
  apply certificate 10521361 23 [2, 2, 2, 2, 3, 3, 3, 5, 4871] (by decide)
  · rw [residue_spec 10521361 23 24 (10521361-1) (by decide)]
    decide +kernel
  · have h2 : ((23 : ℕ) : ZMod 10521361)^(((10521361 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 10521361 23 24 ((10521361-1)/2) (by decide)]
      decide +kernel
    have h3 : ((23 : ℕ) : ZMod 10521361)^(((10521361 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 10521361 23 24 ((10521361-1)/3) (by decide)]
      decide +kernel
    have h5 : ((23 : ℕ) : ZMod 10521361)^(((10521361 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 10521361 23 24 ((10521361-1)/5) (by decide)]
      decide +kernel
    have h4871 : ((23 : ℕ) : ZMod 10521361)^(((10521361 : ℕ)-1)/4871) ≠ 1 := by
      rw [residue_spec 10521361 23 24 ((10521361-1)/4871) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_4871, h4871⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_15647655901551517 : Nat.Prime 15647655901551517 := by
  apply certificate 15647655901551517 2 [2, 2, 3, 3, 19, 31, 70139, 10521361] (by decide)
  · rw [residue_spec 15647655901551517 2 54 (15647655901551517-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 15647655901551517)^(((15647655901551517 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 15647655901551517 2 54 ((15647655901551517-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 15647655901551517)^(((15647655901551517 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 15647655901551517 2 54 ((15647655901551517-1)/3) (by decide)]
      decide +kernel
    have h19 : ((2 : ℕ) : ZMod 15647655901551517)^(((15647655901551517 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 15647655901551517 2 54 ((15647655901551517-1)/19) (by decide)]
      decide +kernel
    have h31 : ((2 : ℕ) : ZMod 15647655901551517)^(((15647655901551517 : ℕ)-1)/31) ≠ 1 := by
      rw [residue_spec 15647655901551517 2 54 ((15647655901551517-1)/31) (by decide)]
      decide +kernel
    have h70139 : ((2 : ℕ) : ZMod 15647655901551517)^(((15647655901551517 : ℕ)-1)/70139) ≠ 1 := by
      rw [residue_spec 15647655901551517 2 54 ((15647655901551517-1)/70139) (by decide)]
      decide +kernel
    have h10521361 : ((2 : ℕ) : ZMod 15647655901551517)^(((15647655901551517 : ℕ)-1)/10521361) ≠ 1 := by
      rw [residue_spec 15647655901551517 2 54 ((15647655901551517-1)/10521361) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_31, h31⟩, ⟨⟨prime_70139, h70139⟩, ⟨⟨prime_10521361, h10521361⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_624697051550404210703214087684793 : Nat.Prime 624697051550404210703214087684793 := by
  apply certificate 624697051550404210703214087684793 5 [2, 2, 2, 3, 577, 46239971, 62347, 15647655901551517] (by decide)
  · rw [residue_spec 624697051550404210703214087684793 5 109 (624697051550404210703214087684793-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 624697051550404210703214087684793)^(((624697051550404210703214087684793 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 624697051550404210703214087684793 5 109 ((624697051550404210703214087684793-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 624697051550404210703214087684793)^(((624697051550404210703214087684793 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 624697051550404210703214087684793 5 109 ((624697051550404210703214087684793-1)/3) (by decide)]
      decide +kernel
    have h577 : ((5 : ℕ) : ZMod 624697051550404210703214087684793)^(((624697051550404210703214087684793 : ℕ)-1)/577) ≠ 1 := by
      rw [residue_spec 624697051550404210703214087684793 5 109 ((624697051550404210703214087684793-1)/577) (by decide)]
      decide +kernel
    have h46239971 : ((5 : ℕ) : ZMod 624697051550404210703214087684793)^(((624697051550404210703214087684793 : ℕ)-1)/46239971) ≠ 1 := by
      rw [residue_spec 624697051550404210703214087684793 5 109 ((624697051550404210703214087684793-1)/46239971) (by decide)]
      decide +kernel
    have h62347 : ((5 : ℕ) : ZMod 624697051550404210703214087684793)^(((624697051550404210703214087684793 : ℕ)-1)/62347) ≠ 1 := by
      rw [residue_spec 624697051550404210703214087684793 5 109 ((624697051550404210703214087684793-1)/62347) (by decide)]
      decide +kernel
    have h15647655901551517 : ((5 : ℕ) : ZMod 624697051550404210703214087684793)^(((624697051550404210703214087684793 : ℕ)-1)/15647655901551517) ≠ 1 := by
      rw [residue_spec 624697051550404210703214087684793 5 109 ((624697051550404210703214087684793-1)/15647655901551517) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_577, h577⟩, ⟨⟨prime_46239971, h46239971⟩, ⟨⟨prime_62347, h62347⟩, ⟨⟨prime_15647655901551517, h15647655901551517⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_37 : Nat.Prime 37 := by
  apply certificate 37 2 [2, 2, 3, 3] (by decide)
  · rw [residue_spec 37 2 6 (37-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 37)^(((37 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 37 2 6 ((37-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 37)^(((37 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 37 2 6 ((37-1)/3) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, trivial⟩⟩⟩⟩

private theorem prime_149 : Nat.Prime 149 := by
  apply certificate 149 2 [2, 2, 37] (by decide)
  · rw [residue_spec 149 2 8 (149-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 149)^(((149 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 149 2 8 ((149-1)/2) (by decide)]
      decide +kernel
    have h37 : ((2 : ℕ) : ZMod 149)^(((149 : ℕ)-1)/37) ≠ 1 := by
      rw [residue_spec 149 2 8 ((149-1)/37) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_37, h37⟩, trivial⟩⟩⟩

private theorem prime_7451 : Nat.Prime 7451 := by
  apply certificate 7451 2 [2, 5, 5, 149] (by decide)
  · rw [residue_spec 7451 2 13 (7451-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 7451)^(((7451 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 7451 2 13 ((7451-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 7451)^(((7451 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 7451 2 13 ((7451-1)/5) (by decide)]
      decide +kernel
    have h149 : ((2 : ℕ) : ZMod 7451)^(((7451 : ℕ)-1)/149) ≠ 1 := by
      rw [residue_spec 7451 2 13 ((7451-1)/149) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_149, h149⟩, trivial⟩⟩⟩⟩

private theorem prime_521 : Nat.Prime 521 := by
  apply certificate 521 3 [2, 2, 2, 5, 13] (by decide)
  · rw [residue_spec 521 3 10 (521-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 521)^(((521 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 521 3 10 ((521-1)/2) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 521)^(((521 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 521 3 10 ((521-1)/5) (by decide)]
      decide +kernel
    have h13 : ((3 : ℕ) : ZMod 521)^(((521 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 521 3 10 ((521-1)/13) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_13, h13⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_2069 : Nat.Prime 2069 := by
  apply certificate 2069 2 [2, 2, 11, 47] (by decide)
  · rw [residue_spec 2069 2 12 (2069-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 2069)^(((2069 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2069 2 12 ((2069-1)/2) (by decide)]
      decide +kernel
    have h11 : ((2 : ℕ) : ZMod 2069)^(((2069 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 2069 2 12 ((2069-1)/11) (by decide)]
      decide +kernel
    have h47 : ((2 : ℕ) : ZMod 2069)^(((2069 : ℕ)-1)/47) ≠ 1 := by
      rw [residue_spec 2069 2 12 ((2069-1)/47) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_47, h47⟩, trivial⟩⟩⟩⟩

private theorem prime_1973 : Nat.Prime 1973 := by
  apply certificate 1973 2 [2, 2, 17, 29] (by decide)
  · rw [residue_spec 1973 2 11 (1973-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 1973)^(((1973 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1973 2 11 ((1973-1)/2) (by decide)]
      decide +kernel
    have h17 : ((2 : ℕ) : ZMod 1973)^(((1973 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 1973 2 11 ((1973-1)/17) (by decide)]
      decide +kernel
    have h29 : ((2 : ℕ) : ZMod 1973)^(((1973 : ℕ)-1)/29) ≠ 1 := by
      rw [residue_spec 1973 2 11 ((1973-1)/29) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_29, h29⟩, trivial⟩⟩⟩⟩

private theorem prime_53 : Nat.Prime 53 := by
  apply certificate 53 2 [2, 2, 13] (by decide)
  · rw [residue_spec 53 2 6 (53-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 53)^(((53 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 53 2 6 ((53-1)/2) (by decide)]
      decide +kernel
    have h13 : ((2 : ℕ) : ZMod 53)^(((53 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 53 2 6 ((53-1)/13) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_13, h13⟩, trivial⟩⟩⟩

private theorem prime_107 : Nat.Prime 107 := by
  apply certificate 107 2 [2, 53] (by decide)
  · rw [residue_spec 107 2 7 (107-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 107)^(((107 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 107 2 7 ((107-1)/2) (by decide)]
      decide +kernel
    have h53 : ((2 : ℕ) : ZMod 107)^(((107 : ℕ)-1)/53) ≠ 1 := by
      rw [residue_spec 107 2 7 ((107-1)/53) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_53, h53⟩, trivial⟩⟩

private theorem prime_113 : Nat.Prime 113 := by
  apply certificate 113 3 [2, 2, 2, 2, 7] (by decide)
  · rw [residue_spec 113 3 7 (113-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 113)^(((113 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 113 3 7 ((113-1)/2) (by decide)]
      decide +kernel
    have h7 : ((3 : ℕ) : ZMod 113)^(((113 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 113 3 7 ((113-1)/7) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_131 : Nat.Prime 131 := by
  apply certificate 131 2 [2, 5, 13] (by decide)
  · rw [residue_spec 131 2 8 (131-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 131)^(((131 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 131 2 8 ((131-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 131)^(((131 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 131 2 8 ((131-1)/5) (by decide)]
      decide +kernel
    have h13 : ((2 : ℕ) : ZMod 131)^(((131 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 131 2 8 ((131-1)/13) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_13, h13⟩, trivial⟩⟩⟩

private theorem prime_263 : Nat.Prime 263 := by
  apply certificate 263 5 [2, 131] (by decide)
  · rw [residue_spec 263 5 9 (263-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 263)^(((263 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 263 5 9 ((263-1)/2) (by decide)]
      decide +kernel
    have h131 : ((5 : ℕ) : ZMod 263)^(((263 : ℕ)-1)/131) ≠ 1 := by
      rw [residue_spec 263 5 9 ((263-1)/131) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_131, h131⟩, trivial⟩⟩

private theorem prime_292553837 : Nat.Prime 292553837 := by
  apply certificate 292553837 2 [2, 2, 23, 107, 113, 263] (by decide)
  · rw [residue_spec 292553837 2 29 (292553837-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 292553837)^(((292553837 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 292553837 2 29 ((292553837-1)/2) (by decide)]
      decide +kernel
    have h23 : ((2 : ℕ) : ZMod 292553837)^(((292553837 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 292553837 2 29 ((292553837-1)/23) (by decide)]
      decide +kernel
    have h107 : ((2 : ℕ) : ZMod 292553837)^(((292553837 : ℕ)-1)/107) ≠ 1 := by
      rw [residue_spec 292553837 2 29 ((292553837-1)/107) (by decide)]
      decide +kernel
    have h113 : ((2 : ℕ) : ZMod 292553837)^(((292553837 : ℕ)-1)/113) ≠ 1 := by
      rw [residue_spec 292553837 2 29 ((292553837-1)/113) (by decide)]
      decide +kernel
    have h263 : ((2 : ℕ) : ZMod 292553837)^(((292553837 : ℕ)-1)/263) ≠ 1 := by
      rw [residue_spec 292553837 2 29 ((292553837-1)/263) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_23, h23⟩, ⟨⟨prime_107, h107⟩, ⟨⟨prime_113, h113⟩, ⟨⟨prime_263, h263⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_3463252322407 : Nat.Prime 3463252322407 := by
  apply certificate 3463252322407 3 [2, 3, 1973, 292553837] (by decide)
  · rw [residue_spec 3463252322407 3 42 (3463252322407-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 3463252322407)^(((3463252322407 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3463252322407 3 42 ((3463252322407-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 3463252322407)^(((3463252322407 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 3463252322407 3 42 ((3463252322407-1)/3) (by decide)]
      decide +kernel
    have h1973 : ((3 : ℕ) : ZMod 3463252322407)^(((3463252322407 : ℕ)-1)/1973) ≠ 1 := by
      rw [residue_spec 3463252322407 3 42 ((3463252322407-1)/1973) (by decide)]
      decide +kernel
    have h292553837 : ((3 : ℕ) : ZMod 3463252322407)^(((3463252322407 : ℕ)-1)/292553837) ≠ 1 := by
      rw [residue_spec 3463252322407 3 42 ((3463252322407-1)/292553837) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_1973, h1973⟩, ⟨⟨prime_292553837, h292553837⟩, trivial⟩⟩⟩⟩

private theorem prime_290913195082189 : Nat.Prime 290913195082189 := by
  apply certificate 290913195082189 2 [2, 2, 3, 7, 3463252322407] (by decide)
  · rw [residue_spec 290913195082189 2 49 (290913195082189-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 290913195082189)^(((290913195082189 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 290913195082189 2 49 ((290913195082189-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 290913195082189)^(((290913195082189 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 290913195082189 2 49 ((290913195082189-1)/3) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 290913195082189)^(((290913195082189 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 290913195082189 2 49 ((290913195082189-1)/7) (by decide)]
      decide +kernel
    have h3463252322407 : ((2 : ℕ) : ZMod 290913195082189)^(((290913195082189 : ℕ)-1)/3463252322407) ≠ 1 := by
      rw [residue_spec 290913195082189 2 49 ((290913195082189-1)/3463252322407) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_3463252322407, h3463252322407⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_999011757305236727801548531 : Nat.Prime 999011757305236727801548531 := by
  apply certificate 999011757305236727801548531 2 [2, 3, 3, 3, 3, 3, 3, 5, 19, 23, 521, 2069, 290913195082189] (by decide)
  · rw [residue_spec 999011757305236727801548531 2 90 (999011757305236727801548531-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 999011757305236727801548531)^(((999011757305236727801548531 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 999011757305236727801548531 2 90 ((999011757305236727801548531-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 999011757305236727801548531)^(((999011757305236727801548531 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 999011757305236727801548531 2 90 ((999011757305236727801548531-1)/3) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 999011757305236727801548531)^(((999011757305236727801548531 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 999011757305236727801548531 2 90 ((999011757305236727801548531-1)/5) (by decide)]
      decide +kernel
    have h19 : ((2 : ℕ) : ZMod 999011757305236727801548531)^(((999011757305236727801548531 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 999011757305236727801548531 2 90 ((999011757305236727801548531-1)/19) (by decide)]
      decide +kernel
    have h23 : ((2 : ℕ) : ZMod 999011757305236727801548531)^(((999011757305236727801548531 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 999011757305236727801548531 2 90 ((999011757305236727801548531-1)/23) (by decide)]
      decide +kernel
    have h521 : ((2 : ℕ) : ZMod 999011757305236727801548531)^(((999011757305236727801548531 : ℕ)-1)/521) ≠ 1 := by
      rw [residue_spec 999011757305236727801548531 2 90 ((999011757305236727801548531-1)/521) (by decide)]
      decide +kernel
    have h2069 : ((2 : ℕ) : ZMod 999011757305236727801548531)^(((999011757305236727801548531 : ℕ)-1)/2069) ≠ 1 := by
      rw [residue_spec 999011757305236727801548531 2 90 ((999011757305236727801548531-1)/2069) (by decide)]
      decide +kernel
    have h290913195082189 : ((2 : ℕ) : ZMod 999011757305236727801548531)^(((999011757305236727801548531 : ℕ)-1)/290913195082189) ≠ 1 := by
      rw [residue_spec 999011757305236727801548531 2 90 ((999011757305236727801548531-1)/290913195082189) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_23, h23⟩, ⟨⟨prime_521, h521⟩, ⟨⟨prime_2069, h2069⟩, ⟨⟨prime_290913195082189, h290913195082189⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_312632737354615392071672200388203 : Nat.Prime 312632737354615392071672200388203 := by
  apply certificate 312632737354615392071672200388203 2 [2, 3, 7, 7451, 999011757305236727801548531] (by decide)
  · rw [residue_spec 312632737354615392071672200388203 2 108 (312632737354615392071672200388203-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 312632737354615392071672200388203)^(((312632737354615392071672200388203 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 312632737354615392071672200388203 2 108 ((312632737354615392071672200388203-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 312632737354615392071672200388203)^(((312632737354615392071672200388203 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 312632737354615392071672200388203 2 108 ((312632737354615392071672200388203-1)/3) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 312632737354615392071672200388203)^(((312632737354615392071672200388203 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 312632737354615392071672200388203 2 108 ((312632737354615392071672200388203-1)/7) (by decide)]
      decide +kernel
    have h7451 : ((2 : ℕ) : ZMod 312632737354615392071672200388203)^(((312632737354615392071672200388203 : ℕ)-1)/7451) ≠ 1 := by
      rw [residue_spec 312632737354615392071672200388203 2 108 ((312632737354615392071672200388203-1)/7451) (by decide)]
      decide +kernel
    have h999011757305236727801548531 : ((2 : ℕ) : ZMod 312632737354615392071672200388203)^(((312632737354615392071672200388203 : ℕ)-1)/999011757305236727801548531) ≠ 1 := by
      rw [residue_spec 312632737354615392071672200388203 2 108 ((312632737354615392071672200388203-1)/999011757305236727801548531) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_7451, h7451⟩, ⟨⟨prime_999011757305236727801548531, h999011757305236727801548531⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_89 : Nat.Prime 89 := by
  apply certificate 89 3 [2, 2, 2, 11] (by decide)
  · rw [residue_spec 89 3 7 (89-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 89)^(((89 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 89 3 7 ((89-1)/2) (by decide)]
      decide +kernel
    have h11 : ((3 : ℕ) : ZMod 89)^(((89 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 89 3 7 ((89-1)/11) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, trivial⟩⟩⟩⟩

private theorem prime_139 : Nat.Prime 139 := by
  apply certificate 139 2 [2, 3, 23] (by decide)
  · rw [residue_spec 139 2 8 (139-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 139)^(((139 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 139 2 8 ((139-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 139)^(((139 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 139 2 8 ((139-1)/3) (by decide)]
      decide +kernel
    have h23 : ((2 : ℕ) : ZMod 139)^(((139 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 139 2 8 ((139-1)/23) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_23, h23⟩, trivial⟩⟩⟩

private theorem prime_557 : Nat.Prime 557 := by
  apply certificate 557 2 [2, 2, 139] (by decide)
  · rw [residue_spec 557 2 10 (557-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 557)^(((557 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 557 2 10 ((557-1)/2) (by decide)]
      decide +kernel
    have h139 : ((2 : ℕ) : ZMod 557)^(((557 : ℕ)-1)/139) ≠ 1 := by
      rw [residue_spec 557 2 10 ((557-1)/139) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_139, h139⟩, trivial⟩⟩⟩

private theorem prime_2269 : Nat.Prime 2269 := by
  apply certificate 2269 2 [2, 2, 3, 3, 3, 3, 7] (by decide)
  · rw [residue_spec 2269 2 12 (2269-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 2269)^(((2269 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2269 2 12 ((2269-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 2269)^(((2269 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 2269 2 12 ((2269-1)/3) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 2269)^(((2269 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 2269 2 12 ((2269-1)/7) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, trivial⟩⟩⟩⟩⟩⟩⟩

private theorem prime_22691 : Nat.Prime 22691 := by
  apply certificate 22691 2 [2, 5, 2269] (by decide)
  · rw [residue_spec 22691 2 15 (22691-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 22691)^(((22691 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 22691 2 15 ((22691-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 22691)^(((22691 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 22691 2 15 ((22691-1)/5) (by decide)]
      decide +kernel
    have h2269 : ((2 : ℕ) : ZMod 22691)^(((22691 : ℕ)-1)/2269) ≠ 1 := by
      rw [residue_spec 22691 2 15 ((22691-1)/2269) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_2269, h2269⟩, trivial⟩⟩⟩

private theorem prime_1244096202959 : Nat.Prime 1244096202959 := by
  apply certificate 1244096202959 14 [2, 7, 79, 89, 557, 22691] (by decide)
  · rw [residue_spec 1244096202959 14 41 (1244096202959-1) (by decide)]
    decide +kernel
  · have h2 : ((14 : ℕ) : ZMod 1244096202959)^(((1244096202959 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1244096202959 14 41 ((1244096202959-1)/2) (by decide)]
      decide +kernel
    have h7 : ((14 : ℕ) : ZMod 1244096202959)^(((1244096202959 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 1244096202959 14 41 ((1244096202959-1)/7) (by decide)]
      decide +kernel
    have h79 : ((14 : ℕ) : ZMod 1244096202959)^(((1244096202959 : ℕ)-1)/79) ≠ 1 := by
      rw [residue_spec 1244096202959 14 41 ((1244096202959-1)/79) (by decide)]
      decide +kernel
    have h89 : ((14 : ℕ) : ZMod 1244096202959)^(((1244096202959 : ℕ)-1)/89) ≠ 1 := by
      rw [residue_spec 1244096202959 14 41 ((1244096202959-1)/89) (by decide)]
      decide +kernel
    have h557 : ((14 : ℕ) : ZMod 1244096202959)^(((1244096202959 : ℕ)-1)/557) ≠ 1 := by
      rw [residue_spec 1244096202959 14 41 ((1244096202959-1)/557) (by decide)]
      decide +kernel
    have h22691 : ((14 : ℕ) : ZMod 1244096202959)^(((1244096202959 : ℕ)-1)/22691) ≠ 1 := by
      rw [residue_spec 1244096202959 14 41 ((1244096202959-1)/22691) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_79, h79⟩, ⟨⟨prime_89, h89⟩, ⟨⟨prime_557, h557⟩, ⟨⟨prime_22691, h22691⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_1597 : Nat.Prime 1597 := by
  apply certificate 1597 11 [2, 2, 3, 7, 19] (by decide)
  · rw [residue_spec 1597 11 11 (1597-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 1597)^(((1597 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1597 11 11 ((1597-1)/2) (by decide)]
      decide +kernel
    have h3 : ((11 : ℕ) : ZMod 1597)^(((1597 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1597 11 11 ((1597-1)/3) (by decide)]
      decide +kernel
    have h7 : ((11 : ℕ) : ZMod 1597)^(((1597 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 1597 11 11 ((1597-1)/7) (by decide)]
      decide +kernel
    have h19 : ((11 : ℕ) : ZMod 1597)^(((1597 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 1597 11 11 ((1597-1)/19) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_19, h19⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_1510763 : Nat.Prime 1510763 := by
  apply certificate 1510763 2 [2, 11, 43, 1597] (by decide)
  · rw [residue_spec 1510763 2 21 (1510763-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 1510763)^(((1510763 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1510763 2 21 ((1510763-1)/2) (by decide)]
      decide +kernel
    have h11 : ((2 : ℕ) : ZMod 1510763)^(((1510763 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 1510763 2 21 ((1510763-1)/11) (by decide)]
      decide +kernel
    have h43 : ((2 : ℕ) : ZMod 1510763)^(((1510763 : ℕ)-1)/43) ≠ 1 := by
      rw [residue_spec 1510763 2 21 ((1510763-1)/43) (by decide)]
      decide +kernel
    have h1597 : ((2 : ℕ) : ZMod 1510763)^(((1510763 : ℕ)-1)/1597) ≠ 1 := by
      rw [residue_spec 1510763 2 21 ((1510763-1)/1597) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_43, h43⟩, ⟨⟨prime_1597, h1597⟩, trivial⟩⟩⟩⟩

private theorem prime_3021527 : Nat.Prime 3021527 := by
  apply certificate 3021527 5 [2, 1510763] (by decide)
  · rw [residue_spec 3021527 5 22 (3021527-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 3021527)^(((3021527 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3021527 5 22 ((3021527-1)/2) (by decide)]
      decide +kernel
    have h1510763 : ((5 : ℕ) : ZMod 3021527)^(((3021527 : ℕ)-1)/1510763) ≠ 1 := by
      rw [residue_spec 3021527 5 22 ((3021527-1)/1510763) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_1510763, h1510763⟩, trivial⟩⟩

private theorem prime_73 : Nat.Prime 73 := by
  apply certificate 73 5 [2, 2, 2, 3, 3] (by decide)
  · rw [residue_spec 73 5 7 (73-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 73)^(((73 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 73 5 7 ((73-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 73)^(((73 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 73 5 7 ((73-1)/3) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_56941 : Nat.Prime 56941 := by
  apply certificate 56941 2 [2, 2, 3, 5, 13, 73] (by decide)
  · rw [residue_spec 56941 2 16 (56941-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 56941)^(((56941 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 56941 2 16 ((56941-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 56941)^(((56941 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 56941 2 16 ((56941-1)/3) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 56941)^(((56941 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 56941 2 16 ((56941-1)/5) (by decide)]
      decide +kernel
    have h13 : ((2 : ℕ) : ZMod 56941)^(((56941 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 56941 2 16 ((56941-1)/13) (by decide)]
      decide +kernel
    have h73 : ((2 : ℕ) : ZMod 56941)^(((56941 : ℕ)-1)/73) ≠ 1 := by
      rw [residue_spec 56941 2 16 ((56941-1)/73) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_73, h73⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_18676649 : Nat.Prime 18676649 := by
  apply certificate 18676649 3 [2, 2, 2, 41, 56941] (by decide)
  · rw [residue_spec 18676649 3 25 (18676649-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 18676649)^(((18676649 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 18676649 3 25 ((18676649-1)/2) (by decide)]
      decide +kernel
    have h41 : ((3 : ℕ) : ZMod 18676649)^(((18676649 : ℕ)-1)/41) ≠ 1 := by
      rw [residue_spec 18676649 3 25 ((18676649-1)/41) (by decide)]
      decide +kernel
    have h56941 : ((3 : ℕ) : ZMod 18676649)^(((18676649 : ℕ)-1)/56941) ≠ 1 := by
      rw [residue_spec 18676649 3 25 ((18676649-1)/56941) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_41, h41⟩, ⟨⟨prime_56941, h56941⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_4631808953 : Nat.Prime 4631808953 := by
  apply certificate 4631808953 3 [2, 2, 2, 31, 18676649] (by decide)
  · rw [residue_spec 4631808953 3 33 (4631808953-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 4631808953)^(((4631808953 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 4631808953 3 33 ((4631808953-1)/2) (by decide)]
      decide +kernel
    have h31 : ((3 : ℕ) : ZMod 4631808953)^(((4631808953 : ℕ)-1)/31) ≠ 1 := by
      rw [residue_spec 4631808953 3 33 ((4631808953-1)/31) (by decide)]
      decide +kernel
    have h18676649 : ((3 : ℕ) : ZMod 4631808953)^(((4631808953 : ℕ)-1)/18676649) ≠ 1 := by
      rw [residue_spec 4631808953 3 33 ((4631808953-1)/18676649) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_31, h31⟩, ⟨⟨prime_18676649, h18676649⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_509498984831 : Nat.Prime 509498984831 := by
  apply certificate 509498984831 11 [2, 5, 11, 4631808953] (by decide)
  · rw [residue_spec 509498984831 11 39 (509498984831-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 509498984831)^(((509498984831 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 509498984831 11 39 ((509498984831-1)/2) (by decide)]
      decide +kernel
    have h5 : ((11 : ℕ) : ZMod 509498984831)^(((509498984831 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 509498984831 11 39 ((509498984831-1)/5) (by decide)]
      decide +kernel
    have h11 : ((11 : ℕ) : ZMod 509498984831)^(((509498984831 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 509498984831 11 39 ((509498984831-1)/11) (by decide)]
      decide +kernel
    have h4631808953 : ((11 : ℕ) : ZMod 509498984831)^(((509498984831 : ℕ)-1)/4631808953) ≠ 1 := by
      rw [residue_spec 509498984831 11 39 ((509498984831-1)/4631808953) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_4631808953, h4631808953⟩, trivial⟩⟩⟩⟩

private theorem prime_6157859756557827749 : Nat.Prime 6157859756557827749 := by
  apply certificate 6157859756557827749 2 [2, 2, 3021527, 509498984831] (by decide)
  · rw [residue_spec 6157859756557827749 2 63 (6157859756557827749-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 6157859756557827749)^(((6157859756557827749 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 6157859756557827749 2 63 ((6157859756557827749-1)/2) (by decide)]
      decide +kernel
    have h3021527 : ((2 : ℕ) : ZMod 6157859756557827749)^(((6157859756557827749 : ℕ)-1)/3021527) ≠ 1 := by
      rw [residue_spec 6157859756557827749 2 63 ((6157859756557827749-1)/3021527) (by decide)]
      decide +kernel
    have h509498984831 : ((2 : ℕ) : ZMod 6157859756557827749)^(((6157859756557827749 : ℕ)-1)/509498984831) ≠ 1 := by
      rw [residue_spec 6157859756557827749 2 63 ((6157859756557827749-1)/509498984831) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3021527, h3021527⟩, ⟨⟨prime_509498984831, h509498984831⟩, trivial⟩⟩⟩⟩

private theorem prime_398370436957356531326883437683133 : Nat.Prime 398370436957356531326883437683133 := by
  apply certificate 398370436957356531326883437683133 3 [2, 2, 13, 1244096202959, 6157859756557827749] (by decide)
  · rw [residue_spec 398370436957356531326883437683133 3 109 (398370436957356531326883437683133-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 398370436957356531326883437683133)^(((398370436957356531326883437683133 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 398370436957356531326883437683133 3 109 ((398370436957356531326883437683133-1)/2) (by decide)]
      decide +kernel
    have h13 : ((3 : ℕ) : ZMod 398370436957356531326883437683133)^(((398370436957356531326883437683133 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 398370436957356531326883437683133 3 109 ((398370436957356531326883437683133-1)/13) (by decide)]
      decide +kernel
    have h1244096202959 : ((3 : ℕ) : ZMod 398370436957356531326883437683133)^(((398370436957356531326883437683133 : ℕ)-1)/1244096202959) ≠ 1 := by
      rw [residue_spec 398370436957356531326883437683133 3 109 ((398370436957356531326883437683133-1)/1244096202959) (by decide)]
      decide +kernel
    have h6157859756557827749 : ((3 : ℕ) : ZMod 398370436957356531326883437683133)^(((398370436957356531326883437683133 : ℕ)-1)/6157859756557827749) ≠ 1 := by
      rw [residue_spec 398370436957356531326883437683133 3 109 ((398370436957356531326883437683133-1)/6157859756557827749) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_1244096202959, h1244096202959⟩, ⟨⟨prime_6157859756557827749, h6157859756557827749⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_61 : Nat.Prime 61 := by
  apply certificate 61 2 [2, 2, 3, 5] (by decide)
  · rw [residue_spec 61 2 6 (61-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 61)^(((61 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 61 2 6 ((61-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 61)^(((61 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 61 2 6 ((61-1)/3) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 61)^(((61 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 61 2 6 ((61-1)/5) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, trivial⟩⟩⟩⟩

private theorem prime_277 : Nat.Prime 277 := by
  apply certificate 277 5 [2, 2, 3, 23] (by decide)
  · rw [residue_spec 277 5 9 (277-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 277)^(((277 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 277 5 9 ((277-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 277)^(((277 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 277 5 9 ((277-1)/3) (by decide)]
      decide +kernel
    have h23 : ((5 : ℕ) : ZMod 277)^(((277 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 277 5 9 ((277-1)/23) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_23, h23⟩, trivial⟩⟩⟩⟩

private theorem prime_233 : Nat.Prime 233 := by
  apply certificate 233 3 [2, 2, 2, 29] (by decide)
  · rw [residue_spec 233 3 8 (233-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 233)^(((233 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 233 3 8 ((233-1)/2) (by decide)]
      decide +kernel
    have h29 : ((3 : ℕ) : ZMod 233)^(((233 : ℕ)-1)/29) ≠ 1 := by
      rw [residue_spec 233 3 8 ((233-1)/29) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_29, h29⟩, trivial⟩⟩⟩⟩

private theorem prime_467 : Nat.Prime 467 := by
  apply certificate 467 2 [2, 233] (by decide)
  · rw [residue_spec 467 2 9 (467-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 467)^(((467 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 467 2 9 ((467-1)/2) (by decide)]
      decide +kernel
    have h233 : ((2 : ℕ) : ZMod 467)^(((467 : ℕ)-1)/233) ≠ 1 := by
      rw [residue_spec 467 2 9 ((467-1)/233) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_233, h233⟩, trivial⟩⟩

private theorem prime_2803 : Nat.Prime 2803 := by
  apply certificate 2803 2 [2, 3, 467] (by decide)
  · rw [residue_spec 2803 2 12 (2803-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 2803)^(((2803 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2803 2 12 ((2803-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 2803)^(((2803 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 2803 2 12 ((2803-1)/3) (by decide)]
      decide +kernel
    have h467 : ((2 : ℕ) : ZMod 2803)^(((2803 : ℕ)-1)/467) ≠ 1 := by
      rw [residue_spec 2803 2 12 ((2803-1)/467) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_467, h467⟩, trivial⟩⟩⟩

private theorem prime_163 : Nat.Prime 163 := by
  apply certificate 163 2 [2, 3, 3, 3, 3] (by decide)
  · rw [residue_spec 163 2 8 (163-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 163)^(((163 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 163 2 8 ((163-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 163)^(((163 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 163 2 8 ((163-1)/3) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_103 : Nat.Prime 103 := by
  apply certificate 103 5 [2, 3, 17] (by decide)
  · rw [residue_spec 103 5 7 (103-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 103)^(((103 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 103 5 7 ((103-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 103)^(((103 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 103 5 7 ((103-1)/3) (by decide)]
      decide +kernel
    have h17 : ((5 : ℕ) : ZMod 103)^(((103 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 103 5 7 ((103-1)/17) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_17, h17⟩, trivial⟩⟩⟩

private theorem prime_619 : Nat.Prime 619 := by
  apply certificate 619 2 [2, 3, 103] (by decide)
  · rw [residue_spec 619 2 10 (619-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 619)^(((619 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 619 2 10 ((619-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 619)^(((619 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 619 2 10 ((619-1)/3) (by decide)]
      decide +kernel
    have h103 : ((2 : ℕ) : ZMod 619)^(((619 : ℕ)-1)/103) ≠ 1 := by
      rw [residue_spec 619 2 10 ((619-1)/103) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_103, h103⟩, trivial⟩⟩⟩

private theorem prime_177481 : Nat.Prime 177481 := by
  apply certificate 177481 11 [2, 2, 2, 3, 3, 5, 17, 29] (by decide)
  · rw [residue_spec 177481 11 18 (177481-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 177481)^(((177481 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 177481 11 18 ((177481-1)/2) (by decide)]
      decide +kernel
    have h3 : ((11 : ℕ) : ZMod 177481)^(((177481 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 177481 11 18 ((177481-1)/3) (by decide)]
      decide +kernel
    have h5 : ((11 : ℕ) : ZMod 177481)^(((177481 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 177481 11 18 ((177481-1)/5) (by decide)]
      decide +kernel
    have h17 : ((11 : ℕ) : ZMod 177481)^(((177481 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 177481 11 18 ((177481-1)/17) (by decide)]
      decide +kernel
    have h29 : ((11 : ℕ) : ZMod 177481)^(((177481 : ℕ)-1)/29) ≠ 1 := by
      rw [residue_spec 177481 11 18 ((177481-1)/29) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_29, h29⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_2129773 : Nat.Prime 2129773 := by
  apply certificate 2129773 2 [2, 2, 3, 177481] (by decide)
  · rw [residue_spec 2129773 2 22 (2129773-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 2129773)^(((2129773 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2129773 2 22 ((2129773-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 2129773)^(((2129773 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 2129773 2 22 ((2129773-1)/3) (by decide)]
      decide +kernel
    have h177481 : ((2 : ℕ) : ZMod 2129773)^(((2129773 : ℕ)-1)/177481) ≠ 1 := by
      rw [residue_spec 2129773 2 22 ((2129773-1)/177481) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_177481, h177481⟩, trivial⟩⟩⟩⟩

private theorem prime_157 : Nat.Prime 157 := by
  apply certificate 157 5 [2, 2, 3, 13] (by decide)
  · rw [residue_spec 157 5 8 (157-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 157)^(((157 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 157 5 8 ((157-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 157)^(((157 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 157 5 8 ((157-1)/3) (by decide)]
      decide +kernel
    have h13 : ((5 : ℕ) : ZMod 157)^(((157 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 157 5 8 ((157-1)/13) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_13, h13⟩, trivial⟩⟩⟩⟩

private theorem prime_223 : Nat.Prime 223 := by
  apply certificate 223 3 [2, 3, 37] (by decide)
  · rw [residue_spec 223 3 8 (223-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 223)^(((223 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 223 3 8 ((223-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 223)^(((223 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 223 3 8 ((223-1)/3) (by decide)]
      decide +kernel
    have h37 : ((3 : ℕ) : ZMod 223)^(((223 : ℕ)-1)/37) ≠ 1 := by
      rw [residue_spec 223 3 8 ((223-1)/37) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_37, h37⟩, trivial⟩⟩⟩

private theorem prime_3781189 : Nat.Prime 3781189 := by
  apply certificate 3781189 19 [2, 2, 3, 3, 3, 157, 223] (by decide)
  · rw [residue_spec 3781189 19 22 (3781189-1) (by decide)]
    decide +kernel
  · have h2 : ((19 : ℕ) : ZMod 3781189)^(((3781189 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3781189 19 22 ((3781189-1)/2) (by decide)]
      decide +kernel
    have h3 : ((19 : ℕ) : ZMod 3781189)^(((3781189 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 3781189 19 22 ((3781189-1)/3) (by decide)]
      decide +kernel
    have h157 : ((19 : ℕ) : ZMod 3781189)^(((3781189 : ℕ)-1)/157) ≠ 1 := by
      rw [residue_spec 3781189 19 22 ((3781189-1)/157) (by decide)]
      decide +kernel
    have h223 : ((19 : ℕ) : ZMod 3781189)^(((3781189 : ℕ)-1)/223) ≠ 1 := by
      rw [residue_spec 3781189 19 22 ((3781189-1)/223) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_157, h157⟩, ⟨⟨prime_223, h223⟩, trivial⟩⟩⟩⟩⟩⟩⟩

private theorem prime_582303107 : Nat.Prime 582303107 := by
  apply certificate 582303107 7 [2, 7, 11, 3781189] (by decide)
  · rw [residue_spec 582303107 7 30 (582303107-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 582303107)^(((582303107 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 582303107 7 30 ((582303107-1)/2) (by decide)]
      decide +kernel
    have h7 : ((7 : ℕ) : ZMod 582303107)^(((582303107 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 582303107 7 30 ((582303107-1)/7) (by decide)]
      decide +kernel
    have h11 : ((7 : ℕ) : ZMod 582303107)^(((582303107 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 582303107 7 30 ((582303107-1)/11) (by decide)]
      decide +kernel
    have h3781189 : ((7 : ℕ) : ZMod 582303107)^(((582303107 : ℕ)-1)/3781189) ≠ 1 := by
      rw [residue_spec 582303107 7 30 ((582303107-1)/3781189) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_3781189, h3781189⟩, trivial⟩⟩⟩⟩

private theorem prime_14882081221256533 : Nat.Prime 14882081221256533 := by
  apply certificate 14882081221256533 2 [2, 2, 3, 2129773, 582303107] (by decide)
  · rw [residue_spec 14882081221256533 2 54 (14882081221256533-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 14882081221256533)^(((14882081221256533 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 14882081221256533 2 54 ((14882081221256533-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 14882081221256533)^(((14882081221256533 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 14882081221256533 2 54 ((14882081221256533-1)/3) (by decide)]
      decide +kernel
    have h2129773 : ((2 : ℕ) : ZMod 14882081221256533)^(((14882081221256533 : ℕ)-1)/2129773) ≠ 1 := by
      rw [residue_spec 14882081221256533 2 54 ((14882081221256533-1)/2129773) (by decide)]
      decide +kernel
    have h582303107 : ((2 : ℕ) : ZMod 14882081221256533)^(((14882081221256533 : ℕ)-1)/582303107) ≠ 1 := by
      rw [residue_spec 14882081221256533 2 54 ((14882081221256533-1)/582303107) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_2129773, h2129773⟩, ⟨⟨prime_582303107, h582303107⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_33034261677584649022223 : Nat.Prime 33034261677584649022223 := by
  apply certificate 33034261677584649022223 5 [2, 11, 163, 619, 14882081221256533] (by decide)
  · rw [residue_spec 33034261677584649022223 5 75 (33034261677584649022223-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 33034261677584649022223)^(((33034261677584649022223 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 33034261677584649022223 5 75 ((33034261677584649022223-1)/2) (by decide)]
      decide +kernel
    have h11 : ((5 : ℕ) : ZMod 33034261677584649022223)^(((33034261677584649022223 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 33034261677584649022223 5 75 ((33034261677584649022223-1)/11) (by decide)]
      decide +kernel
    have h163 : ((5 : ℕ) : ZMod 33034261677584649022223)^(((33034261677584649022223 : ℕ)-1)/163) ≠ 1 := by
      rw [residue_spec 33034261677584649022223 5 75 ((33034261677584649022223-1)/163) (by decide)]
      decide +kernel
    have h619 : ((5 : ℕ) : ZMod 33034261677584649022223)^(((33034261677584649022223 : ℕ)-1)/619) ≠ 1 := by
      rw [residue_spec 33034261677584649022223 5 75 ((33034261677584649022223-1)/619) (by decide)]
      decide +kernel
    have h14882081221256533 : ((5 : ℕ) : ZMod 33034261677584649022223)^(((33034261677584649022223 : ℕ)-1)/14882081221256533) ≠ 1 := by
      rw [residue_spec 33034261677584649022223 5 75 ((33034261677584649022223-1)/14882081221256533) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_163, h163⟩, ⟨⟨prime_619, h619⟩, ⟨⟨prime_14882081221256533, h14882081221256533⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_265978313472465095100976502791811 : Nat.Prime 265978313472465095100976502791811 := by
  apply certificate 265978313472465095100976502791811 10 [2, 5, 17, 61, 277, 2803, 33034261677584649022223] (by decide)
  · rw [residue_spec 265978313472465095100976502791811 10 108 (265978313472465095100976502791811-1) (by decide)]
    decide +kernel
  · have h2 : ((10 : ℕ) : ZMod 265978313472465095100976502791811)^(((265978313472465095100976502791811 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 265978313472465095100976502791811 10 108 ((265978313472465095100976502791811-1)/2) (by decide)]
      decide +kernel
    have h5 : ((10 : ℕ) : ZMod 265978313472465095100976502791811)^(((265978313472465095100976502791811 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 265978313472465095100976502791811 10 108 ((265978313472465095100976502791811-1)/5) (by decide)]
      decide +kernel
    have h17 : ((10 : ℕ) : ZMod 265978313472465095100976502791811)^(((265978313472465095100976502791811 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 265978313472465095100976502791811 10 108 ((265978313472465095100976502791811-1)/17) (by decide)]
      decide +kernel
    have h61 : ((10 : ℕ) : ZMod 265978313472465095100976502791811)^(((265978313472465095100976502791811 : ℕ)-1)/61) ≠ 1 := by
      rw [residue_spec 265978313472465095100976502791811 10 108 ((265978313472465095100976502791811-1)/61) (by decide)]
      decide +kernel
    have h277 : ((10 : ℕ) : ZMod 265978313472465095100976502791811)^(((265978313472465095100976502791811 : ℕ)-1)/277) ≠ 1 := by
      rw [residue_spec 265978313472465095100976502791811 10 108 ((265978313472465095100976502791811-1)/277) (by decide)]
      decide +kernel
    have h2803 : ((10 : ℕ) : ZMod 265978313472465095100976502791811)^(((265978313472465095100976502791811 : ℕ)-1)/2803) ≠ 1 := by
      rw [residue_spec 265978313472465095100976502791811 10 108 ((265978313472465095100976502791811-1)/2803) (by decide)]
      decide +kernel
    have h33034261677584649022223 : ((10 : ℕ) : ZMod 265978313472465095100976502791811)^(((265978313472465095100976502791811 : ℕ)-1)/33034261677584649022223) ≠ 1 := by
      rw [residue_spec 265978313472465095100976502791811 10 108 ((265978313472465095100976502791811-1)/33034261677584649022223) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_61, h61⟩, ⟨⟨prime_277, h277⟩, ⟨⟨prime_2803, h2803⟩, ⟨⟨prime_33034261677584649022223, h33034261677584649022223⟩, trivial⟩⟩⟩⟩⟩⟩⟩

private theorem prime_251 : Nat.Prime 251 := by
  apply certificate 251 6 [2, 5, 5, 5] (by decide)
  · rw [residue_spec 251 6 8 (251-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 251)^(((251 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 251 6 8 ((251-1)/2) (by decide)]
      decide +kernel
    have h5 : ((6 : ℕ) : ZMod 251)^(((251 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 251 6 8 ((251-1)/5) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, trivial⟩⟩⟩⟩

private theorem prime_59 : Nat.Prime 59 := by
  apply certificate 59 2 [2, 29] (by decide)
  · rw [residue_spec 59 2 6 (59-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 59)^(((59 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 59 2 6 ((59-1)/2) (by decide)]
      decide +kernel
    have h29 : ((2 : ℕ) : ZMod 59)^(((59 : ℕ)-1)/29) ≠ 1 := by
      rw [residue_spec 59 2 6 ((59-1)/29) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_29, h29⟩, trivial⟩⟩

private theorem prime_197 : Nat.Prime 197 := by
  apply certificate 197 2 [2, 2, 7, 7] (by decide)
  · rw [residue_spec 197 2 8 (197-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 197)^(((197 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 197 2 8 ((197-1)/2) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 197)^(((197 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 197 2 8 ((197-1)/7) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_7, h7⟩, trivial⟩⟩⟩⟩

private theorem prime_69739 : Nat.Prime 69739 := by
  apply certificate 69739 2 [2, 3, 59, 197] (by decide)
  · rw [residue_spec 69739 2 17 (69739-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 69739)^(((69739 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 69739 2 17 ((69739-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 69739)^(((69739 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 69739 2 17 ((69739-1)/3) (by decide)]
      decide +kernel
    have h59 : ((2 : ℕ) : ZMod 69739)^(((69739 : ℕ)-1)/59) ≠ 1 := by
      rw [residue_spec 69739 2 17 ((69739-1)/59) (by decide)]
      decide +kernel
    have h197 : ((2 : ℕ) : ZMod 69739)^(((69739 : ℕ)-1)/197) ≠ 1 := by
      rw [residue_spec 69739 2 17 ((69739-1)/197) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_59, h59⟩, ⟨⟨prime_197, h197⟩, trivial⟩⟩⟩⟩

private theorem prime_101 : Nat.Prime 101 := by
  apply certificate 101 2 [2, 2, 5, 5] (by decide)
  · rw [residue_spec 101 2 7 (101-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 101)^(((101 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 101 2 7 ((101-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 101)^(((101 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 101 2 7 ((101-1)/5) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, trivial⟩⟩⟩⟩

private theorem prime_2110699 : Nat.Prime 2110699 := by
  apply certificate 2110699 10 [2, 3, 3, 3, 3, 3, 43, 101] (by decide)
  · rw [residue_spec 2110699 10 22 (2110699-1) (by decide)]
    decide +kernel
  · have h2 : ((10 : ℕ) : ZMod 2110699)^(((2110699 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2110699 10 22 ((2110699-1)/2) (by decide)]
      decide +kernel
    have h3 : ((10 : ℕ) : ZMod 2110699)^(((2110699 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 2110699 10 22 ((2110699-1)/3) (by decide)]
      decide +kernel
    have h43 : ((10 : ℕ) : ZMod 2110699)^(((2110699 : ℕ)-1)/43) ≠ 1 := by
      rw [residue_spec 2110699 10 22 ((2110699-1)/43) (by decide)]
      decide +kernel
    have h101 : ((10 : ℕ) : ZMod 2110699)^(((2110699 : ℕ)-1)/101) ≠ 1 := by
      rw [residue_spec 2110699 10 22 ((2110699-1)/101) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_43, h43⟩, ⟨⟨prime_101, h101⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_22543 : Nat.Prime 22543 := by
  apply certificate 22543 3 [2, 3, 13, 17, 17] (by decide)
  · rw [residue_spec 22543 3 15 (22543-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 22543)^(((22543 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 22543 3 15 ((22543-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 22543)^(((22543 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 22543 3 15 ((22543-1)/3) (by decide)]
      decide +kernel
    have h13 : ((3 : ℕ) : ZMod 22543)^(((22543 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 22543 3 15 ((22543-1)/13) (by decide)]
      decide +kernel
    have h17 : ((3 : ℕ) : ZMod 22543)^(((22543 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 22543 3 15 ((22543-1)/17) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_17, h17⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_2927 : Nat.Prime 2927 := by
  apply certificate 2927 5 [2, 7, 11, 19] (by decide)
  · rw [residue_spec 2927 5 12 (2927-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 2927)^(((2927 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2927 5 12 ((2927-1)/2) (by decide)]
      decide +kernel
    have h7 : ((5 : ℕ) : ZMod 2927)^(((2927 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 2927 5 12 ((2927-1)/7) (by decide)]
      decide +kernel
    have h11 : ((5 : ℕ) : ZMod 2927)^(((2927 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 2927 5 12 ((2927-1)/11) (by decide)]
      decide +kernel
    have h19 : ((5 : ℕ) : ZMod 2927)^(((2927 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 2927 5 12 ((2927-1)/19) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_19, h19⟩, trivial⟩⟩⟩⟩

private theorem prime_7077487 : Nat.Prime 7077487 := by
  apply certificate 7077487 5 [2, 3, 13, 31, 2927] (by decide)
  · rw [residue_spec 7077487 5 23 (7077487-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 7077487)^(((7077487 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 7077487 5 23 ((7077487-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 7077487)^(((7077487 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 7077487 5 23 ((7077487-1)/3) (by decide)]
      decide +kernel
    have h13 : ((5 : ℕ) : ZMod 7077487)^(((7077487 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 7077487 5 23 ((7077487-1)/13) (by decide)]
      decide +kernel
    have h31 : ((5 : ℕ) : ZMod 7077487)^(((7077487 : ℕ)-1)/31) ≠ 1 := by
      rw [residue_spec 7077487 5 23 ((7077487-1)/31) (by decide)]
      decide +kernel
    have h2927 : ((5 : ℕ) : ZMod 7077487)^(((7077487 : ℕ)-1)/2927) ≠ 1 := by
      rw [residue_spec 7077487 5 23 ((7077487-1)/2927) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_31, h31⟩, ⟨⟨prime_2927, h2927⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_84241232824849 : Nat.Prime 84241232824849 := by
  apply certificate 84241232824849 19 [2, 2, 2, 2, 3, 11, 22543, 7077487] (by decide)
  · rw [residue_spec 84241232824849 19 47 (84241232824849-1) (by decide)]
    decide +kernel
  · have h2 : ((19 : ℕ) : ZMod 84241232824849)^(((84241232824849 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 84241232824849 19 47 ((84241232824849-1)/2) (by decide)]
      decide +kernel
    have h3 : ((19 : ℕ) : ZMod 84241232824849)^(((84241232824849 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 84241232824849 19 47 ((84241232824849-1)/3) (by decide)]
      decide +kernel
    have h11 : ((19 : ℕ) : ZMod 84241232824849)^(((84241232824849 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 84241232824849 19 47 ((84241232824849-1)/11) (by decide)]
      decide +kernel
    have h22543 : ((19 : ℕ) : ZMod 84241232824849)^(((84241232824849 : ℕ)-1)/22543) ≠ 1 := by
      rw [residue_spec 84241232824849 19 47 ((84241232824849-1)/22543) (by decide)]
      decide +kernel
    have h7077487 : ((19 : ℕ) : ZMod 84241232824849)^(((84241232824849 : ℕ)-1)/7077487) ≠ 1 := by
      rw [residue_spec 84241232824849 19 47 ((84241232824849-1)/7077487) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_22543, h22543⟩, ⟨⟨prime_7077487, h7077487⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_43574106555529261295842657547 : Nat.Prime 43574106555529261295842657547 := by
  apply certificate 43574106555529261295842657547 2 [2, 7, 251, 69739, 2110699, 84241232824849] (by decide)
  · rw [residue_spec 43574106555529261295842657547 2 96 (43574106555529261295842657547-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 43574106555529261295842657547)^(((43574106555529261295842657547 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 43574106555529261295842657547 2 96 ((43574106555529261295842657547-1)/2) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 43574106555529261295842657547)^(((43574106555529261295842657547 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 43574106555529261295842657547 2 96 ((43574106555529261295842657547-1)/7) (by decide)]
      decide +kernel
    have h251 : ((2 : ℕ) : ZMod 43574106555529261295842657547)^(((43574106555529261295842657547 : ℕ)-1)/251) ≠ 1 := by
      rw [residue_spec 43574106555529261295842657547 2 96 ((43574106555529261295842657547-1)/251) (by decide)]
      decide +kernel
    have h69739 : ((2 : ℕ) : ZMod 43574106555529261295842657547)^(((43574106555529261295842657547 : ℕ)-1)/69739) ≠ 1 := by
      rw [residue_spec 43574106555529261295842657547 2 96 ((43574106555529261295842657547-1)/69739) (by decide)]
      decide +kernel
    have h2110699 : ((2 : ℕ) : ZMod 43574106555529261295842657547)^(((43574106555529261295842657547 : ℕ)-1)/2110699) ≠ 1 := by
      rw [residue_spec 43574106555529261295842657547 2 96 ((43574106555529261295842657547-1)/2110699) (by decide)]
      decide +kernel
    have h84241232824849 : ((2 : ℕ) : ZMod 43574106555529261295842657547)^(((43574106555529261295842657547 : ℕ)-1)/84241232824849) ≠ 1 := by
      rw [residue_spec 43574106555529261295842657547 2 96 ((43574106555529261295842657547-1)/84241232824849) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_251, h251⟩, ⟨⟨prime_69739, h69739⟩, ⟨⟨prime_2110699, h2110699⟩, ⟨⟨prime_84241232824849, h84241232824849⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_312164899363811627923416798666709 : Nat.Prime 312164899363811627923416798666709 := by
  apply certificate 312164899363811627923416798666709 2 [2, 2, 3, 3, 199, 43574106555529261295842657547] (by decide)
  · rw [residue_spec 312164899363811627923416798666709 2 108 (312164899363811627923416798666709-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 312164899363811627923416798666709)^(((312164899363811627923416798666709 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 312164899363811627923416798666709 2 108 ((312164899363811627923416798666709-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 312164899363811627923416798666709)^(((312164899363811627923416798666709 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 312164899363811627923416798666709 2 108 ((312164899363811627923416798666709-1)/3) (by decide)]
      decide +kernel
    have h199 : ((2 : ℕ) : ZMod 312164899363811627923416798666709)^(((312164899363811627923416798666709 : ℕ)-1)/199) ≠ 1 := by
      rw [residue_spec 312164899363811627923416798666709 2 108 ((312164899363811627923416798666709-1)/199) (by decide)]
      decide +kernel
    have h43574106555529261295842657547 : ((2 : ℕ) : ZMod 312164899363811627923416798666709)^(((312164899363811627923416798666709 : ℕ)-1)/43574106555529261295842657547) ≠ 1 := by
      rw [residue_spec 312164899363811627923416798666709 2 108 ((312164899363811627923416798666709-1)/43574106555529261295842657547) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_199, h199⟩, ⟨⟨prime_43574106555529261295842657547, h43574106555529261295842657547⟩, trivial⟩⟩⟩⟩⟩⟩

theorem three_offsets :
    ∃ t : ℕ, ∀ i : ℕ, i < 3 → ∃ p r : ℕ,
      p.Prime ∧ r.Prime ∧ i < p ∧ p < r ∧
      (i+1)*(r-p) < p ∧ p ≤ 2*((i+1)*(r-p)) ∧ 2*((i+1)*(r-p)) ≤ r ∧
      2431 * Nat.factorial 18 / (i+1) * (t+1) - 1 = p*r := by
  refine ⟨16003890519983194703317710593279240067455803294, ?_⟩
  intro i hi
  interval_cases i
  · exact ⟨398732921431385063202522094132343, 624697051550404210703214087684793, prime_398732921431385063202522094132343, prime_624697051550404210703214087684793, by decide⟩
  · exact ⟨312632737354615392071672200388203, 398370436957356531326883437683133, prime_312632737354615392071672200388203, prime_398370436957356531326883437683133, by decide⟩
  · exact ⟨265978313472465095100976502791811, 312164899363811627923416798666709, prime_265978313472465095100976502791811, prime_312164899363811627923416798666709, by decide⟩

#print axioms three_offsets

end Erdos396Triple
