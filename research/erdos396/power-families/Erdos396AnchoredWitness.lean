import Mathlib

/-! A common central binomial coefficient for eighteen specified offsets. -/

namespace Erdos396AnchoredWitness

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

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_13 : Nat.Prime 13 := by norm_num

private theorem prime_17 : Nat.Prime 17 := by
  apply certificate 17 3 [2, 2, 2, 2] (by decide)
  · rw [residue_spec 17 3 5 (17-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 17)^(((17 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 17 3 5 ((17-1)/2) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, trivial⟩⟩⟩⟩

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

private theorem prime_67 : Nat.Prime 67 := by
  apply certificate 67 2 [2, 3, 11] (by decide)
  · rw [residue_spec 67 2 7 (67-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 67)^(((67 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 67 2 7 ((67-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 67)^(((67 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 67 2 7 ((67-1)/3) (by decide)]
      decide +kernel
    have h11 : ((2 : ℕ) : ZMod 67)^(((67 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 67 2 7 ((67-1)/11) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_11, h11⟩, trivial⟩⟩⟩

private theorem prime_71 : Nat.Prime 71 := by
  apply certificate 71 7 [2, 5, 7] (by decide)
  · rw [residue_spec 71 7 7 (71-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 71)^(((71 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 71 7 7 ((71-1)/2) (by decide)]
      decide +kernel
    have h5 : ((7 : ℕ) : ZMod 71)^(((71 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 71 7 7 ((71-1)/5) (by decide)]
      decide +kernel
    have h7 : ((7 : ℕ) : ZMod 71)^(((71 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 71 7 7 ((71-1)/7) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, trivial⟩⟩⟩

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

private theorem prime_151 : Nat.Prime 151 := by
  apply certificate 151 6 [2, 3, 5, 5] (by decide)
  · rw [residue_spec 151 6 8 (151-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 151)^(((151 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 151 6 8 ((151-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 151)^(((151 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 151 6 8 ((151-1)/3) (by decide)]
      decide +kernel
    have h5 : ((6 : ℕ) : ZMod 151)^(((151 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 151 6 8 ((151-1)/5) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, trivial⟩⟩⟩⟩

private theorem prime_229 : Nat.Prime 229 := by
  apply certificate 229 6 [2, 2, 3, 19] (by decide)
  · rw [residue_spec 229 6 8 (229-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 229)^(((229 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 229 6 8 ((229-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 229)^(((229 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 229 6 8 ((229-1)/3) (by decide)]
      decide +kernel
    have h19 : ((6 : ℕ) : ZMod 229)^(((229 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 229 6 8 ((229-1)/19) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_19, h19⟩, trivial⟩⟩⟩⟩

private theorem prime_257 : Nat.Prime 257 := by
  apply certificate 257 3 [2, 2, 2, 2, 2, 2, 2, 2] (by decide)
  · rw [residue_spec 257 3 9 (257-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 257)^(((257 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 257 3 9 ((257-1)/2) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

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

private theorem prime_269 : Nat.Prime 269 := by
  apply certificate 269 2 [2, 2, 67] (by decide)
  · rw [residue_spec 269 2 9 (269-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 269)^(((269 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 269 2 9 ((269-1)/2) (by decide)]
      decide +kernel
    have h67 : ((2 : ℕ) : ZMod 269)^(((269 : ℕ)-1)/67) ≠ 1 := by
      rw [residue_spec 269 2 9 ((269-1)/67) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_67, h67⟩, trivial⟩⟩⟩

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

private theorem prime_461 : Nat.Prime 461 := by
  apply certificate 461 2 [2, 2, 5, 23] (by decide)
  · rw [residue_spec 461 2 9 (461-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 461)^(((461 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 461 2 9 ((461-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 461)^(((461 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 461 2 9 ((461-1)/5) (by decide)]
      decide +kernel
    have h23 : ((2 : ℕ) : ZMod 461)^(((461 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 461 2 9 ((461-1)/23) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_23, h23⟩, trivial⟩⟩⟩⟩

private theorem prime_499 : Nat.Prime 499 := by
  apply certificate 499 7 [2, 3, 83] (by decide)
  · rw [residue_spec 499 7 9 (499-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 499)^(((499 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 499 7 9 ((499-1)/2) (by decide)]
      decide +kernel
    have h3 : ((7 : ℕ) : ZMod 499)^(((499 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 499 7 9 ((499-1)/3) (by decide)]
      decide +kernel
    have h83 : ((7 : ℕ) : ZMod 499)^(((499 : ℕ)-1)/83) ≠ 1 := by
      rw [residue_spec 499 7 9 ((499-1)/83) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_83, h83⟩, trivial⟩⟩⟩

private theorem prime_127 : Nat.Prime 127 := by
  apply certificate 127 3 [2, 3, 3, 7] (by decide)
  · rw [residue_spec 127 3 7 (127-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 127)^(((127 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 127 3 7 ((127-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 127)^(((127 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 127 3 7 ((127-1)/3) (by decide)]
      decide +kernel
    have h7 : ((3 : ℕ) : ZMod 127)^(((127 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 127 3 7 ((127-1)/7) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, trivial⟩⟩⟩⟩

private theorem prime_509 : Nat.Prime 509 := by
  apply certificate 509 2 [2, 2, 127] (by decide)
  · rw [residue_spec 509 2 9 (509-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 509)^(((509 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 509 2 9 ((509-1)/2) (by decide)]
      decide +kernel
    have h127 : ((2 : ℕ) : ZMod 509)^(((509 : ℕ)-1)/127) ≠ 1 := by
      rw [residue_spec 509 2 9 ((509-1)/127) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_127, h127⟩, trivial⟩⟩⟩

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

private theorem prime_1429 : Nat.Prime 1429 := by
  apply certificate 1429 6 [2, 2, 3, 7, 17] (by decide)
  · rw [residue_spec 1429 6 11 (1429-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 1429)^(((1429 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1429 6 11 ((1429-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 1429)^(((1429 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1429 6 11 ((1429-1)/3) (by decide)]
      decide +kernel
    have h7 : ((6 : ℕ) : ZMod 1429)^(((1429 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 1429 6 11 ((1429-1)/7) (by decide)]
      decide +kernel
    have h17 : ((6 : ℕ) : ZMod 1429)^(((1429 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 1429 6 11 ((1429-1)/17) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_17, h17⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_1567 : Nat.Prime 1567 := by
  apply certificate 1567 3 [2, 3, 3, 3, 29] (by decide)
  · rw [residue_spec 1567 3 11 (1567-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 1567)^(((1567 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1567 3 11 ((1567-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 1567)^(((1567 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1567 3 11 ((1567-1)/3) (by decide)]
      decide +kernel
    have h29 : ((3 : ℕ) : ZMod 1567)^(((1567 : ℕ)-1)/29) ≠ 1 := by
      rw [residue_spec 1567 3 11 ((1567-1)/29) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_29, h29⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_2297 : Nat.Prime 2297 := by
  apply certificate 2297 5 [2, 2, 2, 7, 41] (by decide)
  · rw [residue_spec 2297 5 12 (2297-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 2297)^(((2297 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2297 5 12 ((2297-1)/2) (by decide)]
      decide +kernel
    have h7 : ((5 : ℕ) : ZMod 2297)^(((2297 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 2297 5 12 ((2297-1)/7) (by decide)]
      decide +kernel
    have h41 : ((5 : ℕ) : ZMod 2297)^(((2297 : ℕ)-1)/41) ≠ 1 := by
      rw [residue_spec 2297 5 12 ((2297-1)/41) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_41, h41⟩, trivial⟩⟩⟩⟩⟩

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

private theorem prime_4111 : Nat.Prime 4111 := by
  apply certificate 4111 12 [2, 3, 5, 137] (by decide)
  · rw [residue_spec 4111 12 13 (4111-1) (by decide)]
    decide +kernel
  · have h2 : ((12 : ℕ) : ZMod 4111)^(((4111 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 4111 12 13 ((4111-1)/2) (by decide)]
      decide +kernel
    have h3 : ((12 : ℕ) : ZMod 4111)^(((4111 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 4111 12 13 ((4111-1)/3) (by decide)]
      decide +kernel
    have h5 : ((12 : ℕ) : ZMod 4111)^(((4111 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 4111 12 13 ((4111-1)/5) (by decide)]
      decide +kernel
    have h137 : ((12 : ℕ) : ZMod 4111)^(((4111 : ℕ)-1)/137) ≠ 1 := by
      rw [residue_spec 4111 12 13 ((4111-1)/137) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_137, h137⟩, trivial⟩⟩⟩⟩

private theorem prime_5701 : Nat.Prime 5701 := by
  apply certificate 5701 2 [2, 2, 3, 5, 5, 19] (by decide)
  · rw [residue_spec 5701 2 13 (5701-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 5701)^(((5701 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 5701 2 13 ((5701-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 5701)^(((5701 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 5701 2 13 ((5701-1)/3) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 5701)^(((5701 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 5701 2 13 ((5701-1)/5) (by decide)]
      decide +kernel
    have h19 : ((2 : ℕ) : ZMod 5701)^(((5701 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 5701 2 13 ((5701-1)/19) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_19, h19⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_6551 : Nat.Prime 6551 := by
  apply certificate 6551 17 [2, 5, 5, 131] (by decide)
  · rw [residue_spec 6551 17 13 (6551-1) (by decide)]
    decide +kernel
  · have h2 : ((17 : ℕ) : ZMod 6551)^(((6551 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 6551 17 13 ((6551-1)/2) (by decide)]
      decide +kernel
    have h5 : ((17 : ℕ) : ZMod 6551)^(((6551 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 6551 17 13 ((6551-1)/5) (by decide)]
      decide +kernel
    have h131 : ((17 : ℕ) : ZMod 6551)^(((6551 : ℕ)-1)/131) ≠ 1 := by
      rw [residue_spec 6551 17 13 ((6551-1)/131) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_131, h131⟩, trivial⟩⟩⟩⟩

private theorem prime_7129 : Nat.Prime 7129 := by
  apply certificate 7129 7 [2, 2, 2, 3, 3, 3, 3, 11] (by decide)
  · rw [residue_spec 7129 7 13 (7129-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 7129)^(((7129 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 7129 7 13 ((7129-1)/2) (by decide)]
      decide +kernel
    have h3 : ((7 : ℕ) : ZMod 7129)^(((7129 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 7129 7 13 ((7129-1)/3) (by decide)]
      decide +kernel
    have h11 : ((7 : ℕ) : ZMod 7129)^(((7129 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 7129 7 13 ((7129-1)/11) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_11, h11⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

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

private theorem prime_1069 : Nat.Prime 1069 := by
  apply certificate 1069 6 [2, 2, 3, 89] (by decide)
  · rw [residue_spec 1069 6 11 (1069-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 1069)^(((1069 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1069 6 11 ((1069-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 1069)^(((1069 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1069 6 11 ((1069-1)/3) (by decide)]
      decide +kernel
    have h89 : ((6 : ℕ) : ZMod 1069)^(((1069 : ℕ)-1)/89) ≠ 1 := by
      rw [residue_spec 1069 6 11 ((1069-1)/89) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_89, h89⟩, trivial⟩⟩⟩⟩

private theorem prime_10691 : Nat.Prime 10691 := by
  apply certificate 10691 2 [2, 5, 1069] (by decide)
  · rw [residue_spec 10691 2 14 (10691-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 10691)^(((10691 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 10691 2 14 ((10691-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 10691)^(((10691 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 10691 2 14 ((10691-1)/5) (by decide)]
      decide +kernel
    have h1069 : ((2 : ℕ) : ZMod 10691)^(((10691 : ℕ)-1)/1069) ≠ 1 := by
      rw [residue_spec 10691 2 14 ((10691-1)/1069) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_1069, h1069⟩, trivial⟩⟩⟩

private theorem prime_10753 : Nat.Prime 10753 := by
  apply certificate 10753 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide)
  · rw [residue_spec 10753 11 14 (10753-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 10753)^(((10753 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 10753 11 14 ((10753-1)/2) (by decide)]
      decide +kernel
    have h3 : ((11 : ℕ) : ZMod 10753)^(((10753 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 10753 11 14 ((10753-1)/3) (by decide)]
      decide +kernel
    have h7 : ((11 : ℕ) : ZMod 10753)^(((10753 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 10753 11 14 ((10753-1)/7) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_15233 : Nat.Prime 15233 := by
  apply certificate 15233 3 [2, 2, 2, 2, 2, 2, 2, 7, 17] (by decide)
  · rw [residue_spec 15233 3 14 (15233-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 15233)^(((15233 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 15233 3 14 ((15233-1)/2) (by decide)]
      decide +kernel
    have h7 : ((3 : ℕ) : ZMod 15233)^(((15233 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 15233 3 14 ((15233-1)/7) (by decide)]
      decide +kernel
    have h17 : ((3 : ℕ) : ZMod 15233)^(((15233 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 15233 3 14 ((15233-1)/17) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_17, h17⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_331 : Nat.Prime 331 := by
  apply certificate 331 3 [2, 3, 5, 11] (by decide)
  · rw [residue_spec 331 3 9 (331-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 331)^(((331 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 331 3 9 ((331-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 331)^(((331 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 331 3 9 ((331-1)/3) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 331)^(((331 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 331 3 9 ((331-1)/5) (by decide)]
      decide +kernel
    have h11 : ((3 : ℕ) : ZMod 331)^(((331 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 331 3 9 ((331-1)/11) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_11, h11⟩, trivial⟩⟩⟩⟩

private theorem prime_29129 : Nat.Prime 29129 := by
  apply certificate 29129 3 [2, 2, 2, 11, 331] (by decide)
  · rw [residue_spec 29129 3 15 (29129-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 29129)^(((29129 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 29129 3 15 ((29129-1)/2) (by decide)]
      decide +kernel
    have h11 : ((3 : ℕ) : ZMod 29129)^(((29129 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 29129 3 15 ((29129-1)/11) (by decide)]
      decide +kernel
    have h331 : ((3 : ℕ) : ZMod 29129)^(((29129 : ℕ)-1)/331) ≠ 1 := by
      rw [residue_spec 29129 3 15 ((29129-1)/331) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_331, h331⟩, trivial⟩⟩⟩⟩⟩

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

private theorem prime_31627 : Nat.Prime 31627 := by
  apply certificate 31627 3 [2, 3, 3, 7, 251] (by decide)
  · rw [residue_spec 31627 3 15 (31627-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 31627)^(((31627 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 31627 3 15 ((31627-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 31627)^(((31627 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 31627 3 15 ((31627-1)/3) (by decide)]
      decide +kernel
    have h7 : ((3 : ℕ) : ZMod 31627)^(((31627 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 31627 3 15 ((31627-1)/7) (by decide)]
      decide +kernel
    have h251 : ((3 : ℕ) : ZMod 31627)^(((31627 : ℕ)-1)/251) ≠ 1 := by
      rw [residue_spec 31627 3 15 ((31627-1)/251) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_251, h251⟩, trivial⟩⟩⟩⟩⟩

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

private theorem prime_55579 : Nat.Prime 55579 := by
  apply certificate 55579 2 [2, 3, 59, 157] (by decide)
  · rw [residue_spec 55579 2 16 (55579-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 55579)^(((55579 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 55579 2 16 ((55579-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 55579)^(((55579 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 55579 2 16 ((55579-1)/3) (by decide)]
      decide +kernel
    have h59 : ((2 : ℕ) : ZMod 55579)^(((55579 : ℕ)-1)/59) ≠ 1 := by
      rw [residue_spec 55579 2 16 ((55579-1)/59) (by decide)]
      decide +kernel
    have h157 : ((2 : ℕ) : ZMod 55579)^(((55579 : ℕ)-1)/157) ≠ 1 := by
      rw [residue_spec 55579 2 16 ((55579-1)/157) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_59, h59⟩, ⟨⟨prime_157, h157⟩, trivial⟩⟩⟩⟩

private theorem prime_2357 : Nat.Prime 2357 := by
  apply certificate 2357 2 [2, 2, 19, 31] (by decide)
  · rw [residue_spec 2357 2 12 (2357-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 2357)^(((2357 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2357 2 12 ((2357-1)/2) (by decide)]
      decide +kernel
    have h19 : ((2 : ℕ) : ZMod 2357)^(((2357 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 2357 2 12 ((2357-1)/19) (by decide)]
      decide +kernel
    have h31 : ((2 : ℕ) : ZMod 2357)^(((2357 : ℕ)-1)/31) ≠ 1 := by
      rw [residue_spec 2357 2 12 ((2357-1)/31) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_31, h31⟩, trivial⟩⟩⟩⟩

private theorem prime_56569 : Nat.Prime 56569 := by
  apply certificate 56569 11 [2, 2, 2, 3, 2357] (by decide)
  · rw [residue_spec 56569 11 16 (56569-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 56569)^(((56569 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 56569 11 16 ((56569-1)/2) (by decide)]
      decide +kernel
    have h3 : ((11 : ℕ) : ZMod 56569)^(((56569 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 56569 11 16 ((56569-1)/3) (by decide)]
      decide +kernel
    have h2357 : ((11 : ℕ) : ZMod 56569)^(((56569 : ℕ)-1)/2357) ≠ 1 := by
      rw [residue_spec 56569 11 16 ((56569-1)/2357) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_2357, h2357⟩, trivial⟩⟩⟩⟩⟩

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

private theorem prime_127507 : Nat.Prime 127507 := by
  apply certificate 127507 19 [2, 3, 79, 269] (by decide)
  · rw [residue_spec 127507 19 17 (127507-1) (by decide)]
    decide +kernel
  · have h2 : ((19 : ℕ) : ZMod 127507)^(((127507 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 127507 19 17 ((127507-1)/2) (by decide)]
      decide +kernel
    have h3 : ((19 : ℕ) : ZMod 127507)^(((127507 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 127507 19 17 ((127507-1)/3) (by decide)]
      decide +kernel
    have h79 : ((19 : ℕ) : ZMod 127507)^(((127507 : ℕ)-1)/79) ≠ 1 := by
      rw [residue_spec 127507 19 17 ((127507-1)/79) (by decide)]
      decide +kernel
    have h269 : ((19 : ℕ) : ZMod 127507)^(((127507 : ℕ)-1)/269) ≠ 1 := by
      rw [residue_spec 127507 19 17 ((127507-1)/269) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_79, h79⟩, ⟨⟨prime_269, h269⟩, trivial⟩⟩⟩⟩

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

private theorem prime_162499 : Nat.Prime 162499 := by
  apply certificate 162499 2 [2, 3, 7, 53, 73] (by decide)
  · rw [residue_spec 162499 2 18 (162499-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 162499)^(((162499 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 162499 2 18 ((162499-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 162499)^(((162499 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 162499 2 18 ((162499-1)/3) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 162499)^(((162499 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 162499 2 18 ((162499-1)/7) (by decide)]
      decide +kernel
    have h53 : ((2 : ℕ) : ZMod 162499)^(((162499 : ℕ)-1)/53) ≠ 1 := by
      rw [residue_spec 162499 2 18 ((162499-1)/53) (by decide)]
      decide +kernel
    have h73 : ((2 : ℕ) : ZMod 162499)^(((162499 : ℕ)-1)/73) ≠ 1 := by
      rw [residue_spec 162499 2 18 ((162499-1)/73) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_53, h53⟩, ⟨⟨prime_73, h73⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_433 : Nat.Prime 433 := by
  apply certificate 433 5 [2, 2, 2, 2, 3, 3, 3] (by decide)
  · rw [residue_spec 433 5 9 (433-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 433)^(((433 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 433 5 9 ((433-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 433)^(((433 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 433 5 9 ((433-1)/3) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, trivial⟩⟩⟩⟩⟩⟩⟩

private theorem prime_1733 : Nat.Prime 1733 := by
  apply certificate 1733 2 [2, 2, 433] (by decide)
  · rw [residue_spec 1733 2 11 (1733-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 1733)^(((1733 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1733 2 11 ((1733-1)/2) (by decide)]
      decide +kernel
    have h433 : ((2 : ℕ) : ZMod 1733)^(((1733 : ℕ)-1)/433) ≠ 1 := by
      rw [residue_spec 1733 2 11 ((1733-1)/433) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_433, h433⟩, trivial⟩⟩⟩

private theorem prime_3467 : Nat.Prime 3467 := by
  apply certificate 3467 2 [2, 1733] (by decide)
  · rw [residue_spec 3467 2 12 (3467-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 3467)^(((3467 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3467 2 12 ((3467-1)/2) (by decide)]
      decide +kernel
    have h1733 : ((2 : ℕ) : ZMod 3467)^(((3467 : ℕ)-1)/1733) ≠ 1 := by
      rw [residue_spec 3467 2 12 ((3467-1)/1733) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_1733, h1733⟩, trivial⟩⟩

private theorem prime_187219 : Nat.Prime 187219 := by
  apply certificate 187219 7 [2, 3, 3, 3, 3467] (by decide)
  · rw [residue_spec 187219 7 18 (187219-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 187219)^(((187219 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 187219 7 18 ((187219-1)/2) (by decide)]
      decide +kernel
    have h3 : ((7 : ℕ) : ZMod 187219)^(((187219 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 187219 7 18 ((187219-1)/3) (by decide)]
      decide +kernel
    have h3467 : ((7 : ℕ) : ZMod 187219)^(((187219 : ℕ)-1)/3467) ≠ 1 := by
      rw [residue_spec 187219 7 18 ((187219-1)/3467) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3467, h3467⟩, trivial⟩⟩⟩⟩⟩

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

private theorem prime_328891 : Nat.Prime 328891 := by
  apply certificate 328891 2 [2, 3, 5, 19, 577] (by decide)
  · rw [residue_spec 328891 2 19 (328891-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 328891)^(((328891 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 328891 2 19 ((328891-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 328891)^(((328891 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 328891 2 19 ((328891-1)/3) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 328891)^(((328891 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 328891 2 19 ((328891-1)/5) (by decide)]
      decide +kernel
    have h19 : ((2 : ℕ) : ZMod 328891)^(((328891 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 328891 2 19 ((328891-1)/19) (by decide)]
      decide +kernel
    have h577 : ((2 : ℕ) : ZMod 328891)^(((328891 : ℕ)-1)/577) ≠ 1 := by
      rw [residue_spec 328891 2 19 ((328891-1)/577) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_577, h577⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_41737 : Nat.Prime 41737 := by
  apply certificate 41737 5 [2, 2, 2, 3, 37, 47] (by decide)
  · rw [residue_spec 41737 5 16 (41737-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 41737)^(((41737 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 41737 5 16 ((41737-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 41737)^(((41737 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 41737 5 16 ((41737-1)/3) (by decide)]
      decide +kernel
    have h37 : ((5 : ℕ) : ZMod 41737)^(((41737 : ℕ)-1)/37) ≠ 1 := by
      rw [residue_spec 41737 5 16 ((41737-1)/37) (by decide)]
      decide +kernel
    have h47 : ((5 : ℕ) : ZMod 41737)^(((41737 : ℕ)-1)/47) ≠ 1 := by
      rw [residue_spec 41737 5 16 ((41737-1)/47) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_37, h37⟩, ⟨⟨prime_47, h47⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_417371 : Nat.Prime 417371 := by
  apply certificate 417371 2 [2, 5, 41737] (by decide)
  · rw [residue_spec 417371 2 19 (417371-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 417371)^(((417371 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 417371 2 19 ((417371-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 417371)^(((417371 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 417371 2 19 ((417371-1)/5) (by decide)]
      decide +kernel
    have h41737 : ((2 : ℕ) : ZMod 417371)^(((417371 : ℕ)-1)/41737) ≠ 1 := by
      rw [residue_spec 417371 2 19 ((417371-1)/41737) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_41737, h41737⟩, trivial⟩⟩⟩

private theorem prime_623881 : Nat.Prime 623881 := by
  apply certificate 623881 7 [2, 2, 2, 3, 3, 5, 1733] (by decide)
  · rw [residue_spec 623881 7 20 (623881-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 623881)^(((623881 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 623881 7 20 ((623881-1)/2) (by decide)]
      decide +kernel
    have h3 : ((7 : ℕ) : ZMod 623881)^(((623881 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 623881 7 20 ((623881-1)/3) (by decide)]
      decide +kernel
    have h5 : ((7 : ℕ) : ZMod 623881)^(((623881 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 623881 7 20 ((623881-1)/5) (by decide)]
      decide +kernel
    have h1733 : ((7 : ℕ) : ZMod 623881)^(((623881 : ℕ)-1)/1733) ≠ 1 := by
      rw [residue_spec 623881 7 20 ((623881-1)/1733) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_1733, h1733⟩, trivial⟩⟩⟩⟩⟩⟩⟩

private theorem prime_307 : Nat.Prime 307 := by
  apply certificate 307 5 [2, 3, 3, 17] (by decide)
  · rw [residue_spec 307 5 9 (307-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 307)^(((307 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 307 5 9 ((307-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 307)^(((307 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 307 5 9 ((307-1)/3) (by decide)]
      decide +kernel
    have h17 : ((5 : ℕ) : ZMod 307)^(((307 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 307 5 9 ((307-1)/17) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_17, h17⟩, trivial⟩⟩⟩⟩

private theorem prime_1229 : Nat.Prime 1229 := by
  apply certificate 1229 2 [2, 2, 307] (by decide)
  · rw [residue_spec 1229 2 11 (1229-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 1229)^(((1229 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1229 2 11 ((1229-1)/2) (by decide)]
      decide +kernel
    have h307 : ((2 : ℕ) : ZMod 1229)^(((1229 : ℕ)-1)/307) ≠ 1 := by
      rw [residue_spec 1229 2 11 ((1229-1)/307) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_307, h307⟩, trivial⟩⟩⟩

private theorem prime_22123 : Nat.Prime 22123 := by
  apply certificate 22123 2 [2, 3, 3, 1229] (by decide)
  · rw [residue_spec 22123 2 15 (22123-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 22123)^(((22123 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 22123 2 15 ((22123-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 22123)^(((22123 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 22123 2 15 ((22123-1)/3) (by decide)]
      decide +kernel
    have h1229 : ((2 : ℕ) : ZMod 22123)^(((22123 : ℕ)-1)/1229) ≠ 1 := by
      rw [residue_spec 22123 2 15 ((22123-1)/1229) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_1229, h1229⟩, trivial⟩⟩⟩⟩

private theorem prime_752183 : Nat.Prime 752183 := by
  apply certificate 752183 5 [2, 17, 22123] (by decide)
  · rw [residue_spec 752183 5 20 (752183-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 752183)^(((752183 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 752183 5 20 ((752183-1)/2) (by decide)]
      decide +kernel
    have h17 : ((5 : ℕ) : ZMod 752183)^(((752183 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 752183 5 20 ((752183-1)/17) (by decide)]
      decide +kernel
    have h22123 : ((5 : ℕ) : ZMod 752183)^(((752183 : ℕ)-1)/22123) ≠ 1 := by
      rw [residue_spec 752183 5 20 ((752183-1)/22123) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_22123, h22123⟩, trivial⟩⟩⟩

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

private theorem prime_216523 : Nat.Prime 216523 := by
  apply certificate 216523 2 [2, 3, 3, 23, 523] (by decide)
  · rw [residue_spec 216523 2 18 (216523-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 216523)^(((216523 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 216523 2 18 ((216523-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 216523)^(((216523 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 216523 2 18 ((216523-1)/3) (by decide)]
      decide +kernel
    have h23 : ((2 : ℕ) : ZMod 216523)^(((216523 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 216523 2 18 ((216523-1)/23) (by decide)]
      decide +kernel
    have h523 : ((2 : ℕ) : ZMod 216523)^(((216523 : ℕ)-1)/523) ≠ 1 := by
      rw [residue_spec 216523 2 18 ((216523-1)/523) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_23, h23⟩, ⟨⟨prime_523, h523⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_866093 : Nat.Prime 866093 := by
  apply certificate 866093 2 [2, 2, 216523] (by decide)
  · rw [residue_spec 866093 2 20 (866093-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 866093)^(((866093 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 866093 2 20 ((866093-1)/2) (by decide)]
      decide +kernel
    have h216523 : ((2 : ℕ) : ZMod 866093)^(((866093 : ℕ)-1)/216523) ≠ 1 := by
      rw [residue_spec 866093 2 20 ((866093-1)/216523) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_216523, h216523⟩, trivial⟩⟩⟩

private theorem prime_271 : Nat.Prime 271 := by
  apply certificate 271 6 [2, 3, 3, 3, 5] (by decide)
  · rw [residue_spec 271 6 9 (271-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 271)^(((271 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 271 6 9 ((271-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 271)^(((271 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 271 6 9 ((271-1)/3) (by decide)]
      decide +kernel
    have h5 : ((6 : ℕ) : ZMod 271)^(((271 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 271 6 9 ((271-1)/5) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_1627 : Nat.Prime 1627 := by
  apply certificate 1627 3 [2, 3, 271] (by decide)
  · rw [residue_spec 1627 3 11 (1627-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 1627)^(((1627 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1627 3 11 ((1627-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 1627)^(((1627 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1627 3 11 ((1627-1)/3) (by decide)]
      decide +kernel
    have h271 : ((3 : ℕ) : ZMod 1627)^(((1627 : ℕ)-1)/271) ≠ 1 := by
      rw [residue_spec 1627 3 11 ((1627-1)/271) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_271, h271⟩, trivial⟩⟩⟩

private theorem prime_45557 : Nat.Prime 45557 := by
  apply certificate 45557 3 [2, 2, 7, 1627] (by decide)
  · rw [residue_spec 45557 3 16 (45557-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 45557)^(((45557 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 45557 3 16 ((45557-1)/2) (by decide)]
      decide +kernel
    have h7 : ((3 : ℕ) : ZMod 45557)^(((45557 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 45557 3 16 ((45557-1)/7) (by decide)]
      decide +kernel
    have h1627 : ((3 : ℕ) : ZMod 45557)^(((45557 : ℕ)-1)/1627) ≠ 1 := by
      rw [residue_spec 45557 3 16 ((45557-1)/1627) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_1627, h1627⟩, trivial⟩⟩⟩⟩

private theorem prime_3006763 : Nat.Prime 3006763 := by
  apply certificate 3006763 3 [2, 3, 11, 45557] (by decide)
  · rw [residue_spec 3006763 3 22 (3006763-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 3006763)^(((3006763 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3006763 3 22 ((3006763-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 3006763)^(((3006763 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 3006763 3 22 ((3006763-1)/3) (by decide)]
      decide +kernel
    have h11 : ((3 : ℕ) : ZMod 3006763)^(((3006763 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 3006763 3 22 ((3006763-1)/11) (by decide)]
      decide +kernel
    have h45557 : ((3 : ℕ) : ZMod 3006763)^(((3006763 : ℕ)-1)/45557) ≠ 1 := by
      rw [residue_spec 3006763 3 22 ((3006763-1)/45557) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_45557, h45557⟩, trivial⟩⟩⟩⟩

private theorem prime_1993 : Nat.Prime 1993 := by
  apply certificate 1993 5 [2, 2, 2, 3, 83] (by decide)
  · rw [residue_spec 1993 5 11 (1993-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 1993)^(((1993 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1993 5 11 ((1993-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 1993)^(((1993 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1993 5 11 ((1993-1)/3) (by decide)]
      decide +kernel
    have h83 : ((5 : ℕ) : ZMod 1993)^(((1993 : ℕ)-1)/83) ≠ 1 := by
      rw [residue_spec 1993 5 11 ((1993-1)/83) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_83, h83⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_6182287 : Nat.Prime 6182287 := by
  apply certificate 6182287 6 [2, 3, 11, 47, 1993] (by decide)
  · rw [residue_spec 6182287 6 23 (6182287-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 6182287)^(((6182287 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 6182287 6 23 ((6182287-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 6182287)^(((6182287 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 6182287 6 23 ((6182287-1)/3) (by decide)]
      decide +kernel
    have h11 : ((6 : ℕ) : ZMod 6182287)^(((6182287 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 6182287 6 23 ((6182287-1)/11) (by decide)]
      decide +kernel
    have h47 : ((6 : ℕ) : ZMod 6182287)^(((6182287 : ℕ)-1)/47) ≠ 1 := by
      rw [residue_spec 6182287 6 23 ((6182287-1)/47) (by decide)]
      decide +kernel
    have h1993 : ((6 : ℕ) : ZMod 6182287)^(((6182287 : ℕ)-1)/1993) ≠ 1 := by
      rw [residue_spec 6182287 6 23 ((6182287-1)/1993) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_47, h47⟩, ⟨⟨prime_1993, h1993⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_90847 : Nat.Prime 90847 := by
  apply certificate 90847 5 [2, 3, 3, 7, 7, 103] (by decide)
  · rw [residue_spec 90847 5 17 (90847-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 90847)^(((90847 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 90847 5 17 ((90847-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 90847)^(((90847 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 90847 5 17 ((90847-1)/3) (by decide)]
      decide +kernel
    have h7 : ((5 : ℕ) : ZMod 90847)^(((90847 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 90847 5 17 ((90847-1)/7) (by decide)]
      decide +kernel
    have h103 : ((5 : ℕ) : ZMod 90847)^(((90847 : ℕ)-1)/103) ≠ 1 := by
      rw [residue_spec 90847 5 17 ((90847-1)/103) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_103, h103⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_7086067 : Nat.Prime 7086067 := by
  apply certificate 7086067 2 [2, 3, 13, 90847] (by decide)
  · rw [residue_spec 7086067 2 23 (7086067-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 7086067)^(((7086067 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 7086067 2 23 ((7086067-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 7086067)^(((7086067 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 7086067 2 23 ((7086067-1)/3) (by decide)]
      decide +kernel
    have h13 : ((2 : ℕ) : ZMod 7086067)^(((7086067 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 7086067 2 23 ((7086067-1)/13) (by decide)]
      decide +kernel
    have h90847 : ((2 : ℕ) : ZMod 7086067)^(((7086067 : ℕ)-1)/90847) ≠ 1 := by
      rw [residue_spec 7086067 2 23 ((7086067-1)/90847) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_90847, h90847⟩, trivial⟩⟩⟩⟩

private theorem prime_2347 : Nat.Prime 2347 := by
  apply certificate 2347 3 [2, 3, 17, 23] (by decide)
  · rw [residue_spec 2347 3 12 (2347-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 2347)^(((2347 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2347 3 12 ((2347-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 2347)^(((2347 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 2347 3 12 ((2347-1)/3) (by decide)]
      decide +kernel
    have h17 : ((3 : ℕ) : ZMod 2347)^(((2347 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 2347 3 12 ((2347-1)/17) (by decide)]
      decide +kernel
    have h23 : ((3 : ℕ) : ZMod 2347)^(((2347 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 2347 3 12 ((2347-1)/23) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_23, h23⟩, trivial⟩⟩⟩⟩

private theorem prime_65717 : Nat.Prime 65717 := by
  apply certificate 65717 2 [2, 2, 7, 2347] (by decide)
  · rw [residue_spec 65717 2 17 (65717-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 65717)^(((65717 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 65717 2 17 ((65717-1)/2) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 65717)^(((65717 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 65717 2 17 ((65717-1)/7) (by decide)]
      decide +kernel
    have h2347 : ((2 : ℕ) : ZMod 65717)^(((65717 : ℕ)-1)/2347) ≠ 1 := by
      rw [residue_spec 65717 2 17 ((65717-1)/2347) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_2347, h2347⟩, trivial⟩⟩⟩⟩

private theorem prime_3680153 : Nat.Prime 3680153 := by
  apply certificate 3680153 3 [2, 2, 2, 7, 65717] (by decide)
  · rw [residue_spec 3680153 3 22 (3680153-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 3680153)^(((3680153 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3680153 3 22 ((3680153-1)/2) (by decide)]
      decide +kernel
    have h7 : ((3 : ℕ) : ZMod 3680153)^(((3680153 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 3680153 3 22 ((3680153-1)/7) (by decide)]
      decide +kernel
    have h65717 : ((3 : ℕ) : ZMod 3680153)^(((3680153 : ℕ)-1)/65717) ≠ 1 := by
      rw [residue_spec 3680153 3 22 ((3680153-1)/65717) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_65717, h65717⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_7360307 : Nat.Prime 7360307 := by
  apply certificate 7360307 2 [2, 3680153] (by decide)
  · rw [residue_spec 7360307 2 23 (7360307-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 7360307)^(((7360307 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 7360307 2 23 ((7360307-1)/2) (by decide)]
      decide +kernel
    have h3680153 : ((2 : ℕ) : ZMod 7360307)^(((7360307 : ℕ)-1)/3680153) ≠ 1 := by
      rw [residue_spec 7360307 2 23 ((7360307-1)/3680153) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3680153, h3680153⟩, trivial⟩⟩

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

private theorem prime_13673731 : Nat.Prime 13673731 := by
  apply certificate 13673731 2 [2, 3, 5, 7, 19, 23, 149] (by decide)
  · rw [residue_spec 13673731 2 24 (13673731-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 13673731)^(((13673731 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 13673731 2 24 ((13673731-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 13673731)^(((13673731 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 13673731 2 24 ((13673731-1)/3) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 13673731)^(((13673731 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 13673731 2 24 ((13673731-1)/5) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 13673731)^(((13673731 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 13673731 2 24 ((13673731-1)/7) (by decide)]
      decide +kernel
    have h19 : ((2 : ℕ) : ZMod 13673731)^(((13673731 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 13673731 2 24 ((13673731-1)/19) (by decide)]
      decide +kernel
    have h23 : ((2 : ℕ) : ZMod 13673731)^(((13673731 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 13673731 2 24 ((13673731-1)/23) (by decide)]
      decide +kernel
    have h149 : ((2 : ℕ) : ZMod 13673731)^(((13673731 : ℕ)-1)/149) ≠ 1 := by
      rw [residue_spec 13673731 2 24 ((13673731-1)/149) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_23, h23⟩, ⟨⟨prime_149, h149⟩, trivial⟩⟩⟩⟩⟩⟩⟩

private theorem prime_239 : Nat.Prime 239 := by
  apply certificate 239 7 [2, 7, 17] (by decide)
  · rw [residue_spec 239 7 8 (239-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 239)^(((239 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 239 7 8 ((239-1)/2) (by decide)]
      decide +kernel
    have h7 : ((7 : ℕ) : ZMod 239)^(((239 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 239 7 8 ((239-1)/7) (by decide)]
      decide +kernel
    have h17 : ((7 : ℕ) : ZMod 239)^(((239 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 239 7 8 ((239-1)/17) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_17, h17⟩, trivial⟩⟩⟩

private theorem prime_7649 : Nat.Prime 7649 := by
  apply certificate 7649 3 [2, 2, 2, 2, 2, 239] (by decide)
  · rw [residue_spec 7649 3 13 (7649-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 7649)^(((7649 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 7649 3 13 ((7649-1)/2) (by decide)]
      decide +kernel
    have h239 : ((3 : ℕ) : ZMod 7649)^(((7649 : ℕ)-1)/239) ≠ 1 := by
      rw [residue_spec 7649 3 13 ((7649-1)/239) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_239, h239⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_15299 : Nat.Prime 15299 := by
  apply certificate 15299 2 [2, 7649] (by decide)
  · rw [residue_spec 15299 2 14 (15299-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 15299)^(((15299 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 15299 2 14 ((15299-1)/2) (by decide)]
      decide +kernel
    have h7649 : ((2 : ℕ) : ZMod 15299)^(((15299 : ℕ)-1)/7649) ≠ 1 := by
      rw [residue_spec 15299 2 14 ((15299-1)/7649) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7649, h7649⟩, trivial⟩⟩

private theorem prime_36992983 : Nat.Prime 36992983 := by
  apply certificate 36992983 3 [2, 3, 13, 31, 15299] (by decide)
  · rw [residue_spec 36992983 3 26 (36992983-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 36992983)^(((36992983 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 36992983 3 26 ((36992983-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 36992983)^(((36992983 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 36992983 3 26 ((36992983-1)/3) (by decide)]
      decide +kernel
    have h13 : ((3 : ℕ) : ZMod 36992983)^(((36992983 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 36992983 3 26 ((36992983-1)/13) (by decide)]
      decide +kernel
    have h31 : ((3 : ℕ) : ZMod 36992983)^(((36992983 : ℕ)-1)/31) ≠ 1 := by
      rw [residue_spec 36992983 3 26 ((36992983-1)/31) (by decide)]
      decide +kernel
    have h15299 : ((3 : ℕ) : ZMod 36992983)^(((36992983 : ℕ)-1)/15299) ≠ 1 := by
      rw [residue_spec 36992983 3 26 ((36992983-1)/15299) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_31, h31⟩, ⟨⟨prime_15299, h15299⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_443 : Nat.Prime 443 := by
  apply certificate 443 2 [2, 13, 17] (by decide)
  · rw [residue_spec 443 2 9 (443-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 443)^(((443 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 443 2 9 ((443-1)/2) (by decide)]
      decide +kernel
    have h13 : ((2 : ℕ) : ZMod 443)^(((443 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 443 2 9 ((443-1)/13) (by decide)]
      decide +kernel
    have h17 : ((2 : ℕ) : ZMod 443)^(((443 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 443 2 9 ((443-1)/17) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_17, h17⟩, trivial⟩⟩⟩

private theorem prime_4441 : Nat.Prime 4441 := by
  apply certificate 4441 21 [2, 2, 2, 3, 5, 37] (by decide)
  · rw [residue_spec 4441 21 13 (4441-1) (by decide)]
    decide +kernel
  · have h2 : ((21 : ℕ) : ZMod 4441)^(((4441 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 4441 21 13 ((4441-1)/2) (by decide)]
      decide +kernel
    have h3 : ((21 : ℕ) : ZMod 4441)^(((4441 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 4441 21 13 ((4441-1)/3) (by decide)]
      decide +kernel
    have h5 : ((21 : ℕ) : ZMod 4441)^(((4441 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 4441 21 13 ((4441-1)/5) (by decide)]
      decide +kernel
    have h37 : ((21 : ℕ) : ZMod 4441)^(((4441 : ℕ)-1)/37) ≠ 1 := by
      rw [residue_spec 4441 21 13 ((4441-1)/37) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_37, h37⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_59020891 : Nat.Prime 59020891 := by
  apply certificate 59020891 13 [2, 3, 5, 443, 4441] (by decide)
  · rw [residue_spec 59020891 13 26 (59020891-1) (by decide)]
    decide +kernel
  · have h2 : ((13 : ℕ) : ZMod 59020891)^(((59020891 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 59020891 13 26 ((59020891-1)/2) (by decide)]
      decide +kernel
    have h3 : ((13 : ℕ) : ZMod 59020891)^(((59020891 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 59020891 13 26 ((59020891-1)/3) (by decide)]
      decide +kernel
    have h5 : ((13 : ℕ) : ZMod 59020891)^(((59020891 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 59020891 13 26 ((59020891-1)/5) (by decide)]
      decide +kernel
    have h443 : ((13 : ℕ) : ZMod 59020891)^(((59020891 : ℕ)-1)/443) ≠ 1 := by
      rw [residue_spec 59020891 13 26 ((59020891-1)/443) (by decide)]
      decide +kernel
    have h4441 : ((13 : ℕ) : ZMod 59020891)^(((59020891 : ℕ)-1)/4441) ≠ 1 := by
      rw [residue_spec 59020891 13 26 ((59020891-1)/4441) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_443, h443⟩, ⟨⟨prime_4441, h4441⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_167 : Nat.Prime 167 := by
  apply certificate 167 5 [2, 83] (by decide)
  · rw [residue_spec 167 5 8 (167-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 167)^(((167 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 167 5 8 ((167-1)/2) (by decide)]
      decide +kernel
    have h83 : ((5 : ℕ) : ZMod 167)^(((167 : ℕ)-1)/83) ≠ 1 := by
      rw [residue_spec 167 5 8 ((167-1)/83) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_83, h83⟩, trivial⟩⟩

private theorem prime_1123 : Nat.Prime 1123 := by
  apply certificate 1123 2 [2, 3, 11, 17] (by decide)
  · rw [residue_spec 1123 2 11 (1123-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 1123)^(((1123 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1123 2 11 ((1123-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 1123)^(((1123 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1123 2 11 ((1123-1)/3) (by decide)]
      decide +kernel
    have h11 : ((2 : ℕ) : ZMod 1123)^(((1123 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 1123 2 11 ((1123-1)/11) (by decide)]
      decide +kernel
    have h17 : ((2 : ℕ) : ZMod 1123)^(((1123 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 1123 2 11 ((1123-1)/17) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_17, h17⟩, trivial⟩⟩⟩⟩

private theorem prime_40429 : Nat.Prime 40429 := by
  apply certificate 40429 14 [2, 2, 3, 3, 1123] (by decide)
  · rw [residue_spec 40429 14 16 (40429-1) (by decide)]
    decide +kernel
  · have h2 : ((14 : ℕ) : ZMod 40429)^(((40429 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 40429 14 16 ((40429-1)/2) (by decide)]
      decide +kernel
    have h3 : ((14 : ℕ) : ZMod 40429)^(((40429 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 40429 14 16 ((40429-1)/3) (by decide)]
      decide +kernel
    have h1123 : ((14 : ℕ) : ZMod 40429)^(((40429 : ℕ)-1)/1123) ≠ 1 := by
      rw [residue_spec 40429 14 16 ((40429-1)/1123) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_1123, h1123⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_94523003 : Nat.Prime 94523003 := by
  apply certificate 94523003 5 [2, 7, 167, 40429] (by decide)
  · rw [residue_spec 94523003 5 27 (94523003-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 94523003)^(((94523003 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 94523003 5 27 ((94523003-1)/2) (by decide)]
      decide +kernel
    have h7 : ((5 : ℕ) : ZMod 94523003)^(((94523003 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 94523003 5 27 ((94523003-1)/7) (by decide)]
      decide +kernel
    have h167 : ((5 : ℕ) : ZMod 94523003)^(((94523003 : ℕ)-1)/167) ≠ 1 := by
      rw [residue_spec 94523003 5 27 ((94523003-1)/167) (by decide)]
      decide +kernel
    have h40429 : ((5 : ℕ) : ZMod 94523003)^(((94523003 : ℕ)-1)/40429) ≠ 1 := by
      rw [residue_spec 94523003 5 27 ((94523003-1)/40429) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_167, h167⟩, ⟨⟨prime_40429, h40429⟩, trivial⟩⟩⟩⟩

private theorem prime_25561 : Nat.Prime 25561 := by
  apply certificate 25561 11 [2, 2, 2, 3, 3, 5, 71] (by decide)
  · rw [residue_spec 25561 11 15 (25561-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 25561)^(((25561 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 25561 11 15 ((25561-1)/2) (by decide)]
      decide +kernel
    have h3 : ((11 : ℕ) : ZMod 25561)^(((25561 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 25561 11 15 ((25561-1)/3) (by decide)]
      decide +kernel
    have h5 : ((11 : ℕ) : ZMod 25561)^(((25561 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 25561 11 15 ((25561-1)/5) (by decide)]
      decide +kernel
    have h71 : ((11 : ℕ) : ZMod 25561)^(((25561 : ℕ)-1)/71) ≠ 1 := by
      rw [residue_spec 25561 11 15 ((25561-1)/71) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_71, h71⟩, trivial⟩⟩⟩⟩⟩⟩⟩

private theorem prime_116864893 : Nat.Prime 116864893 := by
  apply certificate 116864893 2 [2, 2, 3, 3, 127, 25561] (by decide)
  · rw [residue_spec 116864893 2 27 (116864893-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 116864893)^(((116864893 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 116864893 2 27 ((116864893-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 116864893)^(((116864893 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 116864893 2 27 ((116864893-1)/3) (by decide)]
      decide +kernel
    have h127 : ((2 : ℕ) : ZMod 116864893)^(((116864893 : ℕ)-1)/127) ≠ 1 := by
      rw [residue_spec 116864893 2 27 ((116864893-1)/127) (by decide)]
      decide +kernel
    have h25561 : ((2 : ℕ) : ZMod 116864893)^(((116864893 : ℕ)-1)/25561) ≠ 1 := by
      rw [residue_spec 116864893 2 27 ((116864893-1)/25561) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_127, h127⟩, ⟨⟨prime_25561, h25561⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_13313 : Nat.Prime 13313 := by
  apply certificate 13313 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13] (by decide)
  · rw [residue_spec 13313 3 14 (13313-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 13313)^(((13313 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 13313 3 14 ((13313-1)/2) (by decide)]
      decide +kernel
    have h13 : ((3 : ℕ) : ZMod 13313)^(((13313 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 13313 3 14 ((13313-1)/13) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_13, h13⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_26627 : Nat.Prime 26627 := by
  apply certificate 26627 2 [2, 13313] (by decide)
  · rw [residue_spec 26627 2 15 (26627-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 26627)^(((26627 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 26627 2 15 ((26627-1)/2) (by decide)]
      decide +kernel
    have h13313 : ((2 : ℕ) : ZMod 26627)^(((26627 : ℕ)-1)/13313) ≠ 1 := by
      rw [residue_spec 26627 2 15 ((26627-1)/13313) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_13313, h13313⟩, trivial⟩⟩

private theorem prime_192246941 : Nat.Prime 192246941 := by
  apply certificate 192246941 3 [2, 2, 5, 19, 19, 26627] (by decide)
  · rw [residue_spec 192246941 3 28 (192246941-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 192246941)^(((192246941 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 192246941 3 28 ((192246941-1)/2) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 192246941)^(((192246941 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 192246941 3 28 ((192246941-1)/5) (by decide)]
      decide +kernel
    have h19 : ((3 : ℕ) : ZMod 192246941)^(((192246941 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 192246941 3 28 ((192246941-1)/19) (by decide)]
      decide +kernel
    have h26627 : ((3 : ℕ) : ZMod 192246941)^(((192246941 : ℕ)-1)/26627) ≠ 1 := by
      rw [residue_spec 192246941 3 28 ((192246941-1)/26627) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_26627, h26627⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_384493883 : Nat.Prime 384493883 := by
  apply certificate 384493883 2 [2, 192246941] (by decide)
  · rw [residue_spec 384493883 2 29 (384493883-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 384493883)^(((384493883 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 384493883 2 29 ((384493883-1)/2) (by decide)]
      decide +kernel
    have h192246941 : ((2 : ℕ) : ZMod 384493883)^(((384493883 : ℕ)-1)/192246941) ≠ 1 := by
      rw [residue_spec 384493883 2 29 ((384493883-1)/192246941) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_192246941, h192246941⟩, trivial⟩⟩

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

private theorem prime_13841 : Nat.Prime 13841 := by
  apply certificate 13841 6 [2, 2, 2, 2, 5, 173] (by decide)
  · rw [residue_spec 13841 6 14 (13841-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 13841)^(((13841 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 13841 6 14 ((13841-1)/2) (by decide)]
      decide +kernel
    have h5 : ((6 : ℕ) : ZMod 13841)^(((13841 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 13841 6 14 ((13841-1)/5) (by decide)]
      decide +kernel
    have h173 : ((6 : ℕ) : ZMod 13841)^(((13841 : ℕ)-1)/173) ≠ 1 := by
      rw [residue_spec 13841 6 14 ((13841-1)/173) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_173, h173⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_83047 : Nat.Prime 83047 := by
  apply certificate 83047 3 [2, 3, 13841] (by decide)
  · rw [residue_spec 83047 3 17 (83047-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 83047)^(((83047 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 83047 3 17 ((83047-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 83047)^(((83047 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 83047 3 17 ((83047-1)/3) (by decide)]
      decide +kernel
    have h13841 : ((3 : ℕ) : ZMod 83047)^(((83047 : ℕ)-1)/13841) ≠ 1 := by
      rw [residue_spec 83047 3 17 ((83047-1)/13841) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_13841, h13841⟩, trivial⟩⟩⟩

private theorem prime_641787217 : Nat.Prime 641787217 := by
  apply certificate 641787217 5 [2, 2, 2, 2, 3, 7, 23, 83047] (by decide)
  · rw [residue_spec 641787217 5 30 (641787217-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 641787217)^(((641787217 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 641787217 5 30 ((641787217-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 641787217)^(((641787217 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 641787217 5 30 ((641787217-1)/3) (by decide)]
      decide +kernel
    have h7 : ((5 : ℕ) : ZMod 641787217)^(((641787217 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 641787217 5 30 ((641787217-1)/7) (by decide)]
      decide +kernel
    have h23 : ((5 : ℕ) : ZMod 641787217)^(((641787217 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 641787217 5 30 ((641787217-1)/23) (by decide)]
      decide +kernel
    have h83047 : ((5 : ℕ) : ZMod 641787217)^(((641787217 : ℕ)-1)/83047) ≠ 1 := by
      rw [residue_spec 641787217 5 30 ((641787217-1)/83047) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_23, h23⟩, ⟨⟨prime_83047, h83047⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_28409 : Nat.Prime 28409 := by
  apply certificate 28409 3 [2, 2, 2, 53, 67] (by decide)
  · rw [residue_spec 28409 3 15 (28409-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 28409)^(((28409 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 28409 3 15 ((28409-1)/2) (by decide)]
      decide +kernel
    have h53 : ((3 : ℕ) : ZMod 28409)^(((28409 : ℕ)-1)/53) ≠ 1 := by
      rw [residue_spec 28409 3 15 ((28409-1)/53) (by decide)]
      decide +kernel
    have h67 : ((3 : ℕ) : ZMod 28409)^(((28409 : ℕ)-1)/67) ≠ 1 := by
      rw [residue_spec 28409 3 15 ((28409-1)/67) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_53, h53⟩, ⟨⟨prime_67, h67⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_6035321597 : Nat.Prime 6035321597 := by
  apply certificate 6035321597 2 [2, 2, 173, 307, 28409] (by decide)
  · rw [residue_spec 6035321597 2 33 (6035321597-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 6035321597)^(((6035321597 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 6035321597 2 33 ((6035321597-1)/2) (by decide)]
      decide +kernel
    have h173 : ((2 : ℕ) : ZMod 6035321597)^(((6035321597 : ℕ)-1)/173) ≠ 1 := by
      rw [residue_spec 6035321597 2 33 ((6035321597-1)/173) (by decide)]
      decide +kernel
    have h307 : ((2 : ℕ) : ZMod 6035321597)^(((6035321597 : ℕ)-1)/307) ≠ 1 := by
      rw [residue_spec 6035321597 2 33 ((6035321597-1)/307) (by decide)]
      decide +kernel
    have h28409 : ((2 : ℕ) : ZMod 6035321597)^(((6035321597 : ℕ)-1)/28409) ≠ 1 := by
      rw [residue_spec 6035321597 2 33 ((6035321597-1)/28409) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_173, h173⟩, ⟨⟨prime_307, h307⟩, ⟨⟨prime_28409, h28409⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_16921 : Nat.Prime 16921 := by
  apply certificate 16921 17 [2, 2, 2, 3, 3, 5, 47] (by decide)
  · rw [residue_spec 16921 17 15 (16921-1) (by decide)]
    decide +kernel
  · have h2 : ((17 : ℕ) : ZMod 16921)^(((16921 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 16921 17 15 ((16921-1)/2) (by decide)]
      decide +kernel
    have h3 : ((17 : ℕ) : ZMod 16921)^(((16921 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 16921 17 15 ((16921-1)/3) (by decide)]
      decide +kernel
    have h5 : ((17 : ℕ) : ZMod 16921)^(((16921 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 16921 17 15 ((16921-1)/5) (by decide)]
      decide +kernel
    have h47 : ((17 : ℕ) : ZMod 16921)^(((16921 : ℕ)-1)/47) ≠ 1 := by
      rw [residue_spec 16921 17 15 ((16921-1)/47) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_47, h47⟩, trivial⟩⟩⟩⟩⟩⟩⟩

private theorem prime_743 : Nat.Prime 743 := by
  apply certificate 743 5 [2, 7, 53] (by decide)
  · rw [residue_spec 743 5 10 (743-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 743)^(((743 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 743 5 10 ((743-1)/2) (by decide)]
      decide +kernel
    have h7 : ((5 : ℕ) : ZMod 743)^(((743 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 743 5 10 ((743-1)/7) (by decide)]
      decide +kernel
    have h53 : ((5 : ℕ) : ZMod 743)^(((743 : ℕ)-1)/53) ≠ 1 := by
      rw [residue_spec 743 5 10 ((743-1)/53) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_53, h53⟩, trivial⟩⟩⟩

private theorem prime_99563 : Nat.Prime 99563 := by
  apply certificate 99563 2 [2, 67, 743] (by decide)
  · rw [residue_spec 99563 2 17 (99563-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 99563)^(((99563 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 99563 2 17 ((99563-1)/2) (by decide)]
      decide +kernel
    have h67 : ((2 : ℕ) : ZMod 99563)^(((99563 : ℕ)-1)/67) ≠ 1 := by
      rw [residue_spec 99563 2 17 ((99563-1)/67) (by decide)]
      decide +kernel
    have h743 : ((2 : ℕ) : ZMod 99563)^(((99563 : ℕ)-1)/743) ≠ 1 := by
      rw [residue_spec 99563 2 17 ((99563-1)/743) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_67, h67⟩, ⟨⟨prime_743, h743⟩, trivial⟩⟩⟩

private theorem prime_10108233139 : Nat.Prime 10108233139 := by
  apply certificate 10108233139 3 [2, 3, 16921, 99563] (by decide)
  · rw [residue_spec 10108233139 3 34 (10108233139-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 10108233139)^(((10108233139 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 10108233139 3 34 ((10108233139-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 10108233139)^(((10108233139 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 10108233139 3 34 ((10108233139-1)/3) (by decide)]
      decide +kernel
    have h16921 : ((3 : ℕ) : ZMod 10108233139)^(((10108233139 : ℕ)-1)/16921) ≠ 1 := by
      rw [residue_spec 10108233139 3 34 ((10108233139-1)/16921) (by decide)]
      decide +kernel
    have h99563 : ((3 : ℕ) : ZMod 10108233139)^(((10108233139 : ℕ)-1)/99563) ≠ 1 := by
      rw [residue_spec 10108233139 3 34 ((10108233139-1)/99563) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_16921, h16921⟩, ⟨⟨prime_99563, h99563⟩, trivial⟩⟩⟩⟩

private theorem prime_658601 : Nat.Prime 658601 := by
  apply certificate 658601 3 [2, 2, 2, 5, 5, 37, 89] (by decide)
  · rw [residue_spec 658601 3 20 (658601-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 658601)^(((658601 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 658601 3 20 ((658601-1)/2) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 658601)^(((658601 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 658601 3 20 ((658601-1)/5) (by decide)]
      decide +kernel
    have h37 : ((3 : ℕ) : ZMod 658601)^(((658601 : ℕ)-1)/37) ≠ 1 := by
      rw [residue_spec 658601 3 20 ((658601-1)/37) (by decide)]
      decide +kernel
    have h89 : ((3 : ℕ) : ZMod 658601)^(((658601 : ℕ)-1)/89) ≠ 1 := by
      rw [residue_spec 658601 3 20 ((658601-1)/89) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_37, h37⟩, ⟨⟨prime_89, h89⟩, trivial⟩⟩⟩⟩⟩⟩⟩

private theorem prime_17123627 : Nat.Prime 17123627 := by
  apply certificate 17123627 2 [2, 13, 658601] (by decide)
  · rw [residue_spec 17123627 2 25 (17123627-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 17123627)^(((17123627 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 17123627 2 25 ((17123627-1)/2) (by decide)]
      decide +kernel
    have h13 : ((2 : ℕ) : ZMod 17123627)^(((17123627 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 17123627 2 25 ((17123627-1)/13) (by decide)]
      decide +kernel
    have h658601 : ((2 : ℕ) : ZMod 17123627)^(((17123627 : ℕ)-1)/658601) ≠ 1 := by
      rw [residue_spec 17123627 2 25 ((17123627-1)/658601) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_658601, h658601⟩, trivial⟩⟩⟩

private theorem prime_342472541 : Nat.Prime 342472541 := by
  apply certificate 342472541 2 [2, 2, 5, 17123627] (by decide)
  · rw [residue_spec 342472541 2 29 (342472541-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 342472541)^(((342472541 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 342472541 2 29 ((342472541-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 342472541)^(((342472541 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 342472541 2 29 ((342472541-1)/5) (by decide)]
      decide +kernel
    have h17123627 : ((2 : ℕ) : ZMod 342472541)^(((342472541 : ℕ)-1)/17123627) ≠ 1 := by
      rw [residue_spec 342472541 2 29 ((342472541-1)/17123627) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_17123627, h17123627⟩, trivial⟩⟩⟩⟩

private theorem prime_26712858199 : Nat.Prime 26712858199 := by
  apply certificate 26712858199 3 [2, 3, 13, 342472541] (by decide)
  · rw [residue_spec 26712858199 3 35 (26712858199-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 26712858199)^(((26712858199 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 26712858199 3 35 ((26712858199-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 26712858199)^(((26712858199 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 26712858199 3 35 ((26712858199-1)/3) (by decide)]
      decide +kernel
    have h13 : ((3 : ℕ) : ZMod 26712858199)^(((26712858199 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 26712858199 3 35 ((26712858199-1)/13) (by decide)]
      decide +kernel
    have h342472541 : ((3 : ℕ) : ZMod 26712858199)^(((26712858199 : ℕ)-1)/342472541) ≠ 1 := by
      rw [residue_spec 26712858199 3 35 ((26712858199-1)/342472541) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_342472541, h342472541⟩, trivial⟩⟩⟩⟩

private theorem prime_3943 : Nat.Prime 3943 := by
  apply certificate 3943 3 [2, 3, 3, 3, 73] (by decide)
  · rw [residue_spec 3943 3 12 (3943-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 3943)^(((3943 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3943 3 12 ((3943-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 3943)^(((3943 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 3943 3 12 ((3943-1)/3) (by decide)]
      decide +kernel
    have h73 : ((3 : ℕ) : ZMod 3943)^(((3943 : ℕ)-1)/73) ≠ 1 := by
      rw [residue_spec 3943 3 12 ((3943-1)/73) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_73, h73⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_2753 : Nat.Prime 2753 := by
  apply certificate 2753 3 [2, 2, 2, 2, 2, 2, 43] (by decide)
  · rw [residue_spec 2753 3 12 (2753-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 2753)^(((2753 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2753 3 12 ((2753-1)/2) (by decide)]
      decide +kernel
    have h43 : ((3 : ℕ) : ZMod 2753)^(((2753 : ℕ)-1)/43) ≠ 1 := by
      rw [residue_spec 2753 3 12 ((2753-1)/43) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_43, h43⟩, trivial⟩⟩⟩⟩⟩⟩⟩

private theorem prime_5507 : Nat.Prime 5507 := by
  apply certificate 5507 2 [2, 2753] (by decide)
  · rw [residue_spec 5507 2 13 (5507-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 5507)^(((5507 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 5507 2 13 ((5507-1)/2) (by decide)]
      decide +kernel
    have h2753 : ((2 : ℕ) : ZMod 5507)^(((5507 : ℕ)-1)/2753) ≠ 1 := by
      rw [residue_spec 5507 2 13 ((5507-1)/2753) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2753, h2753⟩, trivial⟩⟩

private theorem prime_1817311 : Nat.Prime 1817311 := by
  apply certificate 1817311 3 [2, 3, 5, 11, 5507] (by decide)
  · rw [residue_spec 1817311 3 21 (1817311-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 1817311)^(((1817311 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1817311 3 21 ((1817311-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 1817311)^(((1817311 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1817311 3 21 ((1817311-1)/3) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 1817311)^(((1817311 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 1817311 3 21 ((1817311-1)/5) (by decide)]
      decide +kernel
    have h11 : ((3 : ℕ) : ZMod 1817311)^(((1817311 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 1817311 3 21 ((1817311-1)/11) (by decide)]
      decide +kernel
    have h5507 : ((3 : ℕ) : ZMod 1817311)^(((1817311 : ℕ)-1)/5507) ≠ 1 := by
      rw [residue_spec 1817311 3 21 ((1817311-1)/5507) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_5507, h5507⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_42993943639 : Nat.Prime 42993943639 := by
  apply certificate 42993943639 3 [2, 3, 3943, 1817311] (by decide)
  · rw [residue_spec 42993943639 3 36 (42993943639-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 42993943639)^(((42993943639 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 42993943639 3 36 ((42993943639-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 42993943639)^(((42993943639 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 42993943639 3 36 ((42993943639-1)/3) (by decide)]
      decide +kernel
    have h3943 : ((3 : ℕ) : ZMod 42993943639)^(((42993943639 : ℕ)-1)/3943) ≠ 1 := by
      rw [residue_spec 42993943639 3 36 ((42993943639-1)/3943) (by decide)]
      decide +kernel
    have h1817311 : ((3 : ℕ) : ZMod 42993943639)^(((42993943639 : ℕ)-1)/1817311) ≠ 1 := by
      rw [residue_spec 42993943639 3 36 ((42993943639-1)/1817311) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3943, h3943⟩, ⟨⟨prime_1817311, h1817311⟩, trivial⟩⟩⟩⟩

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

private theorem prime_2467 : Nat.Prime 2467 := by
  apply certificate 2467 2 [2, 3, 3, 137] (by decide)
  · rw [residue_spec 2467 2 12 (2467-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 2467)^(((2467 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2467 2 12 ((2467-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 2467)^(((2467 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 2467 2 12 ((2467-1)/3) (by decide)]
      decide +kernel
    have h137 : ((2 : ℕ) : ZMod 2467)^(((2467 : ℕ)-1)/137) ≠ 1 := by
      rw [residue_spec 2467 2 12 ((2467-1)/137) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_137, h137⟩, trivial⟩⟩⟩⟩

private theorem prime_7919071 : Nat.Prime 7919071 := by
  apply certificate 7919071 15 [2, 3, 5, 107, 2467] (by decide)
  · rw [residue_spec 7919071 15 23 (7919071-1) (by decide)]
    decide +kernel
  · have h2 : ((15 : ℕ) : ZMod 7919071)^(((7919071 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 7919071 15 23 ((7919071-1)/2) (by decide)]
      decide +kernel
    have h3 : ((15 : ℕ) : ZMod 7919071)^(((7919071 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 7919071 15 23 ((7919071-1)/3) (by decide)]
      decide +kernel
    have h5 : ((15 : ℕ) : ZMod 7919071)^(((7919071 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 7919071 15 23 ((7919071-1)/5) (by decide)]
      decide +kernel
    have h107 : ((15 : ℕ) : ZMod 7919071)^(((7919071 : ℕ)-1)/107) ≠ 1 := by
      rw [residue_spec 7919071 15 23 ((7919071-1)/107) (by decide)]
      decide +kernel
    have h2467 : ((15 : ℕ) : ZMod 7919071)^(((7919071 : ℕ)-1)/2467) ≠ 1 := by
      rw [residue_spec 7919071 15 23 ((7919071-1)/2467) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_107, h107⟩, ⟨⟨prime_2467, h2467⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_45043675849 : Nat.Prime 45043675849 := by
  apply certificate 45043675849 33 [2, 2, 2, 3, 3, 79, 7919071] (by decide)
  · rw [residue_spec 45043675849 33 36 (45043675849-1) (by decide)]
    decide +kernel
  · have h2 : ((33 : ℕ) : ZMod 45043675849)^(((45043675849 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 45043675849 33 36 ((45043675849-1)/2) (by decide)]
      decide +kernel
    have h3 : ((33 : ℕ) : ZMod 45043675849)^(((45043675849 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 45043675849 33 36 ((45043675849-1)/3) (by decide)]
      decide +kernel
    have h79 : ((33 : ℕ) : ZMod 45043675849)^(((45043675849 : ℕ)-1)/79) ≠ 1 := by
      rw [residue_spec 45043675849 33 36 ((45043675849-1)/79) (by decide)]
      decide +kernel
    have h7919071 : ((33 : ℕ) : ZMod 45043675849)^(((45043675849 : ℕ)-1)/7919071) ≠ 1 := by
      rw [residue_spec 45043675849 33 36 ((45043675849-1)/7919071) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_79, h79⟩, ⟨⟨prime_7919071, h7919071⟩, trivial⟩⟩⟩⟩⟩⟩⟩

private theorem prime_179 : Nat.Prime 179 := by
  apply certificate 179 2 [2, 89] (by decide)
  · rw [residue_spec 179 2 8 (179-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 179)^(((179 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 179 2 8 ((179-1)/2) (by decide)]
      decide +kernel
    have h89 : ((2 : ℕ) : ZMod 179)^(((179 : ℕ)-1)/89) ≠ 1 := by
      rw [residue_spec 179 2 8 ((179-1)/89) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_89, h89⟩, trivial⟩⟩

private theorem prime_6803 : Nat.Prime 6803 := by
  apply certificate 6803 2 [2, 19, 179] (by decide)
  · rw [residue_spec 6803 2 13 (6803-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 6803)^(((6803 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 6803 2 13 ((6803-1)/2) (by decide)]
      decide +kernel
    have h19 : ((2 : ℕ) : ZMod 6803)^(((6803 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 6803 2 13 ((6803-1)/19) (by decide)]
      decide +kernel
    have h179 : ((2 : ℕ) : ZMod 6803)^(((6803 : ℕ)-1)/179) ≠ 1 := by
      rw [residue_spec 6803 2 13 ((6803-1)/179) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_179, h179⟩, trivial⟩⟩⟩

private theorem prime_81637 : Nat.Prime 81637 := by
  apply certificate 81637 2 [2, 2, 3, 6803] (by decide)
  · rw [residue_spec 81637 2 17 (81637-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 81637)^(((81637 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 81637 2 17 ((81637-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 81637)^(((81637 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 81637 2 17 ((81637-1)/3) (by decide)]
      decide +kernel
    have h6803 : ((2 : ℕ) : ZMod 81637)^(((81637 : ℕ)-1)/6803) ≠ 1 := by
      rw [residue_spec 81637 2 17 ((81637-1)/6803) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_6803, h6803⟩, trivial⟩⟩⟩⟩

private theorem prime_46859639 : Nat.Prime 46859639 := by
  apply certificate 46859639 7 [2, 7, 41, 81637] (by decide)
  · rw [residue_spec 46859639 7 26 (46859639-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 46859639)^(((46859639 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 46859639 7 26 ((46859639-1)/2) (by decide)]
      decide +kernel
    have h7 : ((7 : ℕ) : ZMod 46859639)^(((46859639 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 46859639 7 26 ((46859639-1)/7) (by decide)]
      decide +kernel
    have h41 : ((7 : ℕ) : ZMod 46859639)^(((46859639 : ℕ)-1)/41) ≠ 1 := by
      rw [residue_spec 46859639 7 26 ((46859639-1)/41) (by decide)]
      decide +kernel
    have h81637 : ((7 : ℕ) : ZMod 46859639)^(((46859639 : ℕ)-1)/81637) ≠ 1 := by
      rw [residue_spec 46859639 7 26 ((46859639-1)/81637) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_41, h41⟩, ⟨⟨prime_81637, h81637⟩, trivial⟩⟩⟩⟩

private theorem prime_29052976181 : Nat.Prime 29052976181 := by
  apply certificate 29052976181 2 [2, 2, 5, 31, 46859639] (by decide)
  · rw [residue_spec 29052976181 2 35 (29052976181-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 29052976181)^(((29052976181 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 29052976181 2 35 ((29052976181-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 29052976181)^(((29052976181 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 29052976181 2 35 ((29052976181-1)/5) (by decide)]
      decide +kernel
    have h31 : ((2 : ℕ) : ZMod 29052976181)^(((29052976181 : ℕ)-1)/31) ≠ 1 := by
      rw [residue_spec 29052976181 2 35 ((29052976181-1)/31) (by decide)]
      decide +kernel
    have h46859639 : ((2 : ℕ) : ZMod 29052976181)^(((29052976181 : ℕ)-1)/46859639) ≠ 1 := by
      rw [residue_spec 29052976181 2 35 ((29052976181-1)/46859639) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_31, h31⟩, ⟨⟨prime_46859639, h46859639⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_58105952363 : Nat.Prime 58105952363 := by
  apply certificate 58105952363 2 [2, 29052976181] (by decide)
  · rw [residue_spec 58105952363 2 36 (58105952363-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 58105952363)^(((58105952363 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 58105952363 2 36 ((58105952363-1)/2) (by decide)]
      decide +kernel
    have h29052976181 : ((2 : ℕ) : ZMod 58105952363)^(((58105952363 : ℕ)-1)/29052976181) ≠ 1 := by
      rw [residue_spec 58105952363 2 36 ((58105952363-1)/29052976181) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_29052976181, h29052976181⟩, trivial⟩⟩

private theorem prime_491 : Nat.Prime 491 := by
  apply certificate 491 2 [2, 5, 7, 7] (by decide)
  · rw [residue_spec 491 2 9 (491-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 491)^(((491 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 491 2 9 ((491-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 491)^(((491 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 491 2 9 ((491-1)/5) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 491)^(((491 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 491 2 9 ((491-1)/7) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_7, h7⟩, trivial⟩⟩⟩⟩

private theorem prime_27631 : Nat.Prime 27631 := by
  apply certificate 27631 6 [2, 3, 3, 5, 307] (by decide)
  · rw [residue_spec 27631 6 15 (27631-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 27631)^(((27631 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 27631 6 15 ((27631-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 27631)^(((27631 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 27631 6 15 ((27631-1)/3) (by decide)]
      decide +kernel
    have h5 : ((6 : ℕ) : ZMod 27631)^(((27631 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 27631 6 15 ((27631-1)/5) (by decide)]
      decide +kernel
    have h307 : ((6 : ℕ) : ZMod 27631)^(((27631 : ℕ)-1)/307) ≠ 1 := by
      rw [residue_spec 27631 6 15 ((27631-1)/307) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_307, h307⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_229252141259 : Nat.Prime 229252141259 := by
  apply certificate 229252141259 2 [2, 7, 17, 71, 491, 27631] (by decide)
  · rw [residue_spec 229252141259 2 38 (229252141259-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 229252141259)^(((229252141259 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 229252141259 2 38 ((229252141259-1)/2) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 229252141259)^(((229252141259 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 229252141259 2 38 ((229252141259-1)/7) (by decide)]
      decide +kernel
    have h17 : ((2 : ℕ) : ZMod 229252141259)^(((229252141259 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 229252141259 2 38 ((229252141259-1)/17) (by decide)]
      decide +kernel
    have h71 : ((2 : ℕ) : ZMod 229252141259)^(((229252141259 : ℕ)-1)/71) ≠ 1 := by
      rw [residue_spec 229252141259 2 38 ((229252141259-1)/71) (by decide)]
      decide +kernel
    have h491 : ((2 : ℕ) : ZMod 229252141259)^(((229252141259 : ℕ)-1)/491) ≠ 1 := by
      rw [residue_spec 229252141259 2 38 ((229252141259-1)/491) (by decide)]
      decide +kernel
    have h27631 : ((2 : ℕ) : ZMod 229252141259)^(((229252141259 : ℕ)-1)/27631) ≠ 1 := by
      rw [residue_spec 229252141259 2 38 ((229252141259-1)/27631) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_71, h71⟩, ⟨⟨prime_491, h491⟩, ⟨⟨prime_27631, h27631⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_827 : Nat.Prime 827 := by
  apply certificate 827 2 [2, 7, 59] (by decide)
  · rw [residue_spec 827 2 10 (827-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 827)^(((827 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 827 2 10 ((827-1)/2) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 827)^(((827 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 827 2 10 ((827-1)/7) (by decide)]
      decide +kernel
    have h59 : ((2 : ℕ) : ZMod 827)^(((827 : ℕ)-1)/59) ≠ 1 := by
      rw [residue_spec 827 2 10 ((827-1)/59) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_59, h59⟩, trivial⟩⟩⟩

private theorem prime_1543 : Nat.Prime 1543 := by
  apply certificate 1543 5 [2, 3, 257] (by decide)
  · rw [residue_spec 1543 5 11 (1543-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 1543)^(((1543 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1543 5 11 ((1543-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 1543)^(((1543 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1543 5 11 ((1543-1)/3) (by decide)]
      decide +kernel
    have h257 : ((5 : ℕ) : ZMod 1543)^(((1543 : ℕ)-1)/257) ≠ 1 := by
      rw [residue_spec 1543 5 11 ((1543-1)/257) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_257, h257⟩, trivial⟩⟩⟩

private theorem prime_1873 : Nat.Prime 1873 := by
  apply certificate 1873 10 [2, 2, 2, 2, 3, 3, 13] (by decide)
  · rw [residue_spec 1873 10 11 (1873-1) (by decide)]
    decide +kernel
  · have h2 : ((10 : ℕ) : ZMod 1873)^(((1873 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1873 10 11 ((1873-1)/2) (by decide)]
      decide +kernel
    have h3 : ((10 : ℕ) : ZMod 1873)^(((1873 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1873 10 11 ((1873-1)/3) (by decide)]
      decide +kernel
    have h13 : ((10 : ℕ) : ZMod 1873)^(((1873 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 1873 10 11 ((1873-1)/13) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_13, h13⟩, trivial⟩⟩⟩⟩⟩⟩⟩

private theorem prime_123619 : Nat.Prime 123619 := by
  apply certificate 123619 10 [2, 3, 11, 1873] (by decide)
  · rw [residue_spec 123619 10 17 (123619-1) (by decide)]
    decide +kernel
  · have h2 : ((10 : ℕ) : ZMod 123619)^(((123619 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 123619 10 17 ((123619-1)/2) (by decide)]
      decide +kernel
    have h3 : ((10 : ℕ) : ZMod 123619)^(((123619 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 123619 10 17 ((123619-1)/3) (by decide)]
      decide +kernel
    have h11 : ((10 : ℕ) : ZMod 123619)^(((123619 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 123619 10 17 ((123619-1)/11) (by decide)]
      decide +kernel
    have h1873 : ((10 : ℕ) : ZMod 123619)^(((123619 : ℕ)-1)/1873) ≠ 1 := by
      rw [residue_spec 123619 10 17 ((123619-1)/1873) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_1873, h1873⟩, trivial⟩⟩⟩⟩

private theorem prime_315490769519 : Nat.Prime 315490769519 := by
  apply certificate 315490769519 7 [2, 827, 1543, 123619] (by decide)
  · rw [residue_spec 315490769519 7 39 (315490769519-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 315490769519)^(((315490769519 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 315490769519 7 39 ((315490769519-1)/2) (by decide)]
      decide +kernel
    have h827 : ((7 : ℕ) : ZMod 315490769519)^(((315490769519 : ℕ)-1)/827) ≠ 1 := by
      rw [residue_spec 315490769519 7 39 ((315490769519-1)/827) (by decide)]
      decide +kernel
    have h1543 : ((7 : ℕ) : ZMod 315490769519)^(((315490769519 : ℕ)-1)/1543) ≠ 1 := by
      rw [residue_spec 315490769519 7 39 ((315490769519-1)/1543) (by decide)]
      decide +kernel
    have h123619 : ((7 : ℕ) : ZMod 315490769519)^(((315490769519 : ℕ)-1)/123619) ≠ 1 := by
      rw [residue_spec 315490769519 7 39 ((315490769519-1)/123619) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_827, h827⟩, ⟨⟨prime_1543, h1543⟩, ⟨⟨prime_123619, h123619⟩, trivial⟩⟩⟩⟩

private theorem prime_1151 : Nat.Prime 1151 := by
  apply certificate 1151 17 [2, 5, 5, 23] (by decide)
  · rw [residue_spec 1151 17 11 (1151-1) (by decide)]
    decide +kernel
  · have h2 : ((17 : ℕ) : ZMod 1151)^(((1151 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1151 17 11 ((1151-1)/2) (by decide)]
      decide +kernel
    have h5 : ((17 : ℕ) : ZMod 1151)^(((1151 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 1151 17 11 ((1151-1)/5) (by decide)]
      decide +kernel
    have h23 : ((17 : ℕ) : ZMod 1151)^(((1151 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 1151 17 11 ((1151-1)/23) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_23, h23⟩, trivial⟩⟩⟩⟩

private theorem prime_193 : Nat.Prime 193 := by
  apply certificate 193 5 [2, 2, 2, 2, 2, 2, 3] (by decide)
  · rw [residue_spec 193 5 8 (193-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 193)^(((193 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 193 5 8 ((193-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 193)^(((193 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 193 5 8 ((193-1)/3) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, trivial⟩⟩⟩⟩⟩⟩⟩

private theorem prime_773 : Nat.Prime 773 := by
  apply certificate 773 2 [2, 2, 193] (by decide)
  · rw [residue_spec 773 2 10 (773-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 773)^(((773 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 773 2 10 ((773-1)/2) (by decide)]
      decide +kernel
    have h193 : ((2 : ℕ) : ZMod 773)^(((773 : ℕ)-1)/193) ≠ 1 := by
      rw [residue_spec 773 2 10 ((773-1)/193) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_193, h193⟩, trivial⟩⟩⟩

private theorem prime_180883 : Nat.Prime 180883 := by
  apply certificate 180883 2 [2, 3, 3, 13, 773] (by decide)
  · rw [residue_spec 180883 2 18 (180883-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 180883)^(((180883 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 180883 2 18 ((180883-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 180883)^(((180883 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 180883 2 18 ((180883-1)/3) (by decide)]
      decide +kernel
    have h13 : ((2 : ℕ) : ZMod 180883)^(((180883 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 180883 2 18 ((180883-1)/13) (by decide)]
      decide +kernel
    have h773 : ((2 : ℕ) : ZMod 180883)^(((180883 : ℕ)-1)/773) ≠ 1 := by
      rw [residue_spec 180883 2 18 ((180883-1)/773) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_773, h773⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_19173599 : Nat.Prime 19173599 := by
  apply certificate 19173599 7 [2, 53, 180883] (by decide)
  · rw [residue_spec 19173599 7 25 (19173599-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 19173599)^(((19173599 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 19173599 7 25 ((19173599-1)/2) (by decide)]
      decide +kernel
    have h53 : ((7 : ℕ) : ZMod 19173599)^(((19173599 : ℕ)-1)/53) ≠ 1 := by
      rw [residue_spec 19173599 7 25 ((19173599-1)/53) (by decide)]
      decide +kernel
    have h180883 : ((7 : ℕ) : ZMod 19173599)^(((19173599 : ℕ)-1)/180883) ≠ 1 := by
      rw [residue_spec 19173599 7 25 ((19173599-1)/180883) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_53, h53⟩, ⟨⟨prime_180883, h180883⟩, trivial⟩⟩⟩

private theorem prime_529651498777 : Nat.Prime 529651498777 := by
  apply certificate 529651498777 10 [2, 2, 2, 3, 1151, 19173599] (by decide)
  · rw [residue_spec 529651498777 10 39 (529651498777-1) (by decide)]
    decide +kernel
  · have h2 : ((10 : ℕ) : ZMod 529651498777)^(((529651498777 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 529651498777 10 39 ((529651498777-1)/2) (by decide)]
      decide +kernel
    have h3 : ((10 : ℕ) : ZMod 529651498777)^(((529651498777 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 529651498777 10 39 ((529651498777-1)/3) (by decide)]
      decide +kernel
    have h1151 : ((10 : ℕ) : ZMod 529651498777)^(((529651498777 : ℕ)-1)/1151) ≠ 1 := by
      rw [residue_spec 529651498777 10 39 ((529651498777-1)/1151) (by decide)]
      decide +kernel
    have h19173599 : ((10 : ℕ) : ZMod 529651498777)^(((529651498777 : ℕ)-1)/19173599) ≠ 1 := by
      rw [residue_spec 529651498777 10 39 ((529651498777-1)/19173599) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_1151, h1151⟩, ⟨⟨prime_19173599, h19173599⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_631 : Nat.Prime 631 := by
  apply certificate 631 3 [2, 3, 3, 5, 7] (by decide)
  · rw [residue_spec 631 3 10 (631-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 631)^(((631 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 631 3 10 ((631-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 631)^(((631 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 631 3 10 ((631-1)/3) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 631)^(((631 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 631 3 10 ((631-1)/5) (by decide)]
      decide +kernel
    have h7 : ((3 : ℕ) : ZMod 631)^(((631 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 631 3 10 ((631-1)/7) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, trivial⟩⟩⟩⟩⟩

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

private theorem prime_653 : Nat.Prime 653 := by
  apply certificate 653 2 [2, 2, 163] (by decide)
  · rw [residue_spec 653 2 10 (653-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 653)^(((653 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 653 2 10 ((653-1)/2) (by decide)]
      decide +kernel
    have h163 : ((2 : ℕ) : ZMod 653)^(((653 : ℕ)-1)/163) ≠ 1 := by
      rw [residue_spec 653 2 10 ((653-1)/163) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_163, h163⟩, trivial⟩⟩⟩

private theorem prime_59334193 : Nat.Prime 59334193 := by
  apply certificate 59334193 5 [2, 2, 2, 2, 3, 3, 631, 653] (by decide)
  · rw [residue_spec 59334193 5 26 (59334193-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 59334193)^(((59334193 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 59334193 5 26 ((59334193-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 59334193)^(((59334193 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 59334193 5 26 ((59334193-1)/3) (by decide)]
      decide +kernel
    have h631 : ((5 : ℕ) : ZMod 59334193)^(((59334193 : ℕ)-1)/631) ≠ 1 := by
      rw [residue_spec 59334193 5 26 ((59334193-1)/631) (by decide)]
      decide +kernel
    have h653 : ((5 : ℕ) : ZMod 59334193)^(((59334193 : ℕ)-1)/653) ≠ 1 := by
      rw [residue_spec 59334193 5 26 ((59334193-1)/653) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_631, h631⟩, ⟨⟨prime_653, h653⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_237336773 : Nat.Prime 237336773 := by
  apply certificate 237336773 2 [2, 2, 59334193] (by decide)
  · rw [residue_spec 237336773 2 28 (237336773-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 237336773)^(((237336773 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 237336773 2 28 ((237336773-1)/2) (by decide)]
      decide +kernel
    have h59334193 : ((2 : ℕ) : ZMod 237336773)^(((237336773 : ℕ)-1)/59334193) ≠ 1 := by
      rw [residue_spec 237336773 2 28 ((237336773-1)/59334193) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_59334193, h59334193⟩, trivial⟩⟩⟩

private theorem prime_574354990661 : Nat.Prime 574354990661 := by
  apply certificate 574354990661 2 [2, 2, 5, 11, 11, 237336773] (by decide)
  · rw [residue_spec 574354990661 2 40 (574354990661-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 574354990661)^(((574354990661 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 574354990661 2 40 ((574354990661-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 574354990661)^(((574354990661 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 574354990661 2 40 ((574354990661-1)/5) (by decide)]
      decide +kernel
    have h11 : ((2 : ℕ) : ZMod 574354990661)^(((574354990661 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 574354990661 2 40 ((574354990661-1)/11) (by decide)]
      decide +kernel
    have h237336773 : ((2 : ℕ) : ZMod 574354990661)^(((574354990661 : ℕ)-1)/237336773) ≠ 1 := by
      rw [residue_spec 574354990661 2 40 ((574354990661-1)/237336773) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_237336773, h237336773⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_2791 : Nat.Prime 2791 := by
  apply certificate 2791 6 [2, 3, 3, 5, 31] (by decide)
  · rw [residue_spec 2791 6 12 (2791-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 2791)^(((2791 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2791 6 12 ((2791-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 2791)^(((2791 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 2791 6 12 ((2791-1)/3) (by decide)]
      decide +kernel
    have h5 : ((6 : ℕ) : ZMod 2791)^(((2791 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 2791 6 12 ((2791-1)/5) (by decide)]
      decide +kernel
    have h31 : ((6 : ℕ) : ZMod 2791)^(((2791 : ℕ)-1)/31) ≠ 1 := by
      rw [residue_spec 2791 6 12 ((2791-1)/31) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_31, h31⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_145133 : Nat.Prime 145133 := by
  apply certificate 145133 2 [2, 2, 13, 2791] (by decide)
  · rw [residue_spec 145133 2 18 (145133-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 145133)^(((145133 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 145133 2 18 ((145133-1)/2) (by decide)]
      decide +kernel
    have h13 : ((2 : ℕ) : ZMod 145133)^(((145133 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 145133 2 18 ((145133-1)/13) (by decide)]
      decide +kernel
    have h2791 : ((2 : ℕ) : ZMod 145133)^(((145133 : ℕ)-1)/2791) ≠ 1 := by
      rw [residue_spec 145133 2 18 ((145133-1)/2791) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_2791, h2791⟩, trivial⟩⟩⟩⟩

private theorem prime_1947812577041 : Nat.Prime 1947812577041 := by
  apply certificate 1947812577041 3 [2, 2, 2, 2, 5, 11, 101, 151, 145133] (by decide)
  · rw [residue_spec 1947812577041 3 41 (1947812577041-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 1947812577041)^(((1947812577041 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1947812577041 3 41 ((1947812577041-1)/2) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 1947812577041)^(((1947812577041 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 1947812577041 3 41 ((1947812577041-1)/5) (by decide)]
      decide +kernel
    have h11 : ((3 : ℕ) : ZMod 1947812577041)^(((1947812577041 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 1947812577041 3 41 ((1947812577041-1)/11) (by decide)]
      decide +kernel
    have h101 : ((3 : ℕ) : ZMod 1947812577041)^(((1947812577041 : ℕ)-1)/101) ≠ 1 := by
      rw [residue_spec 1947812577041 3 41 ((1947812577041-1)/101) (by decide)]
      decide +kernel
    have h151 : ((3 : ℕ) : ZMod 1947812577041)^(((1947812577041 : ℕ)-1)/151) ≠ 1 := by
      rw [residue_spec 1947812577041 3 41 ((1947812577041-1)/151) (by decide)]
      decide +kernel
    have h145133 : ((3 : ℕ) : ZMod 1947812577041)^(((1947812577041 : ℕ)-1)/145133) ≠ 1 := by
      rw [residue_spec 1947812577041 3 41 ((1947812577041-1)/145133) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_101, h101⟩, ⟨⟨prime_151, h151⟩, ⟨⟨prime_145133, h145133⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_2692289 : Nat.Prime 2692289 := by
  apply certificate 2692289 3 [2, 2, 2, 2, 2, 2, 23, 31, 59] (by decide)
  · rw [residue_spec 2692289 3 22 (2692289-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 2692289)^(((2692289 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2692289 3 22 ((2692289-1)/2) (by decide)]
      decide +kernel
    have h23 : ((3 : ℕ) : ZMod 2692289)^(((2692289 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 2692289 3 22 ((2692289-1)/23) (by decide)]
      decide +kernel
    have h31 : ((3 : ℕ) : ZMod 2692289)^(((2692289 : ℕ)-1)/31) ≠ 1 := by
      rw [residue_spec 2692289 3 22 ((2692289-1)/31) (by decide)]
      decide +kernel
    have h59 : ((3 : ℕ) : ZMod 2692289)^(((2692289 : ℕ)-1)/59) ≠ 1 := by
      rw [residue_spec 2692289 3 22 ((2692289-1)/59) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_23, h23⟩, ⟨⟨prime_31, h31⟩, ⟨⟨prime_59, h59⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_215383121 : Nat.Prime 215383121 := by
  apply certificate 215383121 3 [2, 2, 2, 2, 5, 2692289] (by decide)
  · rw [residue_spec 215383121 3 28 (215383121-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 215383121)^(((215383121 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 215383121 3 28 ((215383121-1)/2) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 215383121)^(((215383121 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 215383121 3 28 ((215383121-1)/5) (by decide)]
      decide +kernel
    have h2692289 : ((3 : ℕ) : ZMod 215383121)^(((215383121 : ℕ)-1)/2692289) ≠ 1 := by
      rw [residue_spec 215383121 3 28 ((215383121-1)/2692289) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_2692289, h2692289⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_430766243 : Nat.Prime 430766243 := by
  apply certificate 430766243 2 [2, 215383121] (by decide)
  · rw [residue_spec 430766243 2 29 (430766243-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 430766243)^(((430766243 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 430766243 2 29 ((430766243-1)/2) (by decide)]
      decide +kernel
    have h215383121 : ((2 : ℕ) : ZMod 430766243)^(((430766243 : ℕ)-1)/215383121) ≠ 1 := by
      rw [residue_spec 430766243 2 29 ((430766243-1)/215383121) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_215383121, h215383121⟩, trivial⟩⟩

private theorem prime_3446129944001 : Nat.Prime 3446129944001 := by
  apply certificate 3446129944001 6 [2, 2, 2, 2, 2, 2, 5, 5, 5, 430766243] (by decide)
  · rw [residue_spec 3446129944001 6 42 (3446129944001-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 3446129944001)^(((3446129944001 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3446129944001 6 42 ((3446129944001-1)/2) (by decide)]
      decide +kernel
    have h5 : ((6 : ℕ) : ZMod 3446129944001)^(((3446129944001 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 3446129944001 6 42 ((3446129944001-1)/5) (by decide)]
      decide +kernel
    have h430766243 : ((6 : ℕ) : ZMod 3446129944001)^(((3446129944001 : ℕ)-1)/430766243) ≠ 1 := by
      rw [residue_spec 3446129944001 6 42 ((3446129944001-1)/430766243) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_430766243, h430766243⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_109 : Nat.Prime 109 := by
  apply certificate 109 6 [2, 2, 3, 3, 3] (by decide)
  · rw [residue_spec 109 6 7 (109-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 109)^(((109 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 109 6 7 ((109-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 109)^(((109 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 109 6 7 ((109-1)/3) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, trivial⟩⟩⟩⟩⟩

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

private theorem prime_727249 : Nat.Prime 727249 := by
  apply certificate 727249 7 [2, 2, 2, 2, 3, 109, 139] (by decide)
  · rw [residue_spec 727249 7 20 (727249-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 727249)^(((727249 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 727249 7 20 ((727249-1)/2) (by decide)]
      decide +kernel
    have h3 : ((7 : ℕ) : ZMod 727249)^(((727249 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 727249 7 20 ((727249-1)/3) (by decide)]
      decide +kernel
    have h109 : ((7 : ℕ) : ZMod 727249)^(((727249 : ℕ)-1)/109) ≠ 1 := by
      rw [residue_spec 727249 7 20 ((727249-1)/109) (by decide)]
      decide +kernel
    have h139 : ((7 : ℕ) : ZMod 727249)^(((727249 : ℕ)-1)/139) ≠ 1 := by
      rw [residue_spec 727249 7 20 ((727249-1)/139) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_109, h109⟩, ⟨⟨prime_139, h139⟩, trivial⟩⟩⟩⟩⟩⟩⟩

private theorem prime_3560240207011 : Nat.Prime 3560240207011 := by
  apply certificate 3560240207011 3 [2, 3, 5, 17, 29, 331, 727249] (by decide)
  · rw [residue_spec 3560240207011 3 42 (3560240207011-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 3560240207011)^(((3560240207011 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3560240207011 3 42 ((3560240207011-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 3560240207011)^(((3560240207011 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 3560240207011 3 42 ((3560240207011-1)/3) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 3560240207011)^(((3560240207011 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 3560240207011 3 42 ((3560240207011-1)/5) (by decide)]
      decide +kernel
    have h17 : ((3 : ℕ) : ZMod 3560240207011)^(((3560240207011 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 3560240207011 3 42 ((3560240207011-1)/17) (by decide)]
      decide +kernel
    have h29 : ((3 : ℕ) : ZMod 3560240207011)^(((3560240207011 : ℕ)-1)/29) ≠ 1 := by
      rw [residue_spec 3560240207011 3 42 ((3560240207011-1)/29) (by decide)]
      decide +kernel
    have h331 : ((3 : ℕ) : ZMod 3560240207011)^(((3560240207011 : ℕ)-1)/331) ≠ 1 := by
      rw [residue_spec 3560240207011 3 42 ((3560240207011-1)/331) (by decide)]
      decide +kernel
    have h727249 : ((3 : ℕ) : ZMod 3560240207011)^(((3560240207011 : ℕ)-1)/727249) ≠ 1 := by
      rw [residue_spec 3560240207011 3 42 ((3560240207011-1)/727249) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_29, h29⟩, ⟨⟨prime_331, h331⟩, ⟨⟨prime_727249, h727249⟩, trivial⟩⟩⟩⟩⟩⟩⟩

private theorem prime_97 : Nat.Prime 97 := by
  apply certificate 97 5 [2, 2, 2, 2, 2, 3] (by decide)
  · rw [residue_spec 97 5 7 (97-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 97)^(((97 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 97 5 7 ((97-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 97)^(((97 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 97 5 7 ((97-1)/3) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_3299 : Nat.Prime 3299 := by
  apply certificate 3299 2 [2, 17, 97] (by decide)
  · rw [residue_spec 3299 2 12 (3299-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 3299)^(((3299 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3299 2 12 ((3299-1)/2) (by decide)]
      decide +kernel
    have h17 : ((2 : ℕ) : ZMod 3299)^(((3299 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 3299 2 12 ((3299-1)/17) (by decide)]
      decide +kernel
    have h97 : ((2 : ℕ) : ZMod 3299)^(((3299 : ℕ)-1)/97) ≠ 1 := by
      rw [residue_spec 3299 2 12 ((3299-1)/97) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_97, h97⟩, trivial⟩⟩⟩

private theorem prime_1597621 : Nat.Prime 1597621 := by
  apply certificate 1597621 2 [2, 2, 3, 5, 26627] (by decide)
  · rw [residue_spec 1597621 2 21 (1597621-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 1597621)^(((1597621 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1597621 2 21 ((1597621-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 1597621)^(((1597621 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1597621 2 21 ((1597621-1)/3) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 1597621)^(((1597621 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 1597621 2 21 ((1597621-1)/5) (by decide)]
      decide +kernel
    have h26627 : ((2 : ℕ) : ZMod 1597621)^(((1597621 : ℕ)-1)/26627) ≠ 1 := by
      rw [residue_spec 1597621 2 21 ((1597621-1)/26627) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_26627, h26627⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_895993785431 : Nat.Prime 895993785431 := by
  apply certificate 895993785431 19 [2, 5, 17, 3299, 1597621] (by decide)
  · rw [residue_spec 895993785431 19 40 (895993785431-1) (by decide)]
    decide +kernel
  · have h2 : ((19 : ℕ) : ZMod 895993785431)^(((895993785431 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 895993785431 19 40 ((895993785431-1)/2) (by decide)]
      decide +kernel
    have h5 : ((19 : ℕ) : ZMod 895993785431)^(((895993785431 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 895993785431 19 40 ((895993785431-1)/5) (by decide)]
      decide +kernel
    have h17 : ((19 : ℕ) : ZMod 895993785431)^(((895993785431 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 895993785431 19 40 ((895993785431-1)/17) (by decide)]
      decide +kernel
    have h3299 : ((19 : ℕ) : ZMod 895993785431)^(((895993785431 : ℕ)-1)/3299) ≠ 1 := by
      rw [residue_spec 895993785431 19 40 ((895993785431-1)/3299) (by decide)]
      decide +kernel
    have h1597621 : ((19 : ℕ) : ZMod 895993785431)^(((895993785431 : ℕ)-1)/1597621) ≠ 1 := by
      rw [residue_spec 895993785431 19 40 ((895993785431-1)/1597621) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_3299, h3299⟩, ⟨⟨prime_1597621, h1597621⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_7167950283449 : Nat.Prime 7167950283449 := by
  apply certificate 7167950283449 3 [2, 2, 2, 895993785431] (by decide)
  · rw [residue_spec 7167950283449 3 43 (7167950283449-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 7167950283449)^(((7167950283449 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 7167950283449 3 43 ((7167950283449-1)/2) (by decide)]
      decide +kernel
    have h895993785431 : ((3 : ℕ) : ZMod 7167950283449)^(((7167950283449 : ℕ)-1)/895993785431) ≠ 1 := by
      rw [residue_spec 7167950283449 3 43 ((7167950283449-1)/895993785431) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_895993785431, h895993785431⟩, trivial⟩⟩⟩⟩

private theorem prime_203011 : Nat.Prime 203011 := by
  apply certificate 203011 2 [2, 3, 5, 67, 101] (by decide)
  · rw [residue_spec 203011 2 18 (203011-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 203011)^(((203011 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 203011 2 18 ((203011-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 203011)^(((203011 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 203011 2 18 ((203011-1)/3) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 203011)^(((203011 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 203011 2 18 ((203011-1)/5) (by decide)]
      decide +kernel
    have h67 : ((2 : ℕ) : ZMod 203011)^(((203011 : ℕ)-1)/67) ≠ 1 := by
      rw [residue_spec 203011 2 18 ((203011-1)/67) (by decide)]
      decide +kernel
    have h101 : ((2 : ℕ) : ZMod 203011)^(((203011 : ℕ)-1)/101) ≠ 1 := by
      rw [residue_spec 203011 2 18 ((203011-1)/101) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_67, h67⟩, ⟨⟨prime_101, h101⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_189151 : Nat.Prime 189151 := by
  apply certificate 189151 3 [2, 3, 5, 5, 13, 97] (by decide)
  · rw [residue_spec 189151 3 18 (189151-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 189151)^(((189151 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 189151 3 18 ((189151-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 189151)^(((189151 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 189151 3 18 ((189151-1)/3) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 189151)^(((189151 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 189151 3 18 ((189151-1)/5) (by decide)]
      decide +kernel
    have h13 : ((3 : ℕ) : ZMod 189151)^(((189151 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 189151 3 18 ((189151-1)/13) (by decide)]
      decide +kernel
    have h97 : ((3 : ℕ) : ZMod 189151)^(((189151 : ℕ)-1)/97) ≠ 1 := by
      rw [residue_spec 189151 3 18 ((189151-1)/97) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_97, h97⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_15359893464401 : Nat.Prime 15359893464401 := by
  apply certificate 15359893464401 3 [2, 2, 2, 2, 5, 5, 203011, 189151] (by decide)
  · rw [residue_spec 15359893464401 3 44 (15359893464401-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 15359893464401)^(((15359893464401 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 15359893464401 3 44 ((15359893464401-1)/2) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 15359893464401)^(((15359893464401 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 15359893464401 3 44 ((15359893464401-1)/5) (by decide)]
      decide +kernel
    have h203011 : ((3 : ℕ) : ZMod 15359893464401)^(((15359893464401 : ℕ)-1)/203011) ≠ 1 := by
      rw [residue_spec 15359893464401 3 44 ((15359893464401-1)/203011) (by decide)]
      decide +kernel
    have h189151 : ((3 : ℕ) : ZMod 15359893464401)^(((15359893464401 : ℕ)-1)/189151) ≠ 1 := by
      rw [residue_spec 15359893464401 3 44 ((15359893464401-1)/189151) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_203011, h203011⟩, ⟨⟨prime_189151, h189151⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_439 : Nat.Prime 439 := by
  apply certificate 439 15 [2, 3, 73] (by decide)
  · rw [residue_spec 439 15 9 (439-1) (by decide)]
    decide +kernel
  · have h2 : ((15 : ℕ) : ZMod 439)^(((439 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 439 15 9 ((439-1)/2) (by decide)]
      decide +kernel
    have h3 : ((15 : ℕ) : ZMod 439)^(((439 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 439 15 9 ((439-1)/3) (by decide)]
      decide +kernel
    have h73 : ((15 : ℕ) : ZMod 439)^(((439 : ℕ)-1)/73) ≠ 1 := by
      rw [residue_spec 439 15 9 ((439-1)/73) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_73, h73⟩, trivial⟩⟩⟩

private theorem prime_2699 : Nat.Prime 2699 := by
  apply certificate 2699 2 [2, 19, 71] (by decide)
  · rw [residue_spec 2699 2 12 (2699-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 2699)^(((2699 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2699 2 12 ((2699-1)/2) (by decide)]
      decide +kernel
    have h19 : ((2 : ℕ) : ZMod 2699)^(((2699 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 2699 2 12 ((2699-1)/19) (by decide)]
      decide +kernel
    have h71 : ((2 : ℕ) : ZMod 2699)^(((2699 : ℕ)-1)/71) ≠ 1 := by
      rw [residue_spec 2699 2 12 ((2699-1)/71) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_71, h71⟩, trivial⟩⟩⟩

private theorem prime_661152439 : Nat.Prime 661152439 := by
  apply certificate 661152439 3 [2, 3, 3, 31, 439, 2699] (by decide)
  · rw [residue_spec 661152439 3 30 (661152439-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 661152439)^(((661152439 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 661152439 3 30 ((661152439-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 661152439)^(((661152439 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 661152439 3 30 ((661152439-1)/3) (by decide)]
      decide +kernel
    have h31 : ((3 : ℕ) : ZMod 661152439)^(((661152439 : ℕ)-1)/31) ≠ 1 := by
      rw [residue_spec 661152439 3 30 ((661152439-1)/31) (by decide)]
      decide +kernel
    have h439 : ((3 : ℕ) : ZMod 661152439)^(((661152439 : ℕ)-1)/439) ≠ 1 := by
      rw [residue_spec 661152439 3 30 ((661152439-1)/439) (by decide)]
      decide +kernel
    have h2699 : ((3 : ℕ) : ZMod 661152439)^(((661152439 : ℕ)-1)/2699) ≠ 1 := by
      rw [residue_spec 661152439 3 30 ((661152439-1)/2699) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_31, h31⟩, ⟨⟨prime_439, h439⟩, ⟨⟨prime_2699, h2699⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_14545353659 : Nat.Prime 14545353659 := by
  apply certificate 14545353659 2 [2, 11, 661152439] (by decide)
  · rw [residue_spec 14545353659 2 34 (14545353659-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 14545353659)^(((14545353659 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 14545353659 2 34 ((14545353659-1)/2) (by decide)]
      decide +kernel
    have h11 : ((2 : ℕ) : ZMod 14545353659)^(((14545353659 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 14545353659 2 34 ((14545353659-1)/11) (by decide)]
      decide +kernel
    have h661152439 : ((2 : ℕ) : ZMod 14545353659)^(((14545353659 : ℕ)-1)/661152439) ≠ 1 := by
      rw [residue_spec 14545353659 2 34 ((14545353659-1)/661152439) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_661152439, h661152439⟩, trivial⟩⟩⟩

private theorem prime_29090707319 : Nat.Prime 29090707319 := by
  apply certificate 29090707319 7 [2, 14545353659] (by decide)
  · rw [residue_spec 29090707319 7 35 (29090707319-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 29090707319)^(((29090707319 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 29090707319 7 35 ((29090707319-1)/2) (by decide)]
      decide +kernel
    have h14545353659 : ((7 : ℕ) : ZMod 29090707319)^(((29090707319 : ℕ)-1)/14545353659) ≠ 1 := by
      rw [residue_spec 29090707319 7 35 ((29090707319-1)/14545353659) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_14545353659, h14545353659⟩, trivial⟩⟩

private theorem prime_3839973366109 : Nat.Prime 3839973366109 := by
  apply certificate 3839973366109 6 [2, 2, 3, 11, 29090707319] (by decide)
  · rw [residue_spec 3839973366109 6 42 (3839973366109-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 3839973366109)^(((3839973366109 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3839973366109 6 42 ((3839973366109-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 3839973366109)^(((3839973366109 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 3839973366109 6 42 ((3839973366109-1)/3) (by decide)]
      decide +kernel
    have h11 : ((6 : ℕ) : ZMod 3839973366109)^(((3839973366109 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 3839973366109 6 42 ((3839973366109-1)/11) (by decide)]
      decide +kernel
    have h29090707319 : ((6 : ℕ) : ZMod 3839973366109)^(((3839973366109 : ℕ)-1)/29090707319) ≠ 1 := by
      rw [residue_spec 3839973366109 6 42 ((3839973366109-1)/29090707319) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_29090707319, h29090707319⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_15359893464437 : Nat.Prime 15359893464437 := by
  apply certificate 15359893464437 2 [2, 2, 3839973366109] (by decide)
  · rw [residue_spec 15359893464437 2 44 (15359893464437-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 15359893464437)^(((15359893464437 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 15359893464437 2 44 ((15359893464437-1)/2) (by decide)]
      decide +kernel
    have h3839973366109 : ((2 : ℕ) : ZMod 15359893464437)^(((15359893464437 : ℕ)-1)/3839973366109) ≠ 1 := by
      rw [residue_spec 15359893464437 2 44 ((15359893464437-1)/3839973366109) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3839973366109, h3839973366109⟩, trivial⟩⟩⟩

private theorem prime_761 : Nat.Prime 761 := by
  apply certificate 761 6 [2, 2, 2, 5, 19] (by decide)
  · rw [residue_spec 761 6 10 (761-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 761)^(((761 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 761 6 10 ((761-1)/2) (by decide)]
      decide +kernel
    have h5 : ((6 : ℕ) : ZMod 761)^(((761 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 761 6 10 ((761-1)/5) (by decide)]
      decide +kernel
    have h19 : ((6 : ℕ) : ZMod 761)^(((761 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 761 6 10 ((761-1)/19) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_19, h19⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_1523 : Nat.Prime 1523 := by
  apply certificate 1523 2 [2, 761] (by decide)
  · rw [residue_spec 1523 2 11 (1523-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 1523)^(((1523 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1523 2 11 ((1523-1)/2) (by decide)]
      decide +kernel
    have h761 : ((2 : ℕ) : ZMod 1523)^(((1523 : ℕ)-1)/761) ≠ 1 := by
      rw [residue_spec 1523 2 11 ((1523-1)/761) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_761, h761⟩, trivial⟩⟩

private theorem prime_2589101 : Nat.Prime 2589101 := by
  apply certificate 2589101 10 [2, 2, 5, 5, 17, 1523] (by decide)
  · rw [residue_spec 2589101 10 22 (2589101-1) (by decide)]
    decide +kernel
  · have h2 : ((10 : ℕ) : ZMod 2589101)^(((2589101 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2589101 10 22 ((2589101-1)/2) (by decide)]
      decide +kernel
    have h5 : ((10 : ℕ) : ZMod 2589101)^(((2589101 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 2589101 10 22 ((2589101-1)/5) (by decide)]
      decide +kernel
    have h17 : ((10 : ℕ) : ZMod 2589101)^(((2589101 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 2589101 10 22 ((2589101-1)/17) (by decide)]
      decide +kernel
    have h1523 : ((10 : ℕ) : ZMod 2589101)^(((2589101 : ℕ)-1)/1523) ≠ 1 := by
      rw [residue_spec 2589101 10 22 ((2589101-1)/1523) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_1523, h1523⟩, trivial⟩⟩⟩⟩⟩⟩

private theorem prime_15359893464521 : Nat.Prime 15359893464521 := by
  apply certificate 15359893464521 12 [2, 2, 2, 5, 11, 97, 139, 2589101] (by decide)
  · rw [residue_spec 15359893464521 12 44 (15359893464521-1) (by decide)]
    decide +kernel
  · have h2 : ((12 : ℕ) : ZMod 15359893464521)^(((15359893464521 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 15359893464521 12 44 ((15359893464521-1)/2) (by decide)]
      decide +kernel
    have h5 : ((12 : ℕ) : ZMod 15359893464521)^(((15359893464521 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 15359893464521 12 44 ((15359893464521-1)/5) (by decide)]
      decide +kernel
    have h11 : ((12 : ℕ) : ZMod 15359893464521)^(((15359893464521 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 15359893464521 12 44 ((15359893464521-1)/11) (by decide)]
      decide +kernel
    have h97 : ((12 : ℕ) : ZMod 15359893464521)^(((15359893464521 : ℕ)-1)/97) ≠ 1 := by
      rw [residue_spec 15359893464521 12 44 ((15359893464521-1)/97) (by decide)]
      decide +kernel
    have h139 : ((12 : ℕ) : ZMod 15359893464521)^(((15359893464521 : ℕ)-1)/139) ≠ 1 := by
      rw [residue_spec 15359893464521 12 44 ((15359893464521-1)/139) (by decide)]
      decide +kernel
    have h2589101 : ((12 : ℕ) : ZMod 15359893464521)^(((15359893464521 : ℕ)-1)/2589101) ≠ 1 := by
      rw [residue_spec 15359893464521 12 44 ((15359893464521-1)/2589101) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_97, h97⟩, ⟨⟨prime_139, h139⟩, ⟨⟨prime_2589101, h2589101⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_3797 : Nat.Prime 3797 := by
  apply certificate 3797 2 [2, 2, 13, 73] (by decide)
  · rw [residue_spec 3797 2 12 (3797-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 3797)^(((3797 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3797 2 12 ((3797-1)/2) (by decide)]
      decide +kernel
    have h13 : ((2 : ℕ) : ZMod 3797)^(((3797 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 3797 2 12 ((3797-1)/13) (by decide)]
      decide +kernel
    have h73 : ((2 : ℕ) : ZMod 3797)^(((3797 : ℕ)-1)/73) ≠ 1 := by
      rw [residue_spec 3797 2 12 ((3797-1)/73) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_73, h73⟩, trivial⟩⟩⟩⟩

private theorem prime_14479 : Nat.Prime 14479 := by
  apply certificate 14479 3 [2, 3, 19, 127] (by decide)
  · rw [residue_spec 14479 3 14 (14479-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 14479)^(((14479 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 14479 3 14 ((14479-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 14479)^(((14479 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 14479 3 14 ((14479-1)/3) (by decide)]
      decide +kernel
    have h19 : ((3 : ℕ) : ZMod 14479)^(((14479 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 14479 3 14 ((14479-1)/19) (by decide)]
      decide +kernel
    have h127 : ((3 : ℕ) : ZMod 14479)^(((14479 : ℕ)-1)/127) ≠ 1 := by
      rw [residue_spec 14479 3 14 ((14479-1)/127) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_127, h127⟩, trivial⟩⟩⟩⟩

private theorem prime_9469267 : Nat.Prime 9469267 := by
  apply certificate 9469267 3 [2, 3, 109, 14479] (by decide)
  · rw [residue_spec 9469267 3 24 (9469267-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 9469267)^(((9469267 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 9469267 3 24 ((9469267-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 9469267)^(((9469267 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 9469267 3 24 ((9469267-1)/3) (by decide)]
      decide +kernel
    have h109 : ((3 : ℕ) : ZMod 9469267)^(((9469267 : ℕ)-1)/109) ≠ 1 := by
      rw [residue_spec 9469267 3 24 ((9469267-1)/109) (by decide)]
      decide +kernel
    have h14479 : ((3 : ℕ) : ZMod 9469267)^(((9469267 : ℕ)-1)/14479) ≠ 1 := by
      rw [residue_spec 9469267 3 24 ((9469267-1)/14479) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_109, h109⟩, ⟨⟨prime_14479, h14479⟩, trivial⟩⟩⟩⟩

private theorem prime_19199866830667 : Nat.Prime 19199866830667 := by
  apply certificate 19199866830667 2 [2, 3, 89, 3797, 9469267] (by decide)
  · rw [residue_spec 19199866830667 2 45 (19199866830667-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 19199866830667)^(((19199866830667 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 19199866830667 2 45 ((19199866830667-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 19199866830667)^(((19199866830667 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 19199866830667 2 45 ((19199866830667-1)/3) (by decide)]
      decide +kernel
    have h89 : ((2 : ℕ) : ZMod 19199866830667)^(((19199866830667 : ℕ)-1)/89) ≠ 1 := by
      rw [residue_spec 19199866830667 2 45 ((19199866830667-1)/89) (by decide)]
      decide +kernel
    have h3797 : ((2 : ℕ) : ZMod 19199866830667)^(((19199866830667 : ℕ)-1)/3797) ≠ 1 := by
      rw [residue_spec 19199866830667 2 45 ((19199866830667-1)/3797) (by decide)]
      decide +kernel
    have h9469267 : ((2 : ℕ) : ZMod 19199866830667)^(((19199866830667 : ℕ)-1)/9469267) ≠ 1 := by
      rw [residue_spec 19199866830667 2 45 ((19199866830667-1)/9469267) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_89, h89⟩, ⟨⟨prime_3797, h3797⟩, ⟨⟨prime_9469267, h9469267⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_1201 : Nat.Prime 1201 := by
  apply certificate 1201 11 [2, 2, 2, 2, 3, 5, 5] (by decide)
  · rw [residue_spec 1201 11 11 (1201-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 1201)^(((1201 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1201 11 11 ((1201-1)/2) (by decide)]
      decide +kernel
    have h3 : ((11 : ℕ) : ZMod 1201)^(((1201 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1201 11 11 ((1201-1)/3) (by decide)]
      decide +kernel
    have h5 : ((11 : ℕ) : ZMod 1201)^(((1201 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 1201 11 11 ((1201-1)/5) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, trivial⟩⟩⟩⟩⟩⟩⟩

private theorem prime_11909 : Nat.Prime 11909 := by
  apply certificate 11909 2 [2, 2, 13, 229] (by decide)
  · rw [residue_spec 11909 2 14 (11909-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 11909)^(((11909 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 11909 2 14 ((11909-1)/2) (by decide)]
      decide +kernel
    have h13 : ((2 : ℕ) : ZMod 11909)^(((11909 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 11909 2 14 ((11909-1)/13) (by decide)]
      decide +kernel
    have h229 : ((2 : ℕ) : ZMod 11909)^(((11909 : ℕ)-1)/229) ≠ 1 := by
      rw [residue_spec 11909 2 14 ((11909-1)/229) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_229, h229⟩, trivial⟩⟩⟩⟩

private theorem prime_111682603 : Nat.Prime 111682603 := by
  apply certificate 111682603 2 [2, 3, 3, 521, 11909] (by decide)
  · rw [residue_spec 111682603 2 27 (111682603-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 111682603)^(((111682603 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 111682603 2 27 ((111682603-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 111682603)^(((111682603 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 111682603 2 27 ((111682603-1)/3) (by decide)]
      decide +kernel
    have h521 : ((2 : ℕ) : ZMod 111682603)^(((111682603 : ℕ)-1)/521) ≠ 1 := by
      rw [residue_spec 111682603 2 27 ((111682603-1)/521) (by decide)]
      decide +kernel
    have h11909 : ((2 : ℕ) : ZMod 111682603)^(((111682603 : ℕ)-1)/11909) ≠ 1 := by
      rw [residue_spec 111682603 2 27 ((111682603-1)/11909) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_521, h521⟩, ⟨⟨prime_11909, h11909⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_44799689271803 : Nat.Prime 44799689271803 := by
  apply certificate 44799689271803 2 [2, 167, 1201, 111682603] (by decide)
  · rw [residue_spec 44799689271803 2 46 (44799689271803-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 44799689271803)^(((44799689271803 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 44799689271803 2 46 ((44799689271803-1)/2) (by decide)]
      decide +kernel
    have h167 : ((2 : ℕ) : ZMod 44799689271803)^(((44799689271803 : ℕ)-1)/167) ≠ 1 := by
      rw [residue_spec 44799689271803 2 46 ((44799689271803-1)/167) (by decide)]
      decide +kernel
    have h1201 : ((2 : ℕ) : ZMod 44799689271803)^(((44799689271803 : ℕ)-1)/1201) ≠ 1 := by
      rw [residue_spec 44799689271803 2 46 ((44799689271803-1)/1201) (by decide)]
      decide +kernel
    have h111682603 : ((2 : ℕ) : ZMod 44799689271803)^(((44799689271803 : ℕ)-1)/111682603) ≠ 1 := by
      rw [residue_spec 44799689271803 2 46 ((44799689271803-1)/111682603) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_167, h167⟩, ⟨⟨prime_1201, h1201⟩, ⟨⟨prime_111682603, h111682603⟩, trivial⟩⟩⟩⟩

private theorem prime_2153 : Nat.Prime 2153 := by
  apply certificate 2153 3 [2, 2, 2, 269] (by decide)
  · rw [residue_spec 2153 3 12 (2153-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 2153)^(((2153 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2153 3 12 ((2153-1)/2) (by decide)]
      decide +kernel
    have h269 : ((3 : ℕ) : ZMod 2153)^(((2153 : ℕ)-1)/269) ≠ 1 := by
      rw [residue_spec 2153 3 12 ((2153-1)/269) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_269, h269⟩, trivial⟩⟩⟩⟩

private theorem prime_421 : Nat.Prime 421 := by
  apply certificate 421 2 [2, 2, 3, 5, 7] (by decide)
  · rw [residue_spec 421 2 9 (421-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 421)^(((421 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 421 2 9 ((421-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 421)^(((421 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 421 2 9 ((421-1)/3) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 421)^(((421 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 421 2 9 ((421-1)/5) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 421)^(((421 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 421 2 9 ((421-1)/7) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, trivial⟩⟩⟩⟩⟩

private theorem prime_5479 : Nat.Prime 5479 := by
  apply certificate 5479 3 [2, 3, 11, 83] (by decide)
  · rw [residue_spec 5479 3 13 (5479-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 5479)^(((5479 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 5479 3 13 ((5479-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 5479)^(((5479 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 5479 3 13 ((5479-1)/3) (by decide)]
      decide +kernel
    have h11 : ((3 : ℕ) : ZMod 5479)^(((5479 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 5479 3 13 ((5479-1)/11) (by decide)]
      decide +kernel
    have h83 : ((3 : ℕ) : ZMod 5479)^(((5479 : ℕ)-1)/83) ≠ 1 := by
      rw [residue_spec 5479 3 13 ((5479-1)/83) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_83, h83⟩, trivial⟩⟩⟩⟩

private theorem prime_1559 : Nat.Prime 1559 := by
  apply certificate 1559 19 [2, 19, 41] (by decide)
  · rw [residue_spec 1559 19 11 (1559-1) (by decide)]
    decide +kernel
  · have h2 : ((19 : ℕ) : ZMod 1559)^(((1559 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1559 19 11 ((1559-1)/2) (by decide)]
      decide +kernel
    have h19 : ((19 : ℕ) : ZMod 1559)^(((1559 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 1559 19 11 ((1559-1)/19) (by decide)]
      decide +kernel
    have h41 : ((19 : ℕ) : ZMod 1559)^(((1559 : ℕ)-1)/41) ≠ 1 := by
      rw [residue_spec 1559 19 11 ((1559-1)/41) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_41, h41⟩, trivial⟩⟩⟩

private theorem prime_3119 : Nat.Prime 3119 := by
  apply certificate 3119 7 [2, 1559] (by decide)
  · rw [residue_spec 3119 7 12 (3119-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 3119)^(((3119 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3119 7 12 ((3119-1)/2) (by decide)]
      decide +kernel
    have h1559 : ((7 : ℕ) : ZMod 3119)^(((3119 : ℕ)-1)/1559) ≠ 1 := by
      rw [residue_spec 3119 7 12 ((3119-1)/1559) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_1559, h1559⟩, trivial⟩⟩

private theorem prime_10353021461 : Nat.Prime 10353021461 := by
  apply certificate 10353021461 2 [2, 2, 5, 29, 59, 97, 3119] (by decide)
  · rw [residue_spec 10353021461 2 34 (10353021461-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 10353021461)^(((10353021461 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 10353021461 2 34 ((10353021461-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 10353021461)^(((10353021461 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 10353021461 2 34 ((10353021461-1)/5) (by decide)]
      decide +kernel
    have h29 : ((2 : ℕ) : ZMod 10353021461)^(((10353021461 : ℕ)-1)/29) ≠ 1 := by
      rw [residue_spec 10353021461 2 34 ((10353021461-1)/29) (by decide)]
      decide +kernel
    have h59 : ((2 : ℕ) : ZMod 10353021461)^(((10353021461 : ℕ)-1)/59) ≠ 1 := by
      rw [residue_spec 10353021461 2 34 ((10353021461-1)/59) (by decide)]
      decide +kernel
    have h97 : ((2 : ℕ) : ZMod 10353021461)^(((10353021461 : ℕ)-1)/97) ≠ 1 := by
      rw [residue_spec 10353021461 2 34 ((10353021461-1)/97) (by decide)]
      decide +kernel
    have h3119 : ((2 : ℕ) : ZMod 10353021461)^(((10353021461 : ℕ)-1)/3119) ≠ 1 := by
      rw [residue_spec 10353021461 2 34 ((10353021461-1)/3119) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_29, h29⟩, ⟨⟨prime_59, h59⟩, ⟨⟨prime_97, h97⟩, ⟨⟨prime_3119, h3119⟩, trivial⟩⟩⟩⟩⟩⟩⟩

private theorem prime_6017984312812617349 : Nat.Prime 6017984312812617349 := by
  apply certificate 6017984312812617349 2 [2, 2, 3, 3, 7, 421, 5479, 10353021461] (by decide)
  · rw [residue_spec 6017984312812617349 2 63 (6017984312812617349-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 6017984312812617349)^(((6017984312812617349 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 6017984312812617349 2 63 ((6017984312812617349-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 6017984312812617349)^(((6017984312812617349 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 6017984312812617349 2 63 ((6017984312812617349-1)/3) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 6017984312812617349)^(((6017984312812617349 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 6017984312812617349 2 63 ((6017984312812617349-1)/7) (by decide)]
      decide +kernel
    have h421 : ((2 : ℕ) : ZMod 6017984312812617349)^(((6017984312812617349 : ℕ)-1)/421) ≠ 1 := by
      rw [residue_spec 6017984312812617349 2 63 ((6017984312812617349-1)/421) (by decide)]
      decide +kernel
    have h5479 : ((2 : ℕ) : ZMod 6017984312812617349)^(((6017984312812617349 : ℕ)-1)/5479) ≠ 1 := by
      rw [residue_spec 6017984312812617349 2 63 ((6017984312812617349-1)/5479) (by decide)]
      decide +kernel
    have h10353021461 : ((2 : ℕ) : ZMod 6017984312812617349)^(((6017984312812617349 : ℕ)-1)/10353021461) ≠ 1 := by
      rw [residue_spec 6017984312812617349 2 63 ((6017984312812617349-1)/10353021461) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_421, h421⟩, ⟨⟨prime_5479, h5479⟩, ⟨⟨prime_10353021461, h10353021461⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

private theorem prime_4897640245233543627606067 : Nat.Prime 4897640245233543627606067 := by
  apply certificate 4897640245233543627606067 3 [2, 3, 3, 3, 7, 2153, 6017984312812617349] (by decide)
  · rw [residue_spec 4897640245233543627606067 3 83 (4897640245233543627606067-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 4897640245233543627606067)^(((4897640245233543627606067 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 4897640245233543627606067 3 83 ((4897640245233543627606067-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 4897640245233543627606067)^(((4897640245233543627606067 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 4897640245233543627606067 3 83 ((4897640245233543627606067-1)/3) (by decide)]
      decide +kernel
    have h7 : ((3 : ℕ) : ZMod 4897640245233543627606067)^(((4897640245233543627606067 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 4897640245233543627606067 3 83 ((4897640245233543627606067-1)/7) (by decide)]
      decide +kernel
    have h2153 : ((3 : ℕ) : ZMod 4897640245233543627606067)^(((4897640245233543627606067 : ℕ)-1)/2153) ≠ 1 := by
      rw [residue_spec 4897640245233543627606067 3 83 ((4897640245233543627606067-1)/2153) (by decide)]
      decide +kernel
    have h6017984312812617349 : ((3 : ℕ) : ZMod 4897640245233543627606067)^(((4897640245233543627606067 : ℕ)-1)/6017984312812617349) ≠ 1 := by
      rw [residue_spec 4897640245233543627606067 3 83 ((4897640245233543627606067-1)/6017984312812617349) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_2153, h2153⟩, ⟨⟨prime_6017984312812617349, h6017984312812617349⟩, trivial⟩⟩⟩⟩⟩⟩⟩

def n : ℕ := 1376236908910625759357304830

private theorem valuation {p : ℕ} (hp : p.Prime) :
    n.centralBinom.factorization p =
    ((Finset.Ico 1 (Nat.log p (n+n)+1)).filter (fun j => p^j ≤ n%p^j+n%p^j)).card := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
    Nat.factorization_choose hp (show n ≤ n+n by omega) (Nat.lt_succ_self _)]
  simp only [Nat.add_sub_cancel_left]

private theorem paid_2 : 2^32 ∣ n.centralBinom := by
  apply (prime_2.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_2]
  decide +kernel

private theorem paid_3 : 3^9 ∣ n.centralBinom := by
  apply (prime_3.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_3]
  decide +kernel

private theorem paid_5 : 5^5 ∣ n.centralBinom := by
  apply (prime_5.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_5]
  decide +kernel

private theorem paid_7 : 7^2 ∣ n.centralBinom := by
  apply (prime_7.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_7]
  decide +kernel

private theorem paid_11 : 11^3 ∣ n.centralBinom := by
  apply (prime_11.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_11]
  decide +kernel

private theorem paid_13 : 13^3 ∣ n.centralBinom := by
  apply (prime_13.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_13]
  decide +kernel

private theorem paid_17 : 17^2 ∣ n.centralBinom := by
  apply (prime_17.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_17]
  decide +kernel

private theorem paid_19 : 19^1 ∣ n.centralBinom := by
  apply (prime_19.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_19]
  decide +kernel

private theorem paid_23 : 23^2 ∣ n.centralBinom := by
  apply (prime_23.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_23]
  decide +kernel

private theorem paid_29 : 29^1 ∣ n.centralBinom := by
  apply (prime_29.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_29]
  decide +kernel

private theorem paid_31 : 31^2 ∣ n.centralBinom := by
  apply (prime_31.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_31]
  decide +kernel

private theorem paid_37 : 37^1 ∣ n.centralBinom := by
  apply (prime_37.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_37]
  decide +kernel

private theorem paid_47 : 47^1 ∣ n.centralBinom := by
  apply (prime_47.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_47]
  decide +kernel

private theorem paid_67 : 67^1 ∣ n.centralBinom := by
  apply (prime_67.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_67]
  decide +kernel

private theorem paid_71 : 71^1 ∣ n.centralBinom := by
  apply (prime_71.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_71]
  decide +kernel

private theorem paid_73 : 73^1 ∣ n.centralBinom := by
  apply (prime_73.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_73]
  decide +kernel

private theorem paid_83 : 83^1 ∣ n.centralBinom := by
  apply (prime_83.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_83]
  decide +kernel

private theorem paid_101 : 101^1 ∣ n.centralBinom := by
  apply (prime_101.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_101]
  decide +kernel

private theorem paid_151 : 151^1 ∣ n.centralBinom := by
  apply (prime_151.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_151]
  decide +kernel

private theorem paid_229 : 229^1 ∣ n.centralBinom := by
  apply (prime_229.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_229]
  decide +kernel

private theorem paid_257 : 257^1 ∣ n.centralBinom := by
  apply (prime_257.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_257]
  decide +kernel

private theorem paid_263 : 263^1 ∣ n.centralBinom := by
  apply (prime_263.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_263]
  decide +kernel

private theorem paid_269 : 269^1 ∣ n.centralBinom := by
  apply (prime_269.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_269]
  decide +kernel

private theorem paid_277 : 277^1 ∣ n.centralBinom := by
  apply (prime_277.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_277]
  decide +kernel

private theorem paid_461 : 461^1 ∣ n.centralBinom := by
  apply (prime_461.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_461]
  decide +kernel

private theorem paid_499 : 499^1 ∣ n.centralBinom := by
  apply (prime_499.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_499]
  decide +kernel

private theorem paid_509 : 509^1 ∣ n.centralBinom := by
  apply (prime_509.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_509]
  decide +kernel

private theorem paid_521 : 521^1 ∣ n.centralBinom := by
  apply (prime_521.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_521]
  decide +kernel

private theorem paid_619 : 619^1 ∣ n.centralBinom := by
  apply (prime_619.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_619]
  decide +kernel

private theorem paid_1429 : 1429^1 ∣ n.centralBinom := by
  apply (prime_1429.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_1429]
  decide +kernel

private theorem paid_1567 : 1567^1 ∣ n.centralBinom := by
  apply (prime_1567.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_1567]
  decide +kernel

private theorem paid_2297 : 2297^1 ∣ n.centralBinom := by
  apply (prime_2297.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_2297]
  decide +kernel

private theorem paid_2927 : 2927^1 ∣ n.centralBinom := by
  apply (prime_2927.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_2927]
  decide +kernel

private theorem paid_4111 : 4111^1 ∣ n.centralBinom := by
  apply (prime_4111.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_4111]
  decide +kernel

private theorem paid_5701 : 5701^1 ∣ n.centralBinom := by
  apply (prime_5701.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_5701]
  decide +kernel

private theorem paid_6551 : 6551^1 ∣ n.centralBinom := by
  apply (prime_6551.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_6551]
  decide +kernel

private theorem paid_7129 : 7129^1 ∣ n.centralBinom := by
  apply (prime_7129.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_7129]
  decide +kernel

private theorem paid_10691 : 10691^1 ∣ n.centralBinom := by
  apply (prime_10691.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_10691]
  decide +kernel

private theorem paid_10753 : 10753^1 ∣ n.centralBinom := by
  apply (prime_10753.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_10753]
  decide +kernel

private theorem paid_15233 : 15233^1 ∣ n.centralBinom := by
  apply (prime_15233.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_15233]
  decide +kernel

private theorem paid_29129 : 29129^1 ∣ n.centralBinom := by
  apply (prime_29129.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_29129]
  decide +kernel

private theorem paid_31627 : 31627^1 ∣ n.centralBinom := by
  apply (prime_31627.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_31627]
  decide +kernel

private theorem paid_55579 : 55579^1 ∣ n.centralBinom := by
  apply (prime_55579.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_55579]
  decide +kernel

private theorem paid_56569 : 56569^1 ∣ n.centralBinom := by
  apply (prime_56569.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_56569]
  decide +kernel

private theorem paid_127507 : 127507^1 ∣ n.centralBinom := by
  apply (prime_127507.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_127507]
  decide +kernel

private theorem paid_162499 : 162499^1 ∣ n.centralBinom := by
  apply (prime_162499.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_162499]
  decide +kernel

private theorem paid_187219 : 187219^1 ∣ n.centralBinom := by
  apply (prime_187219.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_187219]
  decide +kernel

private theorem paid_328891 : 328891^1 ∣ n.centralBinom := by
  apply (prime_328891.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_328891]
  decide +kernel

private theorem paid_417371 : 417371^1 ∣ n.centralBinom := by
  apply (prime_417371.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_417371]
  decide +kernel

private theorem paid_623881 : 623881^1 ∣ n.centralBinom := by
  apply (prime_623881.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_623881]
  decide +kernel

private theorem paid_752183 : 752183^1 ∣ n.centralBinom := by
  apply (prime_752183.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_752183]
  decide +kernel

private theorem paid_866093 : 866093^1 ∣ n.centralBinom := by
  apply (prime_866093.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_866093]
  decide +kernel

private theorem paid_3006763 : 3006763^1 ∣ n.centralBinom := by
  apply (prime_3006763.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_3006763]
  decide +kernel

private theorem paid_6182287 : 6182287^1 ∣ n.centralBinom := by
  apply (prime_6182287.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_6182287]
  decide +kernel

private theorem paid_7086067 : 7086067^1 ∣ n.centralBinom := by
  apply (prime_7086067.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_7086067]
  decide +kernel

private theorem paid_7360307 : 7360307^1 ∣ n.centralBinom := by
  apply (prime_7360307.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_7360307]
  decide +kernel

private theorem paid_13673731 : 13673731^1 ∣ n.centralBinom := by
  apply (prime_13673731.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_13673731]
  decide +kernel

private theorem paid_36992983 : 36992983^1 ∣ n.centralBinom := by
  apply (prime_36992983.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_36992983]
  decide +kernel

private theorem paid_59020891 : 59020891^1 ∣ n.centralBinom := by
  apply (prime_59020891.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_59020891]
  decide +kernel

private theorem paid_94523003 : 94523003^1 ∣ n.centralBinom := by
  apply (prime_94523003.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_94523003]
  decide +kernel

private theorem paid_116864893 : 116864893^1 ∣ n.centralBinom := by
  apply (prime_116864893.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_116864893]
  decide +kernel

private theorem paid_384493883 : 384493883^1 ∣ n.centralBinom := by
  apply (prime_384493883.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_384493883]
  decide +kernel

private theorem paid_641787217 : 641787217^1 ∣ n.centralBinom := by
  apply (prime_641787217.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_641787217]
  decide +kernel

private theorem paid_6035321597 : 6035321597^1 ∣ n.centralBinom := by
  apply (prime_6035321597.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_6035321597]
  decide +kernel

private theorem paid_10108233139 : 10108233139^1 ∣ n.centralBinom := by
  apply (prime_10108233139.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_10108233139]
  decide +kernel

private theorem paid_26712858199 : 26712858199^1 ∣ n.centralBinom := by
  apply (prime_26712858199.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_26712858199]
  decide +kernel

private theorem paid_42993943639 : 42993943639^1 ∣ n.centralBinom := by
  apply (prime_42993943639.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_42993943639]
  decide +kernel

private theorem paid_45043675849 : 45043675849^1 ∣ n.centralBinom := by
  apply (prime_45043675849.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_45043675849]
  decide +kernel

private theorem paid_58105952363 : 58105952363^1 ∣ n.centralBinom := by
  apply (prime_58105952363.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_58105952363]
  decide +kernel

private theorem paid_229252141259 : 229252141259^1 ∣ n.centralBinom := by
  apply (prime_229252141259.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_229252141259]
  decide +kernel

private theorem paid_315490769519 : 315490769519^1 ∣ n.centralBinom := by
  apply (prime_315490769519.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_315490769519]
  decide +kernel

private theorem paid_529651498777 : 529651498777^1 ∣ n.centralBinom := by
  apply (prime_529651498777.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_529651498777]
  decide +kernel

private theorem paid_574354990661 : 574354990661^1 ∣ n.centralBinom := by
  apply (prime_574354990661.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_574354990661]
  decide +kernel

private theorem paid_1947812577041 : 1947812577041^1 ∣ n.centralBinom := by
  apply (prime_1947812577041.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_1947812577041]
  decide +kernel

private theorem paid_3446129944001 : 3446129944001^1 ∣ n.centralBinom := by
  apply (prime_3446129944001.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_3446129944001]
  decide +kernel

private theorem paid_3560240207011 : 3560240207011^1 ∣ n.centralBinom := by
  apply (prime_3560240207011.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_3560240207011]
  decide +kernel

private theorem paid_7167950283449 : 7167950283449^1 ∣ n.centralBinom := by
  apply (prime_7167950283449.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_7167950283449]
  decide +kernel

private theorem paid_15359893464401 : 15359893464401^1 ∣ n.centralBinom := by
  apply (prime_15359893464401.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_15359893464401]
  decide +kernel

private theorem paid_15359893464437 : 15359893464437^1 ∣ n.centralBinom := by
  apply (prime_15359893464437.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_15359893464437]
  decide +kernel

private theorem paid_15359893464521 : 15359893464521^1 ∣ n.centralBinom := by
  apply (prime_15359893464521.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_15359893464521]
  decide +kernel

private theorem paid_19199866830667 : 19199866830667^1 ∣ n.centralBinom := by
  apply (prime_19199866830667.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_19199866830667]
  decide +kernel

private theorem paid_44799689271803 : 44799689271803^1 ∣ n.centralBinom := by
  apply (prime_44799689271803.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [valuation prime_44799689271803]
  decide +kernel

private theorem joint_2_3 : 84537841287168 ∣ n.centralBinom := by
  exact (show Nat.Coprime 4294967296 19683 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_2 paid_3

private theorem joint_7_11 : 65219 ∣ n.centralBinom := by
  exact (show Nat.Coprime 49 1331 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_7 paid_11

private theorem joint_5_11 : 203809375 ∣ n.centralBinom := by
  exact (show Nat.Coprime 3125 65219 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_5 joint_7_11

private theorem joint_2_11 : 17229604596586905600000 ∣ n.centralBinom := by
  exact (show Nat.Coprime 84537841287168 203809375 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_2_3 joint_5_11

private theorem joint_13_17 : 634933 ∣ n.centralBinom := by
  exact (show Nat.Coprime 2197 289 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_13 paid_17

private theorem joint_23_29 : 15341 ∣ n.centralBinom := by
  exact (show Nat.Coprime 529 29 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_23 paid_29

private theorem joint_19_29 : 291479 ∣ n.centralBinom := by
  exact (show Nat.Coprime 19 15341 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_19 joint_23_29

private theorem joint_13_29 : 185069635907 ∣ n.centralBinom := by
  exact (show Nat.Coprime 634933 291479 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_13_17 joint_19_29

private theorem joint_2_29 : 3188676649511912234275779379200000 ∣ n.centralBinom := by
  exact (show Nat.Coprime 17229604596586905600000 185069635907 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_2_11 joint_13_29

private theorem joint_31_37 : 35557 ∣ n.centralBinom := by
  exact (show Nat.Coprime 961 37 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_31 paid_37

private theorem joint_67_71 : 4757 ∣ n.centralBinom := by
  exact (show Nat.Coprime 67 71 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_67 paid_71

private theorem joint_47_71 : 223579 ∣ n.centralBinom := by
  exact (show Nat.Coprime 47 4757 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_47 joint_67_71

private theorem joint_31_71 : 7949798503 ∣ n.centralBinom := by
  exact (show Nat.Coprime 35557 223579 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_31_37 joint_47_71

private theorem joint_73_83 : 6059 ∣ n.centralBinom := by
  exact (show Nat.Coprime 73 83 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_73 paid_83

private theorem joint_151_229 : 34579 ∣ n.centralBinom := by
  exact (show Nat.Coprime 151 229 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_151 paid_229

private theorem joint_101_229 : 3492479 ∣ n.centralBinom := by
  exact (show Nat.Coprime 101 34579 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_101 joint_151_229

private theorem joint_73_229 : 21160930261 ∣ n.centralBinom := by
  exact (show Nat.Coprime 6059 3492479 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_73_83 joint_101_229

private theorem joint_31_229 : 168225131710985199283 ∣ n.centralBinom := by
  exact (show Nat.Coprime 7949798503 21160930261 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_31_71 joint_73_229

private theorem joint_2_229 : 536415549347884424773821340761989460300654025113600000 ∣ n.centralBinom := by
  exact (show Nat.Coprime 3188676649511912234275779379200000 168225131710985199283 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_2_29 joint_31_229

private theorem joint_257_263 : 67591 ∣ n.centralBinom := by
  exact (show Nat.Coprime 257 263 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_257 paid_263

private theorem joint_277_461 : 127697 ∣ n.centralBinom := by
  exact (show Nat.Coprime 277 461 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_277 paid_461

private theorem joint_269_461 : 34350493 ∣ n.centralBinom := by
  exact (show Nat.Coprime 269 127697 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_269 joint_277_461

private theorem joint_257_461 : 2321784172363 ∣ n.centralBinom := by
  exact (show Nat.Coprime 67591 34350493 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_257_263 joint_269_461

private theorem joint_499_509 : 253991 ∣ n.centralBinom := by
  exact (show Nat.Coprime 499 509 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_499 paid_509

private theorem joint_619_1429 : 884551 ∣ n.centralBinom := by
  exact (show Nat.Coprime 619 1429 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_619 paid_1429

private theorem joint_521_1429 : 460851071 ∣ n.centralBinom := by
  exact (show Nat.Coprime 521 884551 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_521 joint_619_1429

private theorem joint_499_1429 : 117052024374361 ∣ n.centralBinom := by
  exact (show Nat.Coprime 253991 460851071 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_499_509 joint_521_1429

private theorem joint_257_1429 : 271769537535439457261985043 ∣ n.centralBinom := by
  exact (show Nat.Coprime 2321784172363 117052024374361 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_257_461 joint_499_1429

private theorem joint_1567_2297 : 3599399 ∣ n.centralBinom := by
  exact (show Nat.Coprime 1567 2297 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_1567 paid_2297

private theorem joint_4111_5701 : 23436811 ∣ n.centralBinom := by
  exact (show Nat.Coprime 4111 5701 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_4111 paid_5701

private theorem joint_2927_5701 : 68599545797 ∣ n.centralBinom := by
  exact (show Nat.Coprime 2927 23436811 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_2927 joint_4111_5701

private theorem joint_1567_5701 : 246917136542176003 ∣ n.centralBinom := by
  exact (show Nat.Coprime 3599399 68599545797 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_1567_2297 joint_2927_5701

private theorem joint_7129_10691 : 76216139 ∣ n.centralBinom := by
  exact (show Nat.Coprime 7129 10691 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_7129 paid_10691

private theorem joint_6551_10691 : 499291926589 ∣ n.centralBinom := by
  exact (show Nat.Coprime 6551 76216139 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_6551 joint_7129_10691

private theorem joint_15233_29129 : 443722057 ∣ n.centralBinom := by
  exact (show Nat.Coprime 15233 29129 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_15233 paid_29129

private theorem joint_10753_29129 : 4771343278921 ∣ n.centralBinom := by
  exact (show Nat.Coprime 10753 443722057 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_10753 joint_15233_29129

private theorem joint_6551_29129 : 2382293178149942483130469 ∣ n.centralBinom := by
  exact (show Nat.Coprime 499291926589 4771343278921 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_6551_10691 joint_10753_29129

private theorem joint_1567_29129 : 588229009952743769802806470000356609935407 ∣ n.centralBinom := by
  exact (show Nat.Coprime 246917136542176003 2382293178149942483130469 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_1567_5701 joint_6551_29129

private theorem joint_257_29129 : 159862725999786588033795217882266003589883247890455765623260830117501 ∣ n.centralBinom := by
  exact (show Nat.Coprime 271769537535439457261985043 588229009952743769802806470000356609935407 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_257_1429 joint_1567_29129

private theorem joint_2_29129 : 85752851987425848980195862625973887159737896892539900762648810139654366450038112202765086631172100713930328892873113600000 ∣ n.centralBinom := by
  exact (show Nat.Coprime 536415549347884424773821340761989460300654025113600000 159862725999786588033795217882266003589883247890455765623260830117501 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_2_229 joint_257_29129

private theorem joint_31627_55579 : 1757797033 ∣ n.centralBinom := by
  exact (show Nat.Coprime 31627 55579 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_31627 paid_55579

private theorem joint_127507_162499 : 20719759993 ∣ n.centralBinom := by
  exact (show Nat.Coprime 127507 162499 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_127507 paid_162499

private theorem joint_56569_162499 : 1172096103044017 ∣ n.centralBinom := by
  exact (show Nat.Coprime 56569 20719759993 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_56569 joint_127507_162499

private theorem joint_31627_162499 : 2060307052321635351001561 ∣ n.centralBinom := by
  exact (show Nat.Coprime 1757797033 1172096103044017 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_31627_55579 joint_56569_162499

private theorem joint_187219_328891 : 61574644129 ∣ n.centralBinom := by
  exact (show Nat.Coprime 187219 328891 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_187219 paid_328891

private theorem joint_623881_752183 : 469272682223 ∣ n.centralBinom := by
  exact (show Nat.Coprime 623881 752183 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_623881 paid_752183

private theorem joint_417371_752183 : 195860808652095733 ∣ n.centralBinom := by
  exact (show Nat.Coprime 417371 469272682223 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_417371 joint_623881_752183

private theorem joint_187219_752183 : 12060059591570958929514401557 ∣ n.centralBinom := by
  exact (show Nat.Coprime 61574644129 195860808652095733 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_187219_328891 joint_417371_752183

private theorem joint_31627_752183 : 24847425827932827940715560233170271035229613487830477 ∣ n.centralBinom := by
  exact (show Nat.Coprime 2060307052321635351001561 12060059591570958929514401557 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_31627_162499 joint_187219_752183

private theorem joint_866093_3006763 : 2604136386959 ∣ n.centralBinom := by
  exact (show Nat.Coprime 866093 3006763 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_866093 paid_3006763

private theorem joint_7086067_7360307 : 52155628542569 ∣ n.centralBinom := by
  exact (show Nat.Coprime 7086067 7360307 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_7086067 paid_7360307

private theorem joint_6182287_7360307 : 322441064315553275303 ∣ n.centralBinom := by
  exact (show Nat.Coprime 6182287 52155628542569 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_6182287 joint_7086067_7360307

private theorem joint_866093_7360307 : 839680508233919450616633065973577 ∣ n.centralBinom := by
  exact (show Nat.Coprime 2604136386959 322441064315553275303 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_866093_3006763 joint_6182287_7360307

private theorem joint_13673731_36992983 : 505832098429573 ∣ n.centralBinom := by
  exact (show Nat.Coprime 13673731 36992983 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_13673731 paid_36992983

private theorem joint_94523003_116864893 : 11046420631633679 ∣ n.centralBinom := by
  exact (show Nat.Coprime 94523003 116864893 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_94523003 paid_116864893

private theorem joint_59020891_116864893 : 651969588039802520187989 ∣ n.centralBinom := by
  exact (show Nat.Coprime 59020891 11046420631633679 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_59020891 joint_94523003_116864893

private theorem joint_13673731_116864893 : 329787144830437548135399918275636998697 ∣ n.centralBinom := by
  exact (show Nat.Coprime 505832098429573 651969588039802520187989 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_13673731_36992983 joint_59020891_116864893

private theorem joint_866093_116864893 : 276915837380235002019771008915491423202973836618926760218971958585429169 ∣ n.centralBinom := by
  exact (show Nat.Coprime 839680508233919450616633065973577 329787144830437548135399918275636998697 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_866093_7360307 joint_13673731_116864893

private theorem joint_31627_116864893 : 6880645729885298038850384906366969492751149396944217982594343638947608657897345336554895255124222011537211069135753762983613 ∣ n.centralBinom := by
  exact (show Nat.Coprime 24847425827932827940715560233170271035229613487830477 276915837380235002019771008915491423202973836618926760218971958585429169 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_31627_752183 joint_866093_116864893

private theorem joint_384493883_641787217 : 246763259124093611 ∣ n.centralBinom := by
  exact (show Nat.Coprime 384493883 641787217 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_384493883 paid_641787217

private theorem joint_10108233139_26712858199 : 270019798484539656661 ∣ n.centralBinom := by
  exact (show Nat.Coprime 10108233139 26712858199 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_10108233139 paid_26712858199

private theorem joint_6035321597_26712858199 : 1629656321411330060449098207617 ∣ n.centralBinom := by
  exact (show Nat.Coprime 6035321597 270019798484539656661 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_6035321597 joint_10108233139_26712858199

private theorem joint_384493883_26712858199 : 402139305123641222853995040836606422079821234987 ∣ n.centralBinom := by
  exact (show Nat.Coprime 246763259124093611 1629656321411330060449098207617 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_384493883_641787217 joint_6035321597_26712858199

private theorem joint_42993943639_45043675849 : 1936605260745291474511 ∣ n.centralBinom := by
  exact (show Nat.Coprime 42993943639 45043675849 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_42993943639 paid_45043675849

private theorem joint_229252141259_315490769519 : 72326934459680399484421 ∣ n.centralBinom := by
  exact (show Nat.Coprime 229252141259 315490769519 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_229252141259 paid_315490769519

private theorem joint_58105952363_315490769519 : 4202625408276012436646576386636823 ∣ n.centralBinom := by
  exact (show Nat.Coprime 58105952363 72326934459680399484421 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_58105952363 joint_229252141259_315490769519

private theorem joint_42993943639_315490769519 : 8138826474609154103986599282732366018865532249918518553 ∣ n.centralBinom := by
  exact (show Nat.Coprime 1936605260745291474511 4202625408276012436646576386636823 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_42993943639_45043675849 joint_58105952363_315490769519

private theorem joint_384493883_315490769519 : 3272942023021219835932213998220608419025044718813165886759172561196510288562278043041520247021932213811 ∣ n.centralBinom := by
  exact (show Nat.Coprime 402139305123641222853995040836606422079821234987 8138826474609154103986599282732366018865532249918518553 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_384493883_26712858199 joint_42993943639_315490769519

private theorem joint_529651498777_574354990661 : 304207981633648487921597 ∣ n.centralBinom := by
  exact (show Nat.Coprime 529651498777 574354990661 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_529651498777 paid_574354990661

private theorem joint_3446129944001_3560240207011 : 12269050385216926077591011 ∣ n.centralBinom := by
  exact (show Nat.Coprime 3446129944001 3560240207011 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_3446129944001 paid_3560240207011

private theorem joint_1947812577041_3560240207011 : 23897810648675254553004943057126578451 ∣ n.centralBinom := by
  exact (show Nat.Coprime 1947812577041 12269050385216926077591011 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_1947812577041 joint_3446129944001_3560240207011

private theorem joint_529651498777_3560240207011 : 7269904742896611094400405412667056133971924940581636957706247 ∣ n.centralBinom := by
  exact (show Nat.Coprime 304207981633648487921597 23897810648675254553004943057126578451 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_529651498777_574354990661 joint_1947812577041_3560240207011

private theorem joint_15359893464401_15359893464437 : 235926327238301510019007237 ∣ n.centralBinom := by
  exact (show Nat.Coprime 15359893464401 15359893464437 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_15359893464401 paid_15359893464437

private theorem joint_7167950283449_15359893464437 : 1691108184200864838110067637831732320413 ∣ n.centralBinom := by
  exact (show Nat.Coprime 7167950283449 235926327238301510019007237 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_7167950283449 joint_15359893464401_15359893464437

private theorem joint_19199866830667_44799689271803 : 860148068073878666738782601 ∣ n.centralBinom := by
  exact (show Nat.Coprime 19199866830667 44799689271803 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_19199866830667 paid_44799689271803

private theorem joint_15359893464521_44799689271803 : 13211782689328333145836551853787725599121 ∣ n.centralBinom := by
  exact (show Nat.Coprime 15359893464521 860148068073878666738782601 by decide +kernel).mul_dvd_of_dvd_of_dvd paid_15359893464521 joint_19199866830667_44799689271803

private theorem joint_7167950283449_44799689271803 : 22342553833806456237039988044589824941507863165706412267079319462771629963156973 ∣ n.centralBinom := by
  exact (show Nat.Coprime 1691108184200864838110067637831732320413 13211782689328333145836551853787725599121 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_7167950283449_15359893464437 joint_15359893464521_44799689271803

private theorem joint_529651498777_44799689271803 : 162428238084812417752501665527803614010915001529477083530036845394839461170264253188373887876711255307765590761354285963931339235640883710331 ∣ n.centralBinom := by
  exact (show Nat.Coprime 7269904742896611094400405412667056133971924940581636957706247 22342553833806456237039988044589824941507863165706412267079319462771629963156973 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_529651498777_3560240207011 joint_7167950283449_44799689271803

private theorem joint_384493883_44799689271803 : 531618206153078300697312227243069963209340246854081726677814562773989759887903498135088086512179503978406969100780290687123333745081649311688671798093883036913944941736065991582304514693080563256810914945736100550272623423868744904966481581441 ∣ n.centralBinom := by
  exact (show Nat.Coprime 3272942023021219835932213998220608419025044718813165886759172561196510288562278043041520247021932213811 162428238084812417752501665527803614010915001529477083530036845394839461170264253188373887876711255307765590761354285963931339235640883710331 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_384493883_315490769519 joint_529651498777_44799689271803

private theorem joint_31627_44799689271803 : 3657876540096460285220018943889673109654628795966620545542756498052064538178134054833202944569753552909000473803027001283663137215774468472883188030897382959648030189956133596053441472347227859006723091519483946507295357072303738841436848767328934633911599679132432440772302757550659163151878811386714351230743250473693227304517584136216936275070311222120978807926333 ∣ n.centralBinom := by
  exact (show Nat.Coprime 6880645729885298038850384906366969492751149396944217982594343638947608657897345336554895255124222011537211069135753762983613 531618206153078300697312227243069963209340246854081726677814562773989759887903498135088086512179503978406969100780290687123333745081649311688671798093883036913944941736065991582304514693080563256810914945736100550272623423868744904966481581441 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_31627_116864893 joint_384493883_44799689271803

private theorem joint_2_44799689271803 : 313673345531169132535378536243410219831841366994494480842740521989575177086230131774956901699845746907259105787030341324079464443615065922007855102244201827675449734665606362369161886709704313436684605164533789931383285926798478269410921523035580420180527555699826537405649661572404871352876815621947473988546719309644615589788174683255480069832366363945020484974317016189539346711964401753343702820315362365347491021527528667678262187591578186348971509724340749375462640025305140428800000 ∣ n.centralBinom := by
  exact (show Nat.Coprime 85752851987425848980195862625973887159737896892539900762648810139654366450038112202765086631172100713930328892873113600000 3657876540096460285220018943889673109654628795966620545542756498052064538178134054833202944569753552909000473803027001283663137215774468472883188030897382959648030189956133596053441472347227859006723091519483946507295357072303738841436848767328934633911599679132432440772302757550659163151878811386714351230743250473693227304517584136216936275070311222120978807926333 by decide +kernel).mul_dvd_of_dvd_of_dvd joint_2_29129 joint_31627_44799689271803

def offsets : List ℕ :=
  [0,1] ++ (List.range 16).map (fun j => 840*j^2+82*j+2)

theorem eighteen_offsets : (offsets.map (fun a => n-a)).prod ∣ n.centralBinom := by
  rw [show (offsets.map (fun a => n-a)).prod = 313673345531169132535378536243410219831841366994494480842740521989575177086230131774956901699845746907259105787030341324079464443615065922007855102244201827675449734665606362369161886709704313436684605164533789931383285926798478269410921523035580420180527555699826537405649661572404871352876815621947473988546719309644615589788174683255480069832366363945020484974317016189539346711964401753343702820315362365347491021527528667678262187591578186348971509724340749375462640025305140428800000 by decide +kernel]
  exact joint_2_44799689271803

theorem fourth_fails : ¬(n-3) ∣ n.centralBinom := by
  intro hd
  have bad : 4897640245233543627606067 ∣ n.centralBinom :=
    (show 4897640245233543627606067 ∣ n-3 by decide +kernel).trans hd
  have one : 1 ≤ n.centralBinom.factorization 4897640245233543627606067 :=
    (prime_4897640245233543627606067.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mp (by simpa using bad)
  rw [valuation prime_4897640245233543627606067] at one
  exact (by decide +kernel : ¬(1 ≤ ((Finset.Ico 1 (Nat.log 4897640245233543627606067 (n+n)+1)).filter
    (fun j => 4897640245233543627606067^j ≤ n%4897640245233543627606067^j+n%4897640245233543627606067^j)).card)) one

#print axioms eighteen_offsets

#print axioms fourth_fails

end Erdos396AnchoredWitness
