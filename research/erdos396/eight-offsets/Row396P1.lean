import Row396P0

namespace Erdos396EightOffsets

theorem prime_239 : Nat.Prime 239 := by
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

theorem prime_397 : Nat.Prime 397 := by
  apply certificate 397 5 [2, 2, 3, 3, 11] (by decide)
  · rw [residue_spec 397 5 9 (397-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 397)^(((397 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 397 5 9 ((397-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 397)^(((397 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 397 5 9 ((397-1)/3) (by decide)]
      decide +kernel
    have h11 : ((5 : ℕ) : ZMod 397)^(((397 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 397 5 9 ((397-1)/11) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_11, h11⟩, trivial⟩⟩⟩⟩⟩

theorem prime_2846491 : Nat.Prime 2846491 := by
  apply certificate 2846491 2 [2, 3, 5, 239, 397] (by decide)
  · rw [residue_spec 2846491 2 22 (2846491-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 2846491)^(((2846491 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2846491 2 22 ((2846491-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 2846491)^(((2846491 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 2846491 2 22 ((2846491-1)/3) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 2846491)^(((2846491 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 2846491 2 22 ((2846491-1)/5) (by decide)]
      decide +kernel
    have h239 : ((2 : ℕ) : ZMod 2846491)^(((2846491 : ℕ)-1)/239) ≠ 1 := by
      rw [residue_spec 2846491 2 22 ((2846491-1)/239) (by decide)]
      decide +kernel
    have h397 : ((2 : ℕ) : ZMod 2846491)^(((2846491 : ℕ)-1)/397) ≠ 1 := by
      rw [residue_spec 2846491 2 22 ((2846491-1)/397) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_239, h239⟩, ⟨⟨prime_397, h397⟩, trivial⟩⟩⟩⟩⟩

theorem prime_43 : Nat.Prime 43 := by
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

theorem prime_5849 : Nat.Prime 5849 := by
  apply certificate 5849 3 [2, 2, 2, 17, 43] (by decide)
  · rw [residue_spec 5849 3 13 (5849-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 5849)^(((5849 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 5849 3 13 ((5849-1)/2) (by decide)]
      decide +kernel
    have h17 : ((3 : ℕ) : ZMod 5849)^(((5849 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 5849 3 13 ((5849-1)/17) (by decide)]
      decide +kernel
    have h43 : ((3 : ℕ) : ZMod 5849)^(((5849 : ℕ)-1)/43) ≠ 1 := by
      rw [residue_spec 5849 3 13 ((5849-1)/43) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_43, h43⟩, trivial⟩⟩⟩⟩⟩

theorem prime_608297 : Nat.Prime 608297 := by
  apply certificate 608297 5 [2, 2, 2, 13, 5849] (by decide)
  · rw [residue_spec 608297 5 20 (608297-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 608297)^(((608297 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 608297 5 20 ((608297-1)/2) (by decide)]
      decide +kernel
    have h13 : ((5 : ℕ) : ZMod 608297)^(((608297 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 608297 5 20 ((608297-1)/13) (by decide)]
      decide +kernel
    have h5849 : ((5 : ℕ) : ZMod 608297)^(((608297 : ℕ)-1)/5849) ≠ 1 := by
      rw [residue_spec 608297 5 20 ((608297-1)/5849) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_5849, h5849⟩, trivial⟩⟩⟩⟩⟩

theorem prime_26765069 : Nat.Prime 26765069 := by
  apply certificate 26765069 2 [2, 2, 11, 608297] (by decide)
  · rw [residue_spec 26765069 2 25 (26765069-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 26765069)^(((26765069 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 26765069 2 25 ((26765069-1)/2) (by decide)]
      decide +kernel
    have h11 : ((2 : ℕ) : ZMod 26765069)^(((26765069 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 26765069 2 25 ((26765069-1)/11) (by decide)]
      decide +kernel
    have h608297 : ((2 : ℕ) : ZMod 26765069)^(((26765069 : ℕ)-1)/608297) ≠ 1 := by
      rw [residue_spec 26765069 2 25 ((26765069-1)/608297) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_608297, h608297⟩, trivial⟩⟩⟩⟩

theorem prime_599 : Nat.Prime 599 := by
  apply certificate 599 7 [2, 13, 23] (by decide)
  · rw [residue_spec 599 7 10 (599-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 599)^(((599 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 599 7 10 ((599-1)/2) (by decide)]
      decide +kernel
    have h13 : ((7 : ℕ) : ZMod 599)^(((599 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 599 7 10 ((599-1)/13) (by decide)]
      decide +kernel
    have h23 : ((7 : ℕ) : ZMod 599)^(((599 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 599 7 10 ((599-1)/23) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_23, h23⟩, trivial⟩⟩⟩

theorem prime_691 : Nat.Prime 691 := by
  apply certificate 691 3 [2, 3, 5, 23] (by decide)
  · rw [residue_spec 691 3 10 (691-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 691)^(((691 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 691 3 10 ((691-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 691)^(((691 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 691 3 10 ((691-1)/3) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 691)^(((691 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 691 3 10 ((691-1)/5) (by decide)]
      decide +kernel
    have h23 : ((3 : ℕ) : ZMod 691)^(((691 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 691 3 10 ((691-1)/23) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_23, h23⟩, trivial⟩⟩⟩⟩

theorem prime_6911 : Nat.Prime 6911 := by
  apply certificate 6911 7 [2, 5, 691] (by decide)
  · rw [residue_spec 6911 7 13 (6911-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 6911)^(((6911 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 6911 7 13 ((6911-1)/2) (by decide)]
      decide +kernel
    have h5 : ((7 : ℕ) : ZMod 6911)^(((6911 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 6911 7 13 ((6911-1)/5) (by decide)]
      decide +kernel
    have h691 : ((7 : ℕ) : ZMod 6911)^(((6911 : ℕ)-1)/691) ≠ 1 := by
      rw [residue_spec 6911 7 13 ((6911-1)/691) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_691, h691⟩, trivial⟩⟩⟩

theorem prime_173 : Nat.Prime 173 := by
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

theorem prime_9343 : Nat.Prime 9343 := by
  apply certificate 9343 5 [2, 3, 3, 3, 173] (by decide)
  · rw [residue_spec 9343 5 14 (9343-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 9343)^(((9343 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 9343 5 14 ((9343-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 9343)^(((9343 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 9343 5 14 ((9343-1)/3) (by decide)]
      decide +kernel
    have h173 : ((5 : ℕ) : ZMod 9343)^(((9343 : ℕ)-1)/173) ≠ 1 := by
      rw [residue_spec 9343 5 14 ((9343-1)/173) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_173, h173⟩, trivial⟩⟩⟩⟩⟩

theorem prime_9343001 : Nat.Prime 9343001 := by
  apply certificate 9343001 3 [2, 2, 2, 5, 5, 5, 9343] (by decide)
  · rw [residue_spec 9343001 3 24 (9343001-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 9343001)^(((9343001 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 9343001 3 24 ((9343001-1)/2) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 9343001)^(((9343001 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 9343001 3 24 ((9343001-1)/5) (by decide)]
      decide +kernel
    have h9343 : ((3 : ℕ) : ZMod 9343001)^(((9343001 : ℕ)-1)/9343) ≠ 1 := by
      rw [residue_spec 9343001 3 24 ((9343001-1)/9343) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_9343, h9343⟩, trivial⟩⟩⟩⟩⟩⟩⟩

theorem prime_645694799111 : Nat.Prime 645694799111 := by
  apply certificate 645694799111 13 [2, 5, 6911, 9343001] (by decide)
  · rw [residue_spec 645694799111 13 40 (645694799111-1) (by decide)]
    decide +kernel
  · have h2 : ((13 : ℕ) : ZMod 645694799111)^(((645694799111 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 645694799111 13 40 ((645694799111-1)/2) (by decide)]
      decide +kernel
    have h5 : ((13 : ℕ) : ZMod 645694799111)^(((645694799111 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 645694799111 13 40 ((645694799111-1)/5) (by decide)]
      decide +kernel
    have h6911 : ((13 : ℕ) : ZMod 645694799111)^(((645694799111 : ℕ)-1)/6911) ≠ 1 := by
      rw [residue_spec 645694799111 13 40 ((645694799111-1)/6911) (by decide)]
      decide +kernel
    have h9343001 : ((13 : ℕ) : ZMod 645694799111)^(((645694799111 : ℕ)-1)/9343001) ≠ 1 := by
      rw [residue_spec 645694799111 13 40 ((645694799111-1)/9343001) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_6911, h6911⟩, ⟨⟨prime_9343001, h9343001⟩, trivial⟩⟩⟩⟩

theorem prime_3867711846674891 : Nat.Prime 3867711846674891 := by
  apply certificate 3867711846674891 2 [2, 5, 599, 645694799111] (by decide)
  · rw [residue_spec 3867711846674891 2 52 (3867711846674891-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 3867711846674891)^(((3867711846674891 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3867711846674891 2 52 ((3867711846674891-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 3867711846674891)^(((3867711846674891 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 3867711846674891 2 52 ((3867711846674891-1)/5) (by decide)]
      decide +kernel
    have h599 : ((2 : ℕ) : ZMod 3867711846674891)^(((3867711846674891 : ℕ)-1)/599) ≠ 1 := by
      rw [residue_spec 3867711846674891 2 52 ((3867711846674891-1)/599) (by decide)]
      decide +kernel
    have h645694799111 : ((2 : ℕ) : ZMod 3867711846674891)^(((3867711846674891 : ℕ)-1)/645694799111) ≠ 1 := by
      rw [residue_spec 3867711846674891 2 52 ((3867711846674891-1)/645694799111) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_599, h599⟩, ⟨⟨prime_645694799111, h645694799111⟩, trivial⟩⟩⟩⟩

theorem prime_358905060055181321339580808388203 : Nat.Prime 358905060055181321339580808388203 := by
  apply certificate 358905060055181321339580808388203 2 [2, 3, 7, 29, 2846491, 26765069, 3867711846674891] (by decide)
  · rw [residue_spec 358905060055181321339580808388203 2 109 (358905060055181321339580808388203-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 358905060055181321339580808388203)^(((358905060055181321339580808388203 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 358905060055181321339580808388203 2 109 ((358905060055181321339580808388203-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 358905060055181321339580808388203)^(((358905060055181321339580808388203 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 358905060055181321339580808388203 2 109 ((358905060055181321339580808388203-1)/3) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 358905060055181321339580808388203)^(((358905060055181321339580808388203 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 358905060055181321339580808388203 2 109 ((358905060055181321339580808388203-1)/7) (by decide)]
      decide +kernel
    have h29 : ((2 : ℕ) : ZMod 358905060055181321339580808388203)^(((358905060055181321339580808388203 : ℕ)-1)/29) ≠ 1 := by
      rw [residue_spec 358905060055181321339580808388203 2 109 ((358905060055181321339580808388203-1)/29) (by decide)]
      decide +kernel
    have h2846491 : ((2 : ℕ) : ZMod 358905060055181321339580808388203)^(((358905060055181321339580808388203 : ℕ)-1)/2846491) ≠ 1 := by
      rw [residue_spec 358905060055181321339580808388203 2 109 ((358905060055181321339580808388203-1)/2846491) (by decide)]
      decide +kernel
    have h26765069 : ((2 : ℕ) : ZMod 358905060055181321339580808388203)^(((358905060055181321339580808388203 : ℕ)-1)/26765069) ≠ 1 := by
      rw [residue_spec 358905060055181321339580808388203 2 109 ((358905060055181321339580808388203-1)/26765069) (by decide)]
      decide +kernel
    have h3867711846674891 : ((2 : ℕ) : ZMod 358905060055181321339580808388203)^(((358905060055181321339580808388203 : ℕ)-1)/3867711846674891) ≠ 1 := by
      rw [residue_spec 358905060055181321339580808388203 2 109 ((358905060055181321339580808388203-1)/3867711846674891) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_29, h29⟩, ⟨⟨prime_2846491, h2846491⟩, ⟨⟨prime_26765069, h26765069⟩, ⟨⟨prime_3867711846674891, h3867711846674891⟩, trivial⟩⟩⟩⟩⟩⟩⟩

theorem prime_71 : Nat.Prime 71 := by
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

theorem prime_451277 : Nat.Prime 451277 := by
  apply certificate 451277 3 [2, 2, 7, 71, 227] (by decide)
  · rw [residue_spec 451277 3 19 (451277-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 451277)^(((451277 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 451277 3 19 ((451277-1)/2) (by decide)]
      decide +kernel
    have h7 : ((3 : ℕ) : ZMod 451277)^(((451277 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 451277 3 19 ((451277-1)/7) (by decide)]
      decide +kernel
    have h71 : ((3 : ℕ) : ZMod 451277)^(((451277 : ℕ)-1)/71) ≠ 1 := by
      rw [residue_spec 451277 3 19 ((451277-1)/71) (by decide)]
      decide +kernel
    have h227 : ((3 : ℕ) : ZMod 451277)^(((451277 : ℕ)-1)/227) ≠ 1 := by
      rw [residue_spec 451277 3 19 ((451277-1)/227) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_71, h71⟩, ⟨⟨prime_227, h227⟩, trivial⟩⟩⟩⟩⟩

theorem prime_79 : Nat.Prime 79 := by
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

theorem prime_10903 : Nat.Prime 10903 := by
  apply certificate 10903 3 [2, 3, 23, 79] (by decide)
  · rw [residue_spec 10903 3 14 (10903-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 10903)^(((10903 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 10903 3 14 ((10903-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 10903)^(((10903 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 10903 3 14 ((10903-1)/3) (by decide)]
      decide +kernel
    have h23 : ((3 : ℕ) : ZMod 10903)^(((10903 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 10903 3 14 ((10903-1)/23) (by decide)]
      decide +kernel
    have h79 : ((3 : ℕ) : ZMod 10903)^(((10903 : ℕ)-1)/79) ≠ 1 := by
      rw [residue_spec 10903 3 14 ((10903-1)/79) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_23, h23⟩, ⟨⟨prime_79, h79⟩, trivial⟩⟩⟩⟩

theorem prime_61274861 : Nat.Prime 61274861 := by
  apply certificate 61274861 2 [2, 2, 5, 281, 10903] (by decide)
  · rw [residue_spec 61274861 2 26 (61274861-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 61274861)^(((61274861 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 61274861 2 26 ((61274861-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 61274861)^(((61274861 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 61274861 2 26 ((61274861-1)/5) (by decide)]
      decide +kernel
    have h281 : ((2 : ℕ) : ZMod 61274861)^(((61274861 : ℕ)-1)/281) ≠ 1 := by
      rw [residue_spec 61274861 2 26 ((61274861-1)/281) (by decide)]
      decide +kernel
    have h10903 : ((2 : ℕ) : ZMod 61274861)^(((61274861 : ℕ)-1)/10903) ≠ 1 := by
      rw [residue_spec 61274861 2 26 ((61274861-1)/10903) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_281, h281⟩, ⟨⟨prime_10903, h10903⟩, trivial⟩⟩⟩⟩⟩

theorem prime_97 : Nat.Prime 97 := by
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

theorem prime_179 : Nat.Prime 179 := by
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

theorem prime_6271 : Nat.Prime 6271 := by
  apply certificate 6271 11 [2, 3, 5, 11, 19] (by decide)
  · rw [residue_spec 6271 11 13 (6271-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 6271)^(((6271 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 6271 11 13 ((6271-1)/2) (by decide)]
      decide +kernel
    have h3 : ((11 : ℕ) : ZMod 6271)^(((6271 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 6271 11 13 ((6271-1)/3) (by decide)]
      decide +kernel
    have h5 : ((11 : ℕ) : ZMod 6271)^(((6271 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 6271 11 13 ((6271-1)/5) (by decide)]
      decide +kernel
    have h11 : ((11 : ℕ) : ZMod 6271)^(((6271 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 6271 11 13 ((6271-1)/11) (by decide)]
      decide +kernel
    have h19 : ((11 : ℕ) : ZMod 6271)^(((6271 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 6271 11 13 ((6271-1)/19) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_19, h19⟩, trivial⟩⟩⟩⟩⟩

theorem prime_726712326601 : Nat.Prime 726712326601 := by
  apply certificate 726712326601 11 [2, 2, 2, 3, 5, 5, 13, 83, 179, 6271] (by decide)
  · rw [residue_spec 726712326601 11 40 (726712326601-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 726712326601)^(((726712326601 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 726712326601 11 40 ((726712326601-1)/2) (by decide)]
      decide +kernel
    have h3 : ((11 : ℕ) : ZMod 726712326601)^(((726712326601 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 726712326601 11 40 ((726712326601-1)/3) (by decide)]
      decide +kernel
    have h5 : ((11 : ℕ) : ZMod 726712326601)^(((726712326601 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 726712326601 11 40 ((726712326601-1)/5) (by decide)]
      decide +kernel
    have h13 : ((11 : ℕ) : ZMod 726712326601)^(((726712326601 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 726712326601 11 40 ((726712326601-1)/13) (by decide)]
      decide +kernel
    have h83 : ((11 : ℕ) : ZMod 726712326601)^(((726712326601 : ℕ)-1)/83) ≠ 1 := by
      rw [residue_spec 726712326601 11 40 ((726712326601-1)/83) (by decide)]
      decide +kernel
    have h179 : ((11 : ℕ) : ZMod 726712326601)^(((726712326601 : ℕ)-1)/179) ≠ 1 := by
      rw [residue_spec 726712326601 11 40 ((726712326601-1)/179) (by decide)]
      decide +kernel
    have h6271 : ((11 : ℕ) : ZMod 726712326601)^(((726712326601 : ℕ)-1)/6271) ≠ 1 := by
      rw [residue_spec 726712326601 11 40 ((726712326601-1)/6271) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_83, h83⟩, ⟨⟨prime_179, h179⟩, ⟨⟨prime_6271, h6271⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_1691786296327129 : Nat.Prime 1691786296327129 := by
  apply certificate 1691786296327129 13 [2, 2, 2, 3, 97, 726712326601] (by decide)
  · rw [residue_spec 1691786296327129 13 51 (1691786296327129-1) (by decide)]
    decide +kernel
  · have h2 : ((13 : ℕ) : ZMod 1691786296327129)^(((1691786296327129 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1691786296327129 13 51 ((1691786296327129-1)/2) (by decide)]
      decide +kernel
    have h3 : ((13 : ℕ) : ZMod 1691786296327129)^(((1691786296327129 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1691786296327129 13 51 ((1691786296327129-1)/3) (by decide)]
      decide +kernel
    have h97 : ((13 : ℕ) : ZMod 1691786296327129)^(((1691786296327129 : ℕ)-1)/97) ≠ 1 := by
      rw [residue_spec 1691786296327129 13 51 ((1691786296327129-1)/97) (by decide)]
      decide +kernel
    have h726712326601 : ((13 : ℕ) : ZMod 1691786296327129)^(((1691786296327129 : ℕ)-1)/726712326601) ≠ 1 := by
      rw [residue_spec 1691786296327129 13 51 ((1691786296327129-1)/726712326601) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_97, h97⟩, ⟨⟨prime_726712326601, h726712326601⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_187124661827991208368464984453 : Nat.Prime 187124661827991208368464984453 := by
  apply certificate 187124661827991208368464984453 2 [2, 2, 451277, 61274861, 1691786296327129] (by decide)
  · rw [residue_spec 187124661827991208368464984453 2 98 (187124661827991208368464984453-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 187124661827991208368464984453)^(((187124661827991208368464984453 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 187124661827991208368464984453 2 98 ((187124661827991208368464984453-1)/2) (by decide)]
      decide +kernel
    have h451277 : ((2 : ℕ) : ZMod 187124661827991208368464984453)^(((187124661827991208368464984453 : ℕ)-1)/451277) ≠ 1 := by
      rw [residue_spec 187124661827991208368464984453 2 98 ((187124661827991208368464984453-1)/451277) (by decide)]
      decide +kernel
    have h61274861 : ((2 : ℕ) : ZMod 187124661827991208368464984453)^(((187124661827991208368464984453 : ℕ)-1)/61274861) ≠ 1 := by
      rw [residue_spec 187124661827991208368464984453 2 98 ((187124661827991208368464984453-1)/61274861) (by decide)]
      decide +kernel
    have h1691786296327129 : ((2 : ℕ) : ZMod 187124661827991208368464984453)^(((187124661827991208368464984453 : ℕ)-1)/1691786296327129) ≠ 1 := by
      rw [residue_spec 187124661827991208368464984453 2 98 ((187124661827991208368464984453-1)/1691786296327129) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_451277, h451277⟩, ⟨⟨prime_61274861, h61274861⟩, ⟨⟨prime_1691786296327129, h1691786296327129⟩, trivial⟩⟩⟩⟩⟩

theorem prime_457332673507610513252528422003133 : Nat.Prime 457332673507610513252528422003133 := by
  apply certificate 457332673507610513252528422003133 2 [2, 2, 13, 47, 187124661827991208368464984453] (by decide)
  · rw [residue_spec 457332673507610513252528422003133 2 109 (457332673507610513252528422003133-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 457332673507610513252528422003133)^(((457332673507610513252528422003133 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 457332673507610513252528422003133 2 109 ((457332673507610513252528422003133-1)/2) (by decide)]
      decide +kernel
    have h13 : ((2 : ℕ) : ZMod 457332673507610513252528422003133)^(((457332673507610513252528422003133 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 457332673507610513252528422003133 2 109 ((457332673507610513252528422003133-1)/13) (by decide)]
      decide +kernel
    have h47 : ((2 : ℕ) : ZMod 457332673507610513252528422003133)^(((457332673507610513252528422003133 : ℕ)-1)/47) ≠ 1 := by
      rw [residue_spec 457332673507610513252528422003133 2 109 ((457332673507610513252528422003133-1)/47) (by decide)]
      decide +kernel
    have h187124661827991208368464984453 : ((2 : ℕ) : ZMod 457332673507610513252528422003133)^(((457332673507610513252528422003133 : ℕ)-1)/187124661827991208368464984453) ≠ 1 := by
      rw [residue_spec 457332673507610513252528422003133 2 109 ((457332673507610513252528422003133-1)/187124661827991208368464984453) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_47, h47⟩, ⟨⟨prime_187124661827991208368464984453, h187124661827991208368464984453⟩, trivial⟩⟩⟩⟩⟩


end Erdos396EightOffsets
