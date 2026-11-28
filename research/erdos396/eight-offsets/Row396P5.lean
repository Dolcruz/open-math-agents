import Row396P3

namespace Erdos396EightOffsets

theorem prime_601 : Nat.Prime 601 := by
  apply certificate 601 7 [2, 2, 2, 3, 5, 5] (by decide)
  · rw [residue_spec 601 7 10 (601-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 601)^(((601 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 601 7 10 ((601-1)/2) (by decide)]
      decide +kernel
    have h3 : ((7 : ℕ) : ZMod 601)^(((601 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 601 7 10 ((601-1)/3) (by decide)]
      decide +kernel
    have h5 : ((7 : ℕ) : ZMod 601)^(((601 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 601 7 10 ((601-1)/5) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_126211 : Nat.Prime 126211 := by
  apply certificate 126211 2 [2, 3, 5, 7, 601] (by decide)
  · rw [residue_spec 126211 2 17 (126211-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 126211)^(((126211 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 126211 2 17 ((126211-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 126211)^(((126211 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 126211 2 17 ((126211-1)/3) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 126211)^(((126211 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 126211 2 17 ((126211-1)/5) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 126211)^(((126211 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 126211 2 17 ((126211-1)/7) (by decide)]
      decide +kernel
    have h601 : ((2 : ℕ) : ZMod 126211)^(((126211 : ℕ)-1)/601) ≠ 1 := by
      rw [residue_spec 126211 2 17 ((126211-1)/601) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_601, h601⟩, trivial⟩⟩⟩⟩⟩

theorem prime_2271799 : Nat.Prime 2271799 := by
  apply certificate 2271799 3 [2, 3, 3, 126211] (by decide)
  · rw [residue_spec 2271799 3 22 (2271799-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 2271799)^(((2271799 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2271799 3 22 ((2271799-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 2271799)^(((2271799 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 2271799 3 22 ((2271799-1)/3) (by decide)]
      decide +kernel
    have h126211 : ((3 : ℕ) : ZMod 2271799)^(((2271799 : ℕ)-1)/126211) ≠ 1 := by
      rw [residue_spec 2271799 3 22 ((2271799-1)/126211) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_126211, h126211⟩, trivial⟩⟩⟩⟩

theorem prime_3427607 : Nat.Prime 3427607 := by
  apply certificate 3427607 7 [2, 7, 13, 37, 509] (by decide)
  · rw [residue_spec 3427607 7 22 (3427607-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 3427607)^(((3427607 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3427607 7 22 ((3427607-1)/2) (by decide)]
      decide +kernel
    have h7 : ((7 : ℕ) : ZMod 3427607)^(((3427607 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 3427607 7 22 ((3427607-1)/7) (by decide)]
      decide +kernel
    have h13 : ((7 : ℕ) : ZMod 3427607)^(((3427607 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 3427607 7 22 ((3427607-1)/13) (by decide)]
      decide +kernel
    have h37 : ((7 : ℕ) : ZMod 3427607)^(((3427607 : ℕ)-1)/37) ≠ 1 := by
      rw [residue_spec 3427607 7 22 ((3427607-1)/37) (by decide)]
      decide +kernel
    have h509 : ((7 : ℕ) : ZMod 3427607)^(((3427607 : ℕ)-1)/509) ≠ 1 := by
      rw [residue_spec 3427607 7 22 ((3427607-1)/509) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_37, h37⟩, ⟨⟨prime_509, h509⟩, trivial⟩⟩⟩⟩⟩

theorem prime_337 : Nat.Prime 337 := by
  apply certificate 337 10 [2, 2, 2, 2, 3, 7] (by decide)
  · rw [residue_spec 337 10 9 (337-1) (by decide)]
    decide +kernel
  · have h2 : ((10 : ℕ) : ZMod 337)^(((337 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 337 10 9 ((337-1)/2) (by decide)]
      decide +kernel
    have h3 : ((10 : ℕ) : ZMod 337)^(((337 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 337 10 9 ((337-1)/3) (by decide)]
      decide +kernel
    have h7 : ((10 : ℕ) : ZMod 337)^(((337 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 337 10 9 ((337-1)/7) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_18199 : Nat.Prime 18199 := by
  apply certificate 18199 11 [2, 3, 3, 3, 337] (by decide)
  · rw [residue_spec 18199 11 15 (18199-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 18199)^(((18199 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 18199 11 15 ((18199-1)/2) (by decide)]
      decide +kernel
    have h3 : ((11 : ℕ) : ZMod 18199)^(((18199 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 18199 11 15 ((18199-1)/3) (by decide)]
      decide +kernel
    have h337 : ((11 : ℕ) : ZMod 18199)^(((18199 : ℕ)-1)/337) ≠ 1 := by
      rw [residue_spec 18199 11 15 ((18199-1)/337) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_337, h337⟩, trivial⟩⟩⟩⟩⟩

theorem prime_74761493 : Nat.Prime 74761493 := by
  apply certificate 74761493 2 [2, 2, 13, 79, 18199] (by decide)
  · rw [residue_spec 74761493 2 27 (74761493-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 74761493)^(((74761493 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 74761493 2 27 ((74761493-1)/2) (by decide)]
      decide +kernel
    have h13 : ((2 : ℕ) : ZMod 74761493)^(((74761493 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 74761493 2 27 ((74761493-1)/13) (by decide)]
      decide +kernel
    have h79 : ((2 : ℕ) : ZMod 74761493)^(((74761493 : ℕ)-1)/79) ≠ 1 := by
      rw [residue_spec 74761493 2 27 ((74761493-1)/79) (by decide)]
      decide +kernel
    have h18199 : ((2 : ℕ) : ZMod 74761493)^(((74761493 : ℕ)-1)/18199) ≠ 1 := by
      rw [residue_spec 74761493 2 27 ((74761493-1)/18199) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_79, h79⟩, ⟨⟨prime_18199, h18199⟩, trivial⟩⟩⟩⟩⟩

theorem prime_137303 : Nat.Prime 137303 := by
  apply certificate 137303 5 [2, 11, 79, 79] (by decide)
  · rw [residue_spec 137303 5 18 (137303-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 137303)^(((137303 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 137303 5 18 ((137303-1)/2) (by decide)]
      decide +kernel
    have h11 : ((5 : ℕ) : ZMod 137303)^(((137303 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 137303 5 18 ((137303-1)/11) (by decide)]
      decide +kernel
    have h79 : ((5 : ℕ) : ZMod 137303)^(((137303 : ℕ)-1)/79) ≠ 1 := by
      rw [residue_spec 137303 5 18 ((137303-1)/79) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_79, h79⟩, ⟨⟨prime_79, h79⟩, trivial⟩⟩⟩⟩

theorem prime_823819 : Nat.Prime 823819 := by
  apply certificate 823819 2 [2, 3, 137303] (by decide)
  · rw [residue_spec 823819 2 20 (823819-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 823819)^(((823819 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 823819 2 20 ((823819-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 823819)^(((823819 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 823819 2 20 ((823819-1)/3) (by decide)]
      decide +kernel
    have h137303 : ((2 : ℕ) : ZMod 823819)^(((823819 : ℕ)-1)/137303) ≠ 1 := by
      rw [residue_spec 823819 2 20 ((823819-1)/137303) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_137303, h137303⟩, trivial⟩⟩⟩

theorem prime_711779617 : Nat.Prime 711779617 := by
  apply certificate 711779617 7 [2, 2, 2, 2, 2, 3, 3, 3, 823819] (by decide)
  · rw [residue_spec 711779617 7 30 (711779617-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 711779617)^(((711779617 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 711779617 7 30 ((711779617-1)/2) (by decide)]
      decide +kernel
    have h3 : ((7 : ℕ) : ZMod 711779617)^(((711779617 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 711779617 7 30 ((711779617-1)/3) (by decide)]
      decide +kernel
    have h823819 : ((7 : ℕ) : ZMod 711779617)^(((711779617 : ℕ)-1)/823819) ≠ 1 := by
      rw [residue_spec 711779617 7 30 ((711779617-1)/823819) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_823819, h823819⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_373 : Nat.Prime 373 := by
  apply certificate 373 2 [2, 2, 3, 31] (by decide)
  · rw [residue_spec 373 2 9 (373-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 373)^(((373 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 373 2 9 ((373-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 373)^(((373 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 373 2 9 ((373-1)/3) (by decide)]
      decide +kernel
    have h31 : ((2 : ℕ) : ZMod 373)^(((373 : ℕ)-1)/31) ≠ 1 := by
      rw [residue_spec 373 2 9 ((373-1)/31) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_31, h31⟩, trivial⟩⟩⟩⟩

theorem prime_20143 : Nat.Prime 20143 := by
  apply certificate 20143 5 [2, 3, 3, 3, 373] (by decide)
  · rw [residue_spec 20143 5 15 (20143-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 20143)^(((20143 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 20143 5 15 ((20143-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 20143)^(((20143 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 20143 5 15 ((20143-1)/3) (by decide)]
      decide +kernel
    have h373 : ((5 : ℕ) : ZMod 20143)^(((20143 : ℕ)-1)/373) ≠ 1 := by
      rw [residue_spec 20143 5 15 ((20143-1)/373) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_373, h373⟩, trivial⟩⟩⟩⟩⟩

theorem prime_5441 : Nat.Prime 5441 := by
  apply certificate 5441 3 [2, 2, 2, 2, 2, 2, 5, 17] (by decide)
  · rw [residue_spec 5441 3 13 (5441-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 5441)^(((5441 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 5441 3 13 ((5441-1)/2) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 5441)^(((5441 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 5441 3 13 ((5441-1)/5) (by decide)]
      decide +kernel
    have h17 : ((3 : ℕ) : ZMod 5441)^(((5441 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 5441 3 13 ((5441-1)/17) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_17, h17⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_5569773561661 : Nat.Prime 5569773561661 := by
  apply certificate 5569773561661 6 [2, 2, 3, 5, 7, 11, 11, 20143, 5441] (by decide)
  · rw [residue_spec 5569773561661 6 43 (5569773561661-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 5569773561661)^(((5569773561661 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 5569773561661 6 43 ((5569773561661-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 5569773561661)^(((5569773561661 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 5569773561661 6 43 ((5569773561661-1)/3) (by decide)]
      decide +kernel
    have h5 : ((6 : ℕ) : ZMod 5569773561661)^(((5569773561661 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 5569773561661 6 43 ((5569773561661-1)/5) (by decide)]
      decide +kernel
    have h7 : ((6 : ℕ) : ZMod 5569773561661)^(((5569773561661 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 5569773561661 6 43 ((5569773561661-1)/7) (by decide)]
      decide +kernel
    have h11 : ((6 : ℕ) : ZMod 5569773561661)^(((5569773561661 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 5569773561661 6 43 ((5569773561661-1)/11) (by decide)]
      decide +kernel
    have h20143 : ((6 : ℕ) : ZMod 5569773561661)^(((5569773561661 : ℕ)-1)/20143) ≠ 1 := by
      rw [residue_spec 5569773561661 6 43 ((5569773561661-1)/20143) (by decide)]
      decide +kernel
    have h5441 : ((6 : ℕ) : ZMod 5569773561661)^(((5569773561661 : ℕ)-1)/5441) ≠ 1 := by
      rw [residue_spec 5569773561661 6 43 ((5569773561661-1)/5441) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_20143, h20143⟩, ⟨⟨prime_5441, h5441⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_353 : Nat.Prime 353 := by
  apply certificate 353 3 [2, 2, 2, 2, 2, 11] (by decide)
  · rw [residue_spec 353 3 9 (353-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 353)^(((353 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 353 3 9 ((353-1)/2) (by decide)]
      decide +kernel
    have h11 : ((3 : ℕ) : ZMod 353)^(((353 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 353 3 9 ((353-1)/11) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_171559 : Nat.Prime 171559 := by
  apply certificate 171559 6 [2, 3, 3, 3, 3, 3, 353] (by decide)
  · rw [residue_spec 171559 6 18 (171559-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 171559)^(((171559 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 171559 6 18 ((171559-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 171559)^(((171559 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 171559 6 18 ((171559-1)/3) (by decide)]
      decide +kernel
    have h353 : ((6 : ℕ) : ZMod 171559)^(((171559 : ℕ)-1)/353) ≠ 1 := by
      rw [residue_spec 171559 6 18 ((171559-1)/353) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_353, h353⟩, trivial⟩⟩⟩⟩⟩⟩⟩

theorem prime_199 : Nat.Prime 199 := by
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

theorem prime_797 : Nat.Prime 797 := by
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

theorem prime_181717 : Nat.Prime 181717 := by
  apply certificate 181717 6 [2, 2, 3, 19, 797] (by decide)
  · rw [residue_spec 181717 6 18 (181717-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 181717)^(((181717 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 181717 6 18 ((181717-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 181717)^(((181717 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 181717 6 18 ((181717-1)/3) (by decide)]
      decide +kernel
    have h19 : ((6 : ℕ) : ZMod 181717)^(((181717 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 181717 6 18 ((181717-1)/19) (by decide)]
      decide +kernel
    have h797 : ((6 : ℕ) : ZMod 181717)^(((181717 : ℕ)-1)/797) ≠ 1 := by
      rw [residue_spec 181717 6 18 ((181717-1)/797) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_797, h797⟩, trivial⟩⟩⟩⟩⟩

theorem prime_1090303 : Nat.Prime 1090303 := by
  apply certificate 1090303 7 [2, 3, 181717] (by decide)
  · rw [residue_spec 1090303 7 21 (1090303-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 1090303)^(((1090303 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1090303 7 21 ((1090303-1)/2) (by decide)]
      decide +kernel
    have h3 : ((7 : ℕ) : ZMod 1090303)^(((1090303 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1090303 7 21 ((1090303-1)/3) (by decide)]
      decide +kernel
    have h181717 : ((7 : ℕ) : ZMod 1090303)^(((1090303 : ℕ)-1)/181717) ≠ 1 := by
      rw [residue_spec 1090303 7 21 ((1090303-1)/181717) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_181717, h181717⟩, trivial⟩⟩⟩

theorem prime_6541819 : Nat.Prime 6541819 := by
  apply certificate 6541819 2 [2, 3, 1090303] (by decide)
  · rw [residue_spec 6541819 2 23 (6541819-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 6541819)^(((6541819 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 6541819 2 23 ((6541819-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 6541819)^(((6541819 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 6541819 2 23 ((6541819-1)/3) (by decide)]
      decide +kernel
    have h1090303 : ((2 : ℕ) : ZMod 6541819)^(((6541819 : ℕ)-1)/1090303) ≠ 1 := by
      rw [residue_spec 6541819 2 23 ((6541819-1)/1090303) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_1090303, h1090303⟩, trivial⟩⟩⟩

theorem prime_26167277 : Nat.Prime 26167277 := by
  apply certificate 26167277 2 [2, 2, 6541819] (by decide)
  · rw [residue_spec 26167277 2 25 (26167277-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 26167277)^(((26167277 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 26167277 2 25 ((26167277-1)/2) (by decide)]
      decide +kernel
    have h6541819 : ((2 : ℕ) : ZMod 26167277)^(((26167277 : ℕ)-1)/6541819) ≠ 1 := by
      rw [residue_spec 26167277 2 25 ((26167277-1)/6541819) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_6541819, h6541819⟩, trivial⟩⟩⟩

theorem prime_1783 : Nat.Prime 1783 := by
  apply certificate 1783 10 [2, 3, 3, 3, 3, 11] (by decide)
  · rw [residue_spec 1783 10 11 (1783-1) (by decide)]
    decide +kernel
  · have h2 : ((10 : ℕ) : ZMod 1783)^(((1783 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1783 10 11 ((1783-1)/2) (by decide)]
      decide +kernel
    have h3 : ((10 : ℕ) : ZMod 1783)^(((1783 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1783 10 11 ((1783-1)/3) (by decide)]
      decide +kernel
    have h11 : ((10 : ℕ) : ZMod 1783)^(((1783 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 1783 10 11 ((1783-1)/11) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_11, h11⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_17145329 : Nat.Prime 17145329 := by
  apply certificate 17145329 3 [2, 2, 2, 2, 601, 1783] (by decide)
  · rw [residue_spec 17145329 3 25 (17145329-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 17145329)^(((17145329 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 17145329 3 25 ((17145329-1)/2) (by decide)]
      decide +kernel
    have h601 : ((3 : ℕ) : ZMod 17145329)^(((17145329 : ℕ)-1)/601) ≠ 1 := by
      rw [residue_spec 17145329 3 25 ((17145329-1)/601) (by decide)]
      decide +kernel
    have h1783 : ((3 : ℕ) : ZMod 17145329)^(((17145329 : ℕ)-1)/1783) ≠ 1 := by
      rw [residue_spec 17145329 3 25 ((17145329-1)/1783) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_601, h601⟩, ⟨⟨prime_1783, h1783⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_240034607 : Nat.Prime 240034607 := by
  apply certificate 240034607 5 [2, 7, 17145329] (by decide)
  · rw [residue_spec 240034607 5 28 (240034607-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 240034607)^(((240034607 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 240034607 5 28 ((240034607-1)/2) (by decide)]
      decide +kernel
    have h7 : ((5 : ℕ) : ZMod 240034607)^(((240034607 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 240034607 5 28 ((240034607-1)/7) (by decide)]
      decide +kernel
    have h17145329 : ((5 : ℕ) : ZMod 240034607)^(((240034607 : ℕ)-1)/17145329) ≠ 1 := by
      rw [residue_spec 240034607 5 28 ((240034607-1)/17145329) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_17145329, h17145329⟩, trivial⟩⟩⟩

theorem prime_23706562193815879217423 : Nat.Prime 23706562193815879217423 := by
  apply certificate 23706562193815879217423 5 [2, 11, 171559, 26167277, 240034607] (by decide)
  · rw [residue_spec 23706562193815879217423 5 75 (23706562193815879217423-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 23706562193815879217423)^(((23706562193815879217423 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 23706562193815879217423 5 75 ((23706562193815879217423-1)/2) (by decide)]
      decide +kernel
    have h11 : ((5 : ℕ) : ZMod 23706562193815879217423)^(((23706562193815879217423 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 23706562193815879217423 5 75 ((23706562193815879217423-1)/11) (by decide)]
      decide +kernel
    have h171559 : ((5 : ℕ) : ZMod 23706562193815879217423)^(((23706562193815879217423 : ℕ)-1)/171559) ≠ 1 := by
      rw [residue_spec 23706562193815879217423 5 75 ((23706562193815879217423-1)/171559) (by decide)]
      decide +kernel
    have h26167277 : ((5 : ℕ) : ZMod 23706562193815879217423)^(((23706562193815879217423 : ℕ)-1)/26167277) ≠ 1 := by
      rw [residue_spec 23706562193815879217423 5 75 ((23706562193815879217423-1)/26167277) (by decide)]
      decide +kernel
    have h240034607 : ((5 : ℕ) : ZMod 23706562193815879217423)^(((23706562193815879217423 : ℕ)-1)/240034607) ≠ 1 := by
      rw [residue_spec 23706562193815879217423 5 75 ((23706562193815879217423-1)/240034607) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_171559, h171559⟩, ⟨⟨prime_26167277, h26167277⟩, ⟨⟨prime_240034607, h240034607⟩, trivial⟩⟩⟩⟩⟩


end Erdos396EightOffsets
