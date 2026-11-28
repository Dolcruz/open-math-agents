import Row396P10

namespace Erdos396EightOffsets

theorem prime_829 : Nat.Prime 829 := by
  apply certificate 829 2 [2, 2, 3, 3, 23] (by decide)
  · rw [residue_spec 829 2 10 (829-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 829)^(((829 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 829 2 10 ((829-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 829)^(((829 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 829 2 10 ((829-1)/3) (by decide)]
      decide +kernel
    have h23 : ((2 : ℕ) : ZMod 829)^(((829 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 829 2 10 ((829-1)/23) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_23, h23⟩, trivial⟩⟩⟩⟩⟩

theorem prime_186558161 : Nat.Prime 186558161 := by
  apply certificate 186558161 3 [2, 2, 2, 2, 5, 29, 97, 829] (by decide)
  · rw [residue_spec 186558161 3 28 (186558161-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 186558161)^(((186558161 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 186558161 3 28 ((186558161-1)/2) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 186558161)^(((186558161 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 186558161 3 28 ((186558161-1)/5) (by decide)]
      decide +kernel
    have h29 : ((3 : ℕ) : ZMod 186558161)^(((186558161 : ℕ)-1)/29) ≠ 1 := by
      rw [residue_spec 186558161 3 28 ((186558161-1)/29) (by decide)]
      decide +kernel
    have h97 : ((3 : ℕ) : ZMod 186558161)^(((186558161 : ℕ)-1)/97) ≠ 1 := by
      rw [residue_spec 186558161 3 28 ((186558161-1)/97) (by decide)]
      decide +kernel
    have h829 : ((3 : ℕ) : ZMod 186558161)^(((186558161 : ℕ)-1)/829) ≠ 1 := by
      rw [residue_spec 186558161 3 28 ((186558161-1)/829) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_29, h29⟩, ⟨⟨prime_97, h97⟩, ⟨⟨prime_829, h829⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_457 : Nat.Prime 457 := by
  apply certificate 457 13 [2, 2, 2, 3, 19] (by decide)
  · rw [residue_spec 457 13 9 (457-1) (by decide)]
    decide +kernel
  · have h2 : ((13 : ℕ) : ZMod 457)^(((457 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 457 13 9 ((457-1)/2) (by decide)]
      decide +kernel
    have h3 : ((13 : ℕ) : ZMod 457)^(((457 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 457 13 9 ((457-1)/3) (by decide)]
      decide +kernel
    have h19 : ((13 : ℕ) : ZMod 457)^(((457 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 457 13 9 ((457-1)/19) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_19, h19⟩, trivial⟩⟩⟩⟩⟩

theorem prime_134359 : Nat.Prime 134359 := by
  apply certificate 134359 3 [2, 3, 7, 7, 457] (by decide)
  · rw [residue_spec 134359 3 18 (134359-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 134359)^(((134359 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 134359 3 18 ((134359-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 134359)^(((134359 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 134359 3 18 ((134359-1)/3) (by decide)]
      decide +kernel
    have h7 : ((3 : ℕ) : ZMod 134359)^(((134359 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 134359 3 18 ((134359-1)/7) (by decide)]
      decide +kernel
    have h457 : ((3 : ℕ) : ZMod 134359)^(((134359 : ℕ)-1)/457) ≠ 1 := by
      rw [residue_spec 134359 3 18 ((134359-1)/457) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_457, h457⟩, trivial⟩⟩⟩⟩⟩

theorem prime_8693 : Nat.Prime 8693 := by
  apply certificate 8693 2 [2, 2, 41, 53] (by decide)
  · rw [residue_spec 8693 2 14 (8693-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 8693)^(((8693 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 8693 2 14 ((8693-1)/2) (by decide)]
      decide +kernel
    have h41 : ((2 : ℕ) : ZMod 8693)^(((8693 : ℕ)-1)/41) ≠ 1 := by
      rw [residue_spec 8693 2 14 ((8693-1)/41) (by decide)]
      decide +kernel
    have h53 : ((2 : ℕ) : ZMod 8693)^(((8693 : ℕ)-1)/53) ≠ 1 := by
      rw [residue_spec 8693 2 14 ((8693-1)/53) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_41, h41⟩, ⟨⟨prime_53, h53⟩, trivial⟩⟩⟩⟩

theorem prime_1269179 : Nat.Prime 1269179 := by
  apply certificate 1269179 6 [2, 73, 8693] (by decide)
  · rw [residue_spec 1269179 6 21 (1269179-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 1269179)^(((1269179 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1269179 6 21 ((1269179-1)/2) (by decide)]
      decide +kernel
    have h73 : ((6 : ℕ) : ZMod 1269179)^(((1269179 : ℕ)-1)/73) ≠ 1 := by
      rw [residue_spec 1269179 6 21 ((1269179-1)/73) (by decide)]
      decide +kernel
    have h8693 : ((6 : ℕ) : ZMod 1269179)^(((1269179 : ℕ)-1)/8693) ≠ 1 := by
      rw [residue_spec 1269179 6 21 ((1269179-1)/8693) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_73, h73⟩, ⟨⟨prime_8693, h8693⟩, trivial⟩⟩⟩

theorem prime_78689099 : Nat.Prime 78689099 := by
  apply certificate 78689099 2 [2, 31, 1269179] (by decide)
  · rw [residue_spec 78689099 2 27 (78689099-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 78689099)^(((78689099 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 78689099 2 27 ((78689099-1)/2) (by decide)]
      decide +kernel
    have h31 : ((2 : ℕ) : ZMod 78689099)^(((78689099 : ℕ)-1)/31) ≠ 1 := by
      rw [residue_spec 78689099 2 27 ((78689099-1)/31) (by decide)]
      decide +kernel
    have h1269179 : ((2 : ℕ) : ZMod 78689099)^(((78689099 : ℕ)-1)/1269179) ≠ 1 := by
      rw [residue_spec 78689099 2 27 ((78689099-1)/1269179) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_31, h31⟩, ⟨⟨prime_1269179, h1269179⟩, trivial⟩⟩⟩

theorem prime_444048723406723 : Nat.Prime 444048723406723 := by
  apply certificate 444048723406723 3 [2, 3, 7, 134359, 78689099] (by decide)
  · rw [residue_spec 444048723406723 3 49 (444048723406723-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 444048723406723)^(((444048723406723 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 444048723406723 3 49 ((444048723406723-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 444048723406723)^(((444048723406723 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 444048723406723 3 49 ((444048723406723-1)/3) (by decide)]
      decide +kernel
    have h7 : ((3 : ℕ) : ZMod 444048723406723)^(((444048723406723 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 444048723406723 3 49 ((444048723406723-1)/7) (by decide)]
      decide +kernel
    have h134359 : ((3 : ℕ) : ZMod 444048723406723)^(((444048723406723 : ℕ)-1)/134359) ≠ 1 := by
      rw [residue_spec 444048723406723 3 49 ((444048723406723-1)/134359) (by decide)]
      decide +kernel
    have h78689099 : ((3 : ℕ) : ZMod 444048723406723)^(((444048723406723 : ℕ)-1)/78689099) ≠ 1 := by
      rw [residue_spec 444048723406723 3 49 ((444048723406723-1)/78689099) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_134359, h134359⟩, ⟨⟨prime_78689099, h78689099⟩, trivial⟩⟩⟩⟩⟩

theorem prime_1013 : Nat.Prime 1013 := by
  apply certificate 1013 3 [2, 2, 11, 23] (by decide)
  · rw [residue_spec 1013 3 10 (1013-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 1013)^(((1013 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1013 3 10 ((1013-1)/2) (by decide)]
      decide +kernel
    have h11 : ((3 : ℕ) : ZMod 1013)^(((1013 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 1013 3 10 ((1013-1)/11) (by decide)]
      decide +kernel
    have h23 : ((3 : ℕ) : ZMod 1013)^(((1013 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 1013 3 10 ((1013-1)/23) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_23, h23⟩, trivial⟩⟩⟩⟩

theorem prime_2543 : Nat.Prime 2543 := by
  apply certificate 2543 5 [2, 31, 41] (by decide)
  · rw [residue_spec 2543 5 12 (2543-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 2543)^(((2543 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2543 5 12 ((2543-1)/2) (by decide)]
      decide +kernel
    have h31 : ((5 : ℕ) : ZMod 2543)^(((2543 : ℕ)-1)/31) ≠ 1 := by
      rw [residue_spec 2543 5 12 ((2543-1)/31) (by decide)]
      decide +kernel
    have h41 : ((5 : ℕ) : ZMod 2543)^(((2543 : ℕ)-1)/41) ≠ 1 := by
      rw [residue_spec 2543 5 12 ((2543-1)/41) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_31, h31⟩, ⟨⟨prime_41, h41⟩, trivial⟩⟩⟩

theorem prime_5521 : Nat.Prime 5521 := by
  apply certificate 5521 11 [2, 2, 2, 2, 3, 5, 23] (by decide)
  · rw [residue_spec 5521 11 13 (5521-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 5521)^(((5521 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 5521 11 13 ((5521-1)/2) (by decide)]
      decide +kernel
    have h3 : ((11 : ℕ) : ZMod 5521)^(((5521 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 5521 11 13 ((5521-1)/3) (by decide)]
      decide +kernel
    have h5 : ((11 : ℕ) : ZMod 5521)^(((5521 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 5521 11 13 ((5521-1)/5) (by decide)]
      decide +kernel
    have h23 : ((11 : ℕ) : ZMod 5521)^(((5521 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 5521 11 13 ((5521-1)/23) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_23, h23⟩, trivial⟩⟩⟩⟩⟩⟩⟩

theorem prime_170213943372353 : Nat.Prime 170213943372353 := by
  apply certificate 170213943372353 3 [2, 2, 2, 2, 2, 2, 11, 17, 1013, 2543, 5521] (by decide)
  · rw [residue_spec 170213943372353 3 48 (170213943372353-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 170213943372353)^(((170213943372353 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 170213943372353 3 48 ((170213943372353-1)/2) (by decide)]
      decide +kernel
    have h11 : ((3 : ℕ) : ZMod 170213943372353)^(((170213943372353 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 170213943372353 3 48 ((170213943372353-1)/11) (by decide)]
      decide +kernel
    have h17 : ((3 : ℕ) : ZMod 170213943372353)^(((170213943372353 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 170213943372353 3 48 ((170213943372353-1)/17) (by decide)]
      decide +kernel
    have h1013 : ((3 : ℕ) : ZMod 170213943372353)^(((170213943372353 : ℕ)-1)/1013) ≠ 1 := by
      rw [residue_spec 170213943372353 3 48 ((170213943372353-1)/1013) (by decide)]
      decide +kernel
    have h2543 : ((3 : ℕ) : ZMod 170213943372353)^(((170213943372353 : ℕ)-1)/2543) ≠ 1 := by
      rw [residue_spec 170213943372353 3 48 ((170213943372353-1)/2543) (by decide)]
      decide +kernel
    have h5521 : ((3 : ℕ) : ZMod 170213943372353)^(((170213943372353 : ℕ)-1)/5521) ≠ 1 := by
      rw [residue_spec 170213943372353 3 48 ((170213943372353-1)/5521) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_1013, h1013⟩, ⟨⟨prime_2543, h2543⟩, ⟨⟨prime_5521, h5521⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_59574880180323551 : Nat.Prime 59574880180323551 := by
  apply certificate 59574880180323551 7 [2, 5, 5, 7, 170213943372353] (by decide)
  · rw [residue_spec 59574880180323551 7 56 (59574880180323551-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 59574880180323551)^(((59574880180323551 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 59574880180323551 7 56 ((59574880180323551-1)/2) (by decide)]
      decide +kernel
    have h5 : ((7 : ℕ) : ZMod 59574880180323551)^(((59574880180323551 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 59574880180323551 7 56 ((59574880180323551-1)/5) (by decide)]
      decide +kernel
    have h7 : ((7 : ℕ) : ZMod 59574880180323551)^(((59574880180323551 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 59574880180323551 7 56 ((59574880180323551-1)/7) (by decide)]
      decide +kernel
    have h170213943372353 : ((7 : ℕ) : ZMod 59574880180323551)^(((59574880180323551 : ℕ)-1)/170213943372353) ≠ 1 := by
      rw [residue_spec 59574880180323551 7 56 ((59574880180323551-1)/170213943372353) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_170213943372353, h170213943372353⟩, trivial⟩⟩⟩⟩⟩

theorem prime_1459 : Nat.Prime 1459 := by
  apply certificate 1459 3 [2, 3, 3, 3, 3, 3, 3] (by decide)
  · rw [residue_spec 1459 3 11 (1459-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 1459)^(((1459 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1459 3 11 ((1459-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 1459)^(((1459 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1459 3 11 ((1459-1)/3) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, trivial⟩⟩⟩⟩⟩⟩⟩

theorem prime_3851 : Nat.Prime 3851 := by
  apply certificate 3851 2 [2, 5, 5, 7, 11] (by decide)
  · rw [residue_spec 3851 2 12 (3851-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 3851)^(((3851 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3851 2 12 ((3851-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 3851)^(((3851 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 3851 2 12 ((3851-1)/5) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 3851)^(((3851 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 3851 2 12 ((3851-1)/7) (by decide)]
      decide +kernel
    have h11 : ((2 : ℕ) : ZMod 3851)^(((3851 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 3851 2 12 ((3851-1)/11) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_11, h11⟩, trivial⟩⟩⟩⟩⟩

theorem prime_2179 : Nat.Prime 2179 := by
  apply certificate 2179 7 [2, 3, 3, 11, 11] (by decide)
  · rw [residue_spec 2179 7 12 (2179-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 2179)^(((2179 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2179 7 12 ((2179-1)/2) (by decide)]
      decide +kernel
    have h3 : ((7 : ℕ) : ZMod 2179)^(((2179 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 2179 7 12 ((2179-1)/3) (by decide)]
      decide +kernel
    have h11 : ((7 : ℕ) : ZMod 2179)^(((2179 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 2179 7 12 ((2179-1)/11) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_11, h11⟩, trivial⟩⟩⟩⟩⟩

theorem prime_3253 : Nat.Prime 3253 := by
  apply certificate 3253 2 [2, 2, 3, 271] (by decide)
  · rw [residue_spec 3253 2 12 (3253-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 3253)^(((3253 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3253 2 12 ((3253-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 3253)^(((3253 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 3253 2 12 ((3253-1)/3) (by decide)]
      decide +kernel
    have h271 : ((2 : ℕ) : ZMod 3253)^(((3253 : ℕ)-1)/271) ≠ 1 := by
      rw [residue_spec 3253 2 12 ((3253-1)/271) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_271, h271⟩, trivial⟩⟩⟩⟩

theorem prime_175663 : Nat.Prime 175663 := by
  apply certificate 175663 3 [2, 3, 3, 3, 3253] (by decide)
  · rw [residue_spec 175663 3 18 (175663-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 175663)^(((175663 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 175663 3 18 ((175663-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 175663)^(((175663 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 175663 3 18 ((175663-1)/3) (by decide)]
      decide +kernel
    have h3253 : ((3 : ℕ) : ZMod 175663)^(((175663 : ℕ)-1)/3253) ≠ 1 := by
      rw [residue_spec 175663 3 18 ((175663-1)/3253) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3253, h3253⟩, trivial⟩⟩⟩⟩⟩

theorem prime_93804043 : Nat.Prime 93804043 := by
  apply certificate 93804043 2 [2, 3, 89, 175663] (by decide)
  · rw [residue_spec 93804043 2 27 (93804043-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 93804043)^(((93804043 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 93804043 2 27 ((93804043-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 93804043)^(((93804043 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 93804043 2 27 ((93804043-1)/3) (by decide)]
      decide +kernel
    have h89 : ((2 : ℕ) : ZMod 93804043)^(((93804043 : ℕ)-1)/89) ≠ 1 := by
      rw [residue_spec 93804043 2 27 ((93804043-1)/89) (by decide)]
      decide +kernel
    have h175663 : ((2 : ℕ) : ZMod 93804043)^(((93804043 : ℕ)-1)/175663) ≠ 1 := by
      rw [residue_spec 93804043 2 27 ((93804043-1)/175663) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_89, h89⟩, ⟨⟨prime_175663, h175663⟩, trivial⟩⟩⟩⟩

theorem prime_26571871260611 : Nat.Prime 26571871260611 := by
  apply certificate 26571871260611 6 [2, 5, 13, 2179, 93804043] (by decide)
  · rw [residue_spec 26571871260611 6 45 (26571871260611-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 26571871260611)^(((26571871260611 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 26571871260611 6 45 ((26571871260611-1)/2) (by decide)]
      decide +kernel
    have h5 : ((6 : ℕ) : ZMod 26571871260611)^(((26571871260611 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 26571871260611 6 45 ((26571871260611-1)/5) (by decide)]
      decide +kernel
    have h13 : ((6 : ℕ) : ZMod 26571871260611)^(((26571871260611 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 26571871260611 6 45 ((26571871260611-1)/13) (by decide)]
      decide +kernel
    have h2179 : ((6 : ℕ) : ZMod 26571871260611)^(((26571871260611 : ℕ)-1)/2179) ≠ 1 := by
      rw [residue_spec 26571871260611 6 45 ((26571871260611-1)/2179) (by decide)]
      decide +kernel
    have h93804043 : ((6 : ℕ) : ZMod 26571871260611)^(((26571871260611 : ℕ)-1)/93804043) ≠ 1 := by
      rw [residue_spec 26571871260611 6 45 ((26571871260611-1)/93804043) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_2179, h2179⟩, ⟨⟨prime_93804043, h93804043⟩, trivial⟩⟩⟩⟩⟩

theorem prime_1913174730763993 : Nat.Prime 1913174730763993 := by
  apply certificate 1913174730763993 5 [2, 2, 2, 3, 3, 26571871260611] (by decide)
  · rw [residue_spec 1913174730763993 5 51 (1913174730763993-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 1913174730763993)^(((1913174730763993 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1913174730763993 5 51 ((1913174730763993-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 1913174730763993)^(((1913174730763993 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1913174730763993 5 51 ((1913174730763993-1)/3) (by decide)]
      decide +kernel
    have h26571871260611 : ((5 : ℕ) : ZMod 1913174730763993)^(((1913174730763993 : ℕ)-1)/26571871260611) ≠ 1 := by
      rw [residue_spec 1913174730763993 5 51 ((1913174730763993-1)/26571871260611) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_26571871260611, h26571871260611⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_279483899781921846589163 : Nat.Prime 279483899781921846589163 := by
  apply certificate 279483899781921846589163 5 [2, 13, 1459, 3851, 1913174730763993] (by decide)
  · rw [residue_spec 279483899781921846589163 5 78 (279483899781921846589163-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 279483899781921846589163)^(((279483899781921846589163 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 279483899781921846589163 5 78 ((279483899781921846589163-1)/2) (by decide)]
      decide +kernel
    have h13 : ((5 : ℕ) : ZMod 279483899781921846589163)^(((279483899781921846589163 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 279483899781921846589163 5 78 ((279483899781921846589163-1)/13) (by decide)]
      decide +kernel
    have h1459 : ((5 : ℕ) : ZMod 279483899781921846589163)^(((279483899781921846589163 : ℕ)-1)/1459) ≠ 1 := by
      rw [residue_spec 279483899781921846589163 5 78 ((279483899781921846589163-1)/1459) (by decide)]
      decide +kernel
    have h3851 : ((5 : ℕ) : ZMod 279483899781921846589163)^(((279483899781921846589163 : ℕ)-1)/3851) ≠ 1 := by
      rw [residue_spec 279483899781921846589163 5 78 ((279483899781921846589163-1)/3851) (by decide)]
      decide +kernel
    have h1913174730763993 : ((5 : ℕ) : ZMod 279483899781921846589163)^(((279483899781921846589163 : ℕ)-1)/1913174730763993) ≠ 1 := by
      rw [residue_spec 279483899781921846589163 5 78 ((279483899781921846589163-1)/1913174730763993) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_1459, h1459⟩, ⟨⟨prime_3851, h3851⟩, ⟨⟨prime_1913174730763993, h1913174730763993⟩, trivial⟩⟩⟩⟩⟩

theorem prime_3912774596946905852248283 : Nat.Prime 3912774596946905852248283 := by
  apply certificate 3912774596946905852248283 2 [2, 7, 279483899781921846589163] (by decide)
  · rw [residue_spec 3912774596946905852248283 2 82 (3912774596946905852248283-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 3912774596946905852248283)^(((3912774596946905852248283 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3912774596946905852248283 2 82 ((3912774596946905852248283-1)/2) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 3912774596946905852248283)^(((3912774596946905852248283 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 3912774596946905852248283 2 82 ((3912774596946905852248283-1)/7) (by decide)]
      decide +kernel
    have h279483899781921846589163 : ((2 : ℕ) : ZMod 3912774596946905852248283)^(((3912774596946905852248283 : ℕ)-1)/279483899781921846589163) ≠ 1 := by
      rw [residue_spec 3912774596946905852248283 2 82 ((3912774596946905852248283-1)/279483899781921846589163) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_279483899781921846589163, h279483899781921846589163⟩, trivial⟩⟩⟩
end Erdos396EightOffsets
