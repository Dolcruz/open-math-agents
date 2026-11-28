import Base396

namespace Erdos396EightOffsets

theorem prime_2 : Nat.Prime 2 := by norm_num

theorem prime_7 : Nat.Prime 7 := by norm_num

theorem prime_11 : Nat.Prime 11 := by norm_num

theorem prime_89 : Nat.Prime 89 := by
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

theorem prime_17 : Nat.Prime 17 := by
  apply certificate 17 3 [2, 2, 2, 2] (by decide)
  · rw [residue_spec 17 3 5 (17-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 17)^(((17 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 17 3 5 ((17-1)/2) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, trivial⟩⟩⟩⟩

theorem prime_137 : Nat.Prime 137 := by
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

theorem prime_3 : Nat.Prime 3 := by norm_num

theorem prime_5 : Nat.Prime 5 := by norm_num

theorem prime_19 : Nat.Prime 19 := by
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

theorem prime_31 : Nat.Prime 31 := by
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

theorem prime_7069 : Nat.Prime 7069 := by
  apply certificate 7069 2 [2, 2, 3, 19, 31] (by decide)
  · rw [residue_spec 7069 2 13 (7069-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 7069)^(((7069 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 7069 2 13 ((7069-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 7069)^(((7069 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 7069 2 13 ((7069-1)/3) (by decide)]
      decide +kernel
    have h19 : ((2 : ℕ) : ZMod 7069)^(((7069 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 7069 2 13 ((7069-1)/19) (by decide)]
      decide +kernel
    have h31 : ((2 : ℕ) : ZMod 7069)^(((7069 : ℕ)-1)/31) ≠ 1 := by
      rw [residue_spec 7069 2 13 ((7069-1)/31) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_31, h31⟩, trivial⟩⟩⟩⟩⟩

theorem prime_41 : Nat.Prime 41 := by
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

theorem prime_29 : Nat.Prime 29 := by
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

theorem prime_59 : Nat.Prime 59 := by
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

theorem prime_1889 : Nat.Prime 1889 := by
  apply certificate 1889 3 [2, 2, 2, 2, 2, 59] (by decide)
  · rw [residue_spec 1889 3 11 (1889-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 1889)^(((1889 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1889 3 11 ((1889-1)/2) (by decide)]
      decide +kernel
    have h59 : ((3 : ℕ) : ZMod 1889)^(((1889 : ℕ)-1)/59) ≠ 1 := by
      rw [residue_spec 1889 3 11 ((1889-1)/59) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_59, h59⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_774491 : Nat.Prime 774491 := by
  apply certificate 774491 2 [2, 5, 41, 1889] (by decide)
  · rw [residue_spec 774491 2 20 (774491-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 774491)^(((774491 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 774491 2 20 ((774491-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 774491)^(((774491 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 774491 2 20 ((774491-1)/5) (by decide)]
      decide +kernel
    have h41 : ((2 : ℕ) : ZMod 774491)^(((774491 : ℕ)-1)/41) ≠ 1 := by
      rw [residue_spec 774491 2 20 ((774491-1)/41) (by decide)]
      decide +kernel
    have h1889 : ((2 : ℕ) : ZMod 774491)^(((774491 : ℕ)-1)/1889) ≠ 1 := by
      rw [residue_spec 774491 2 20 ((774491-1)/1889) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_41, h41⟩, ⟨⟨prime_1889, h1889⟩, trivial⟩⟩⟩⟩

theorem prime_24783713 : Nat.Prime 24783713 := by
  apply certificate 24783713 3 [2, 2, 2, 2, 2, 774491] (by decide)
  · rw [residue_spec 24783713 3 25 (24783713-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 24783713)^(((24783713 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 24783713 3 25 ((24783713-1)/2) (by decide)]
      decide +kernel
    have h774491 : ((3 : ℕ) : ZMod 24783713)^(((24783713 : ℕ)-1)/774491) ≠ 1 := by
      rw [residue_spec 24783713 3 25 ((24783713-1)/774491) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_774491, h774491⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_1536590207 : Nat.Prime 1536590207 := by
  apply certificate 1536590207 5 [2, 31, 24783713] (by decide)
  · rw [residue_spec 1536590207 5 31 (1536590207-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 1536590207)^(((1536590207 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1536590207 5 31 ((1536590207-1)/2) (by decide)]
      decide +kernel
    have h31 : ((5 : ℕ) : ZMod 1536590207)^(((1536590207 : ℕ)-1)/31) ≠ 1 := by
      rw [residue_spec 1536590207 5 31 ((1536590207-1)/31) (by decide)]
      decide +kernel
    have h24783713 : ((5 : ℕ) : ZMod 1536590207)^(((1536590207 : ℕ)-1)/24783713) ≠ 1 := by
      rw [residue_spec 1536590207 5 31 ((1536590207-1)/24783713) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_31, h31⟩, ⟨⟨prime_24783713, h24783713⟩, trivial⟩⟩⟩

theorem prime_21724312346567 : Nat.Prime 21724312346567 := by
  apply certificate 21724312346567 5 [2, 7069, 1536590207] (by decide)
  · rw [residue_spec 21724312346567 5 45 (21724312346567-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 21724312346567)^(((21724312346567 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 21724312346567 5 45 ((21724312346567-1)/2) (by decide)]
      decide +kernel
    have h7069 : ((5 : ℕ) : ZMod 21724312346567)^(((21724312346567 : ℕ)-1)/7069) ≠ 1 := by
      rw [residue_spec 21724312346567 5 45 ((21724312346567-1)/7069) (by decide)]
      decide +kernel
    have h1536590207 : ((5 : ℕ) : ZMod 21724312346567)^(((21724312346567 : ℕ)-1)/1536590207) ≠ 1 := by
      rw [residue_spec 21724312346567 5 45 ((21724312346567-1)/1536590207) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7069, h7069⟩, ⟨⟨prime_1536590207, h1536590207⟩, trivial⟩⟩⟩

theorem prime_13 : Nat.Prime 13 := by norm_num

theorem prime_1871 : Nat.Prime 1871 := by
  apply certificate 1871 14 [2, 5, 11, 17] (by decide)
  · rw [residue_spec 1871 14 11 (1871-1) (by decide)]
    decide +kernel
  · have h2 : ((14 : ℕ) : ZMod 1871)^(((1871 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1871 14 11 ((1871-1)/2) (by decide)]
      decide +kernel
    have h5 : ((14 : ℕ) : ZMod 1871)^(((1871 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 1871 14 11 ((1871-1)/5) (by decide)]
      decide +kernel
    have h11 : ((14 : ℕ) : ZMod 1871)^(((1871 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 1871 14 11 ((1871-1)/11) (by decide)]
      decide +kernel
    have h17 : ((14 : ℕ) : ZMod 1871)^(((1871 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 1871 14 11 ((1871-1)/17) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_17, h17⟩, trivial⟩⟩⟩⟩

theorem prime_48647 : Nat.Prime 48647 := by
  apply certificate 48647 5 [2, 13, 1871] (by decide)
  · rw [residue_spec 48647 5 16 (48647-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 48647)^(((48647 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 48647 5 16 ((48647-1)/2) (by decide)]
      decide +kernel
    have h13 : ((5 : ℕ) : ZMod 48647)^(((48647 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 48647 5 16 ((48647-1)/13) (by decide)]
      decide +kernel
    have h1871 : ((5 : ℕ) : ZMod 48647)^(((48647 : ℕ)-1)/1871) ≠ 1 := by
      rw [residue_spec 48647 5 16 ((48647-1)/1871) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_1871, h1871⟩, trivial⟩⟩⟩

theorem prime_953 : Nat.Prime 953 := by
  apply certificate 953 3 [2, 2, 2, 7, 17] (by decide)
  · rw [residue_spec 953 3 10 (953-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 953)^(((953 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 953 3 10 ((953-1)/2) (by decide)]
      decide +kernel
    have h7 : ((3 : ℕ) : ZMod 953)^(((953 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 953 3 10 ((953-1)/7) (by decide)]
      decide +kernel
    have h17 : ((3 : ℕ) : ZMod 953)^(((953 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 953 3 10 ((953-1)/17) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_17, h17⟩, trivial⟩⟩⟩⟩⟩

theorem prime_1907 : Nat.Prime 1907 := by
  apply certificate 1907 2 [2, 953] (by decide)
  · rw [residue_spec 1907 2 11 (1907-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 1907)^(((1907 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1907 2 11 ((1907-1)/2) (by decide)]
      decide +kernel
    have h953 : ((2 : ℕ) : ZMod 1907)^(((1907 : ℕ)-1)/953) ≠ 1 := by
      rw [residue_spec 1907 2 11 ((1907-1)/953) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_953, h953⟩, trivial⟩⟩

theorem prime_320377 : Nat.Prime 320377 := by
  apply certificate 320377 5 [2, 2, 2, 3, 7, 1907] (by decide)
  · rw [residue_spec 320377 5 19 (320377-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 320377)^(((320377 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 320377 5 19 ((320377-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 320377)^(((320377 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 320377 5 19 ((320377-1)/3) (by decide)]
      decide +kernel
    have h7 : ((5 : ℕ) : ZMod 320377)^(((320377 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 320377 5 19 ((320377-1)/7) (by decide)]
      decide +kernel
    have h1907 : ((5 : ℕ) : ZMod 320377)^(((320377 : ℕ)-1)/1907) ≠ 1 := by
      rw [residue_spec 320377 5 19 ((320377-1)/1907) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_1907, h1907⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_31170759839 : Nat.Prime 31170759839 := by
  apply certificate 31170759839 7 [2, 48647, 320377] (by decide)
  · rw [residue_spec 31170759839 7 35 (31170759839-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 31170759839)^(((31170759839 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 31170759839 7 35 ((31170759839-1)/2) (by decide)]
      decide +kernel
    have h48647 : ((7 : ℕ) : ZMod 31170759839)^(((31170759839 : ℕ)-1)/48647) ≠ 1 := by
      rw [residue_spec 31170759839 7 35 ((31170759839-1)/48647) (by decide)]
      decide +kernel
    have h320377 : ((7 : ℕ) : ZMod 31170759839)^(((31170759839 : ℕ)-1)/320377) ≠ 1 := by
      rw [residue_spec 31170759839 7 35 ((31170759839-1)/320377) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_48647, h48647⟩, ⟨⟨prime_320377, h320377⟩, trivial⟩⟩⟩

theorem prime_8125959873867149917472557 : Nat.Prime 8125959873867149917472557 := by
  apply certificate 8125959873867149917472557 2 [2, 2, 3, 21724312346567, 31170759839] (by decide)
  · rw [residue_spec 8125959873867149917472557 2 83 (8125959873867149917472557-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 8125959873867149917472557)^(((8125959873867149917472557 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 8125959873867149917472557 2 83 ((8125959873867149917472557-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 8125959873867149917472557)^(((8125959873867149917472557 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 8125959873867149917472557 2 83 ((8125959873867149917472557-1)/3) (by decide)]
      decide +kernel
    have h21724312346567 : ((2 : ℕ) : ZMod 8125959873867149917472557)^(((8125959873867149917472557 : ℕ)-1)/21724312346567) ≠ 1 := by
      rw [residue_spec 8125959873867149917472557 2 83 ((8125959873867149917472557-1)/21724312346567) (by decide)]
      decide +kernel
    have h31170759839 : ((2 : ℕ) : ZMod 8125959873867149917472557)^(((8125959873867149917472557 : ℕ)-1)/31170759839) ≠ 1 := by
      rw [residue_spec 8125959873867149917472557 2 83 ((8125959873867149917472557-1)/31170759839) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_21724312346567, h21724312346567⟩, ⟨⟨prime_31170759839, h31170759839⟩, trivial⟩⟩⟩⟩⟩

theorem prime_243778796216014497524176711 : Nat.Prime 243778796216014497524176711 := by
  apply certificate 243778796216014497524176711 11 [2, 3, 5, 8125959873867149917472557] (by decide)
  · rw [residue_spec 243778796216014497524176711 11 88 (243778796216014497524176711-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 243778796216014497524176711)^(((243778796216014497524176711 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 243778796216014497524176711 11 88 ((243778796216014497524176711-1)/2) (by decide)]
      decide +kernel
    have h3 : ((11 : ℕ) : ZMod 243778796216014497524176711)^(((243778796216014497524176711 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 243778796216014497524176711 11 88 ((243778796216014497524176711-1)/3) (by decide)]
      decide +kernel
    have h5 : ((11 : ℕ) : ZMod 243778796216014497524176711)^(((243778796216014497524176711 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 243778796216014497524176711 11 88 ((243778796216014497524176711-1)/5) (by decide)]
      decide +kernel
    have h8125959873867149917472557 : ((11 : ℕ) : ZMod 243778796216014497524176711)^(((243778796216014497524176711 : ℕ)-1)/8125959873867149917472557) ≠ 1 := by
      rw [residue_spec 243778796216014497524176711 11 88 ((243778796216014497524176711-1)/8125959873867149917472557) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_8125959873867149917472557, h8125959873867149917472557⟩, trivial⟩⟩⟩⟩

theorem prime_457748808788327174320092142132343 : Nat.Prime 457748808788327174320092142132343 := by
  apply certificate 457748808788327174320092142132343 5 [2, 7, 11, 89, 137, 243778796216014497524176711] (by decide)
  · rw [residue_spec 457748808788327174320092142132343 5 109 (457748808788327174320092142132343-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 457748808788327174320092142132343)^(((457748808788327174320092142132343 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 457748808788327174320092142132343 5 109 ((457748808788327174320092142132343-1)/2) (by decide)]
      decide +kernel
    have h7 : ((5 : ℕ) : ZMod 457748808788327174320092142132343)^(((457748808788327174320092142132343 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 457748808788327174320092142132343 5 109 ((457748808788327174320092142132343-1)/7) (by decide)]
      decide +kernel
    have h11 : ((5 : ℕ) : ZMod 457748808788327174320092142132343)^(((457748808788327174320092142132343 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 457748808788327174320092142132343 5 109 ((457748808788327174320092142132343-1)/11) (by decide)]
      decide +kernel
    have h89 : ((5 : ℕ) : ZMod 457748808788327174320092142132343)^(((457748808788327174320092142132343 : ℕ)-1)/89) ≠ 1 := by
      rw [residue_spec 457748808788327174320092142132343 5 109 ((457748808788327174320092142132343-1)/89) (by decide)]
      decide +kernel
    have h137 : ((5 : ℕ) : ZMod 457748808788327174320092142132343)^(((457748808788327174320092142132343 : ℕ)-1)/137) ≠ 1 := by
      rw [residue_spec 457748808788327174320092142132343 5 109 ((457748808788327174320092142132343-1)/137) (by decide)]
      decide +kernel
    have h243778796216014497524176711 : ((5 : ℕ) : ZMod 457748808788327174320092142132343)^(((457748808788327174320092142132343 : ℕ)-1)/243778796216014497524176711) ≠ 1 := by
      rw [residue_spec 457748808788327174320092142132343 5 109 ((457748808788327174320092142132343-1)/243778796216014497524176711) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_89, h89⟩, ⟨⟨prime_137, h137⟩, ⟨⟨prime_243778796216014497524176711, h243778796216014497524176711⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_23 : Nat.Prime 23 := by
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

theorem prime_47 : Nat.Prime 47 := by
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

theorem prime_283 : Nat.Prime 283 := by
  apply certificate 283 3 [2, 3, 47] (by decide)
  · rw [residue_spec 283 3 9 (283-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 283)^(((283 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 283 3 9 ((283-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 283)^(((283 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 283 3 9 ((283-1)/3) (by decide)]
      decide +kernel
    have h47 : ((3 : ℕ) : ZMod 283)^(((283 : ℕ)-1)/47) ≠ 1 := by
      rw [residue_spec 283 3 9 ((283-1)/47) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_47, h47⟩, trivial⟩⟩⟩

theorem prime_25471 : Nat.Prime 25471 := by
  apply certificate 25471 6 [2, 3, 3, 5, 283] (by decide)
  · rw [residue_spec 25471 6 15 (25471-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 25471)^(((25471 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 25471 6 15 ((25471-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 25471)^(((25471 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 25471 6 15 ((25471-1)/3) (by decide)]
      decide +kernel
    have h5 : ((6 : ℕ) : ZMod 25471)^(((25471 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 25471 6 15 ((25471-1)/5) (by decide)]
      decide +kernel
    have h283 : ((6 : ℕ) : ZMod 25471)^(((25471 : ℕ)-1)/283) ≠ 1 := by
      rw [residue_spec 25471 6 15 ((25471-1)/283) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_283, h283⟩, trivial⟩⟩⟩⟩⟩

theorem prime_3464057 : Nat.Prime 3464057 := by
  apply certificate 3464057 3 [2, 2, 2, 17, 25471] (by decide)
  · rw [residue_spec 3464057 3 22 (3464057-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 3464057)^(((3464057 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3464057 3 22 ((3464057-1)/2) (by decide)]
      decide +kernel
    have h17 : ((3 : ℕ) : ZMod 3464057)^(((3464057 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 3464057 3 22 ((3464057-1)/17) (by decide)]
      decide +kernel
    have h25471 : ((3 : ℕ) : ZMod 3464057)^(((3464057 : ℕ)-1)/25471) ≠ 1 := by
      rw [residue_spec 3464057 3 22 ((3464057-1)/25471) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_25471, h25471⟩, trivial⟩⟩⟩⟩⟩

theorem prime_37 : Nat.Prime 37 := by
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

theorem prime_83 : Nat.Prime 83 := by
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

theorem prime_67 : Nat.Prime 67 := by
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

theorem prime_269 : Nat.Prime 269 := by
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

theorem prime_53 : Nat.Prime 53 := by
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

theorem prime_107 : Nat.Prime 107 := by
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

theorem prime_3853 : Nat.Prime 3853 := by
  apply certificate 3853 2 [2, 2, 3, 3, 107] (by decide)
  · rw [residue_spec 3853 2 12 (3853-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 3853)^(((3853 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3853 2 12 ((3853-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 3853)^(((3853 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 3853 2 12 ((3853-1)/3) (by decide)]
      decide +kernel
    have h107 : ((2 : ℕ) : ZMod 3853)^(((3853 : ℕ)-1)/107) ≠ 1 := by
      rw [residue_spec 3853 2 12 ((3853-1)/107) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_107, h107⟩, trivial⟩⟩⟩⟩⟩

theorem prime_1958903731 : Nat.Prime 1958903731 := by
  apply certificate 1958903731 3 [2, 3, 3, 3, 5, 7, 269, 3853] (by decide)
  · rw [residue_spec 1958903731 3 31 (1958903731-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 1958903731)^(((1958903731 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1958903731 3 31 ((1958903731-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 1958903731)^(((1958903731 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1958903731 3 31 ((1958903731-1)/3) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 1958903731)^(((1958903731 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 1958903731 3 31 ((1958903731-1)/5) (by decide)]
      decide +kernel
    have h7 : ((3 : ℕ) : ZMod 1958903731)^(((1958903731 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 1958903731 3 31 ((1958903731-1)/7) (by decide)]
      decide +kernel
    have h269 : ((3 : ℕ) : ZMod 1958903731)^(((1958903731 : ℕ)-1)/269) ≠ 1 := by
      rw [residue_spec 1958903731 3 31 ((1958903731-1)/269) (by decide)]
      decide +kernel
    have h3853 : ((3 : ℕ) : ZMod 1958903731)^(((1958903731 : ℕ)-1)/3853) ≠ 1 := by
      rw [residue_spec 1958903731 3 31 ((1958903731-1)/3853) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_269, h269⟩, ⟨⟨prime_3853, h3853⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_233 : Nat.Prime 233 := by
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

theorem prime_113 : Nat.Prime 113 := by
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

theorem prime_227 : Nat.Prime 227 := by
  apply certificate 227 2 [2, 113] (by decide)
  · rw [residue_spec 227 2 8 (227-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 227)^(((227 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 227 2 8 ((227-1)/2) (by decide)]
      decide +kernel
    have h113 : ((2 : ℕ) : ZMod 227)^(((227 : ℕ)-1)/113) ≠ 1 := by
      rw [residue_spec 227 2 8 ((227-1)/113) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_113, h113⟩, trivial⟩⟩

theorem prime_281 : Nat.Prime 281 := by
  apply certificate 281 3 [2, 2, 2, 5, 7] (by decide)
  · rw [residue_spec 281 3 9 (281-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 281)^(((281 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 281 3 9 ((281-1)/2) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 281)^(((281 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 281 3 9 ((281-1)/5) (by decide)]
      decide +kernel
    have h7 : ((3 : ℕ) : ZMod 281)^(((281 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 281 3 9 ((281-1)/7) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, trivial⟩⟩⟩⟩⟩

theorem prime_42737291 : Nat.Prime 42737291 := by
  apply certificate 42737291 2 [2, 5, 67, 227, 281] (by decide)
  · rw [residue_spec 42737291 2 26 (42737291-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 42737291)^(((42737291 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 42737291 2 26 ((42737291-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 42737291)^(((42737291 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 42737291 2 26 ((42737291-1)/5) (by decide)]
      decide +kernel
    have h67 : ((2 : ℕ) : ZMod 42737291)^(((42737291 : ℕ)-1)/67) ≠ 1 := by
      rw [residue_spec 42737291 2 26 ((42737291-1)/67) (by decide)]
      decide +kernel
    have h227 : ((2 : ℕ) : ZMod 42737291)^(((42737291 : ℕ)-1)/227) ≠ 1 := by
      rw [residue_spec 42737291 2 26 ((42737291-1)/227) (by decide)]
      decide +kernel
    have h281 : ((2 : ℕ) : ZMod 42737291)^(((42737291 : ℕ)-1)/281) ≠ 1 := by
      rw [residue_spec 42737291 2 26 ((42737291-1)/281) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_67, h67⟩, ⟨⟨prime_227, h227⟩, ⟨⟨prime_281, h281⟩, trivial⟩⟩⟩⟩⟩

theorem prime_39831155213 : Nat.Prime 39831155213 := by
  apply certificate 39831155213 2 [2, 2, 233, 42737291] (by decide)
  · rw [residue_spec 39831155213 2 36 (39831155213-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 39831155213)^(((39831155213 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 39831155213 2 36 ((39831155213-1)/2) (by decide)]
      decide +kernel
    have h233 : ((2 : ℕ) : ZMod 39831155213)^(((39831155213 : ℕ)-1)/233) ≠ 1 := by
      rw [residue_spec 39831155213 2 36 ((39831155213-1)/233) (by decide)]
      decide +kernel
    have h42737291 : ((2 : ℕ) : ZMod 39831155213)^(((39831155213 : ℕ)-1)/42737291) ≠ 1 := by
      rw [residue_spec 39831155213 2 36 ((39831155213-1)/42737291) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_233, h233⟩, ⟨⟨prime_42737291, h42737291⟩, trivial⟩⟩⟩⟩

theorem prime_8626175962844010871964869 : Nat.Prime 8626175962844010871964869 := by
  apply certificate 8626175962844010871964869 2 [2, 2, 3, 3, 37, 83, 1958903731, 39831155213] (by decide)
  · rw [residue_spec 8626175962844010871964869 2 83 (8626175962844010871964869-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 8626175962844010871964869)^(((8626175962844010871964869 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 8626175962844010871964869 2 83 ((8626175962844010871964869-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 8626175962844010871964869)^(((8626175962844010871964869 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 8626175962844010871964869 2 83 ((8626175962844010871964869-1)/3) (by decide)]
      decide +kernel
    have h37 : ((2 : ℕ) : ZMod 8626175962844010871964869)^(((8626175962844010871964869 : ℕ)-1)/37) ≠ 1 := by
      rw [residue_spec 8626175962844010871964869 2 83 ((8626175962844010871964869-1)/37) (by decide)]
      decide +kernel
    have h83 : ((2 : ℕ) : ZMod 8626175962844010871964869)^(((8626175962844010871964869 : ℕ)-1)/83) ≠ 1 := by
      rw [residue_spec 8626175962844010871964869 2 83 ((8626175962844010871964869-1)/83) (by decide)]
      decide +kernel
    have h1958903731 : ((2 : ℕ) : ZMod 8626175962844010871964869)^(((8626175962844010871964869 : ℕ)-1)/1958903731) ≠ 1 := by
      rw [residue_spec 8626175962844010871964869 2 83 ((8626175962844010871964869-1)/1958903731) (by decide)]
      decide +kernel
    have h39831155213 : ((2 : ℕ) : ZMod 8626175962844010871964869)^(((8626175962844010871964869 : ℕ)-1)/39831155213) ≠ 1 := by
      rw [residue_spec 8626175962844010871964869 2 83 ((8626175962844010871964869-1)/39831155213) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_37, h37⟩, ⟨⟨prime_83, h83⟩, ⟨⟨prime_1958903731, h1958903731⟩, ⟨⟨prime_39831155213, h39831155213⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_717157565455716858458544197124793 : Nat.Prime 717157565455716858458544197124793 := by
  apply certificate 717157565455716858458544197124793 19 [2, 2, 2, 3, 3464057, 8626175962844010871964869] (by decide)
  · rw [residue_spec 717157565455716858458544197124793 19 110 (717157565455716858458544197124793-1) (by decide)]
    decide +kernel
  · have h2 : ((19 : ℕ) : ZMod 717157565455716858458544197124793)^(((717157565455716858458544197124793 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 717157565455716858458544197124793 19 110 ((717157565455716858458544197124793-1)/2) (by decide)]
      decide +kernel
    have h3 : ((19 : ℕ) : ZMod 717157565455716858458544197124793)^(((717157565455716858458544197124793 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 717157565455716858458544197124793 19 110 ((717157565455716858458544197124793-1)/3) (by decide)]
      decide +kernel
    have h3464057 : ((19 : ℕ) : ZMod 717157565455716858458544197124793)^(((717157565455716858458544197124793 : ℕ)-1)/3464057) ≠ 1 := by
      rw [residue_spec 717157565455716858458544197124793 19 110 ((717157565455716858458544197124793-1)/3464057) (by decide)]
      decide +kernel
    have h8626175962844010871964869 : ((19 : ℕ) : ZMod 717157565455716858458544197124793)^(((717157565455716858458544197124793 : ℕ)-1)/8626175962844010871964869) ≠ 1 := by
      rw [residue_spec 717157565455716858458544197124793 19 110 ((717157565455716858458544197124793-1)/8626175962844010871964869) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3464057, h3464057⟩, ⟨⟨prime_8626175962844010871964869, h8626175962844010871964869⟩, trivial⟩⟩⟩⟩⟩⟩


end Erdos396EightOffsets
