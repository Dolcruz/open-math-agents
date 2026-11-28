import Row396P6

namespace Erdos396EightOffsets

theorem prime_33889 : Nat.Prime 33889 := by
  apply certificate 33889 13 [2, 2, 2, 2, 2, 3, 353] (by decide)
  · rw [residue_spec 33889 13 16 (33889-1) (by decide)]
    decide +kernel
  · have h2 : ((13 : ℕ) : ZMod 33889)^(((33889 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 33889 13 16 ((33889-1)/2) (by decide)]
      decide +kernel
    have h3 : ((13 : ℕ) : ZMod 33889)^(((33889 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 33889 13 16 ((33889-1)/3) (by decide)]
      decide +kernel
    have h353 : ((13 : ℕ) : ZMod 33889)^(((33889 : ℕ)-1)/353) ≠ 1 := by
      rw [residue_spec 33889 13 16 ((33889-1)/353) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_353, h353⟩, trivial⟩⟩⟩⟩⟩⟩⟩

theorem prime_62165710489 : Nat.Prime 62165710489 := by
  apply certificate 62165710489 17 [2, 2, 2, 3, 7, 61, 179, 33889] (by decide)
  · rw [residue_spec 62165710489 17 36 (62165710489-1) (by decide)]
    decide +kernel
  · have h2 : ((17 : ℕ) : ZMod 62165710489)^(((62165710489 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 62165710489 17 36 ((62165710489-1)/2) (by decide)]
      decide +kernel
    have h3 : ((17 : ℕ) : ZMod 62165710489)^(((62165710489 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 62165710489 17 36 ((62165710489-1)/3) (by decide)]
      decide +kernel
    have h7 : ((17 : ℕ) : ZMod 62165710489)^(((62165710489 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 62165710489 17 36 ((62165710489-1)/7) (by decide)]
      decide +kernel
    have h61 : ((17 : ℕ) : ZMod 62165710489)^(((62165710489 : ℕ)-1)/61) ≠ 1 := by
      rw [residue_spec 62165710489 17 36 ((62165710489-1)/61) (by decide)]
      decide +kernel
    have h179 : ((17 : ℕ) : ZMod 62165710489)^(((62165710489 : ℕ)-1)/179) ≠ 1 := by
      rw [residue_spec 62165710489 17 36 ((62165710489-1)/179) (by decide)]
      decide +kernel
    have h33889 : ((17 : ℕ) : ZMod 62165710489)^(((62165710489 : ℕ)-1)/33889) ≠ 1 := by
      rw [residue_spec 62165710489 17 36 ((62165710489-1)/33889) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_61, h61⟩, ⟨⟨prime_179, h179⟩, ⟨⟨prime_33889, h33889⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_4621 : Nat.Prime 4621 := by
  apply certificate 4621 2 [2, 2, 3, 5, 7, 11] (by decide)
  · rw [residue_spec 4621 2 13 (4621-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 4621)^(((4621 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 4621 2 13 ((4621-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 4621)^(((4621 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 4621 2 13 ((4621-1)/3) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 4621)^(((4621 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 4621 2 13 ((4621-1)/5) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 4621)^(((4621 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 4621 2 13 ((4621-1)/7) (by decide)]
      decide +kernel
    have h11 : ((2 : ℕ) : ZMod 4621)^(((4621 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 4621 2 13 ((4621-1)/11) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_11, h11⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_19381 : Nat.Prime 19381 := by
  apply certificate 19381 7 [2, 2, 3, 5, 17, 19] (by decide)
  · rw [residue_spec 19381 7 15 (19381-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 19381)^(((19381 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 19381 7 15 ((19381-1)/2) (by decide)]
      decide +kernel
    have h3 : ((7 : ℕ) : ZMod 19381)^(((19381 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 19381 7 15 ((19381-1)/3) (by decide)]
      decide +kernel
    have h5 : ((7 : ℕ) : ZMod 19381)^(((19381 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 19381 7 15 ((19381-1)/5) (by decide)]
      decide +kernel
    have h17 : ((7 : ℕ) : ZMod 19381)^(((19381 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 19381 7 15 ((19381-1)/17) (by decide)]
      decide +kernel
    have h19 : ((7 : ℕ) : ZMod 19381)^(((19381 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 19381 7 15 ((19381-1)/19) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_19, h19⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_1007813 : Nat.Prime 1007813 := by
  apply certificate 1007813 2 [2, 2, 13, 19381] (by decide)
  · rw [residue_spec 1007813 2 20 (1007813-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 1007813)^(((1007813 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1007813 2 20 ((1007813-1)/2) (by decide)]
      decide +kernel
    have h13 : ((2 : ℕ) : ZMod 1007813)^(((1007813 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 1007813 2 20 ((1007813-1)/13) (by decide)]
      decide +kernel
    have h19381 : ((2 : ℕ) : ZMod 1007813)^(((1007813 : ℕ)-1)/19381) ≠ 1 := by
      rw [residue_spec 1007813 2 20 ((1007813-1)/19381) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_19381, h19381⟩, trivial⟩⟩⟩⟩

theorem prime_530909841523 : Nat.Prime 530909841523 := by
  apply certificate 530909841523 3 [2, 3, 19, 4621, 1007813] (by decide)
  · rw [residue_spec 530909841523 3 39 (530909841523-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 530909841523)^(((530909841523 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 530909841523 3 39 ((530909841523-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 530909841523)^(((530909841523 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 530909841523 3 39 ((530909841523-1)/3) (by decide)]
      decide +kernel
    have h19 : ((3 : ℕ) : ZMod 530909841523)^(((530909841523 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 530909841523 3 39 ((530909841523-1)/19) (by decide)]
      decide +kernel
    have h4621 : ((3 : ℕ) : ZMod 530909841523)^(((530909841523 : ℕ)-1)/4621) ≠ 1 := by
      rw [residue_spec 530909841523 3 39 ((530909841523-1)/4621) (by decide)]
      decide +kernel
    have h1007813 : ((3 : ℕ) : ZMod 530909841523)^(((530909841523 : ℕ)-1)/1007813) ≠ 1 := by
      rw [residue_spec 530909841523 3 39 ((530909841523-1)/1007813) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_4621, h4621⟩, ⟨⟨prime_1007813, h1007813⟩, trivial⟩⟩⟩⟩⟩

theorem prime_2801 : Nat.Prime 2801 := by
  apply certificate 2801 3 [2, 2, 2, 2, 5, 5, 7] (by decide)
  · rw [residue_spec 2801 3 12 (2801-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 2801)^(((2801 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2801 3 12 ((2801-1)/2) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 2801)^(((2801 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 2801 3 12 ((2801-1)/5) (by decide)]
      decide +kernel
    have h7 : ((3 : ℕ) : ZMod 2801)^(((2801 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 2801 3 12 ((2801-1)/7) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, trivial⟩⟩⟩⟩⟩⟩⟩

theorem prime_683 : Nat.Prime 683 := by
  apply certificate 683 5 [2, 11, 31] (by decide)
  · rw [residue_spec 683 5 10 (683-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 683)^(((683 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 683 5 10 ((683-1)/2) (by decide)]
      decide +kernel
    have h11 : ((5 : ℕ) : ZMod 683)^(((683 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 683 5 10 ((683-1)/11) (by decide)]
      decide +kernel
    have h31 : ((5 : ℕ) : ZMod 683)^(((683 : ℕ)-1)/31) ≠ 1 := by
      rw [residue_spec 683 5 10 ((683-1)/31) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_31, h31⟩, trivial⟩⟩⟩

theorem prime_1129 : Nat.Prime 1129 := by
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

theorem prime_236057443697 : Nat.Prime 236057443697 := by
  apply certificate 236057443697 3 [2, 2, 2, 2, 19, 19, 53, 683, 1129] (by decide)
  · rw [residue_spec 236057443697 3 38 (236057443697-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 236057443697)^(((236057443697 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 236057443697 3 38 ((236057443697-1)/2) (by decide)]
      decide +kernel
    have h19 : ((3 : ℕ) : ZMod 236057443697)^(((236057443697 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 236057443697 3 38 ((236057443697-1)/19) (by decide)]
      decide +kernel
    have h53 : ((3 : ℕ) : ZMod 236057443697)^(((236057443697 : ℕ)-1)/53) ≠ 1 := by
      rw [residue_spec 236057443697 3 38 ((236057443697-1)/53) (by decide)]
      decide +kernel
    have h683 : ((3 : ℕ) : ZMod 236057443697)^(((236057443697 : ℕ)-1)/683) ≠ 1 := by
      rw [residue_spec 236057443697 3 38 ((236057443697-1)/683) (by decide)]
      decide +kernel
    have h1129 : ((3 : ℕ) : ZMod 236057443697)^(((236057443697 : ℕ)-1)/1129) ≠ 1 := by
      rw [residue_spec 236057443697 3 38 ((236057443697-1)/1129) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_53, h53⟩, ⟨⟨prime_683, h683⟩, ⟨⟨prime_1129, h1129⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_50024835044712580427 : Nat.Prime 50024835044712580427 := by
  apply certificate 50024835044712580427 2 [2, 11, 19, 181, 2801, 236057443697] (by decide)
  · rw [residue_spec 50024835044712580427 2 66 (50024835044712580427-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 50024835044712580427)^(((50024835044712580427 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 50024835044712580427 2 66 ((50024835044712580427-1)/2) (by decide)]
      decide +kernel
    have h11 : ((2 : ℕ) : ZMod 50024835044712580427)^(((50024835044712580427 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 50024835044712580427 2 66 ((50024835044712580427-1)/11) (by decide)]
      decide +kernel
    have h19 : ((2 : ℕ) : ZMod 50024835044712580427)^(((50024835044712580427 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 50024835044712580427 2 66 ((50024835044712580427-1)/19) (by decide)]
      decide +kernel
    have h181 : ((2 : ℕ) : ZMod 50024835044712580427)^(((50024835044712580427 : ℕ)-1)/181) ≠ 1 := by
      rw [residue_spec 50024835044712580427 2 66 ((50024835044712580427-1)/181) (by decide)]
      decide +kernel
    have h2801 : ((2 : ℕ) : ZMod 50024835044712580427)^(((50024835044712580427 : ℕ)-1)/2801) ≠ 1 := by
      rw [residue_spec 50024835044712580427 2 66 ((50024835044712580427-1)/2801) (by decide)]
      decide +kernel
    have h236057443697 : ((2 : ℕ) : ZMod 50024835044712580427)^(((50024835044712580427 : ℕ)-1)/236057443697) ≠ 1 := by
      rw [residue_spec 50024835044712580427 2 66 ((50024835044712580427-1)/236057443697) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_181, h181⟩, ⟨⟨prime_2801, h2801⟩, ⟨⟨prime_236057443697, h236057443697⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_3299 : Nat.Prime 3299 := by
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

theorem prime_6599 : Nat.Prime 6599 := by
  apply certificate 6599 13 [2, 3299] (by decide)
  · rw [residue_spec 6599 13 13 (6599-1) (by decide)]
    decide +kernel
  · have h2 : ((13 : ℕ) : ZMod 6599)^(((6599 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 6599 13 13 ((6599-1)/2) (by decide)]
      decide +kernel
    have h3299 : ((13 : ℕ) : ZMod 6599)^(((6599 : ℕ)-1)/3299) ≠ 1 := by
      rw [residue_spec 6599 13 13 ((6599-1)/3299) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3299, h3299⟩, trivial⟩⟩

theorem prime_1039279 : Nat.Prime 1039279 := by
  apply certificate 1039279 3 [2, 3, 17, 23, 443] (by decide)
  · rw [residue_spec 1039279 3 20 (1039279-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 1039279)^(((1039279 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1039279 3 20 ((1039279-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 1039279)^(((1039279 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1039279 3 20 ((1039279-1)/3) (by decide)]
      decide +kernel
    have h17 : ((3 : ℕ) : ZMod 1039279)^(((1039279 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 1039279 3 20 ((1039279-1)/17) (by decide)]
      decide +kernel
    have h23 : ((3 : ℕ) : ZMod 1039279)^(((1039279 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 1039279 3 20 ((1039279-1)/23) (by decide)]
      decide +kernel
    have h443 : ((3 : ℕ) : ZMod 1039279)^(((1039279 : ℕ)-1)/443) ≠ 1 := by
      rw [residue_spec 1039279 3 20 ((1039279-1)/443) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_23, h23⟩, ⟨⟨prime_443, h443⟩, trivial⟩⟩⟩⟩⟩

theorem prime_68909 : Nat.Prime 68909 := by
  apply certificate 68909 2 [2, 2, 7, 23, 107] (by decide)
  · rw [residue_spec 68909 2 17 (68909-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 68909)^(((68909 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 68909 2 17 ((68909-1)/2) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 68909)^(((68909 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 68909 2 17 ((68909-1)/7) (by decide)]
      decide +kernel
    have h23 : ((2 : ℕ) : ZMod 68909)^(((68909 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 68909 2 17 ((68909-1)/23) (by decide)]
      decide +kernel
    have h107 : ((2 : ℕ) : ZMod 68909)^(((68909 : ℕ)-1)/107) ≠ 1 := by
      rw [residue_spec 68909 2 17 ((68909-1)/107) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_23, h23⟩, ⟨⟨prime_107, h107⟩, trivial⟩⟩⟩⟩⟩

theorem prime_271 : Nat.Prime 271 := by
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

theorem prime_11383 : Nat.Prime 11383 := by
  apply certificate 11383 5 [2, 3, 7, 271] (by decide)
  · rw [residue_spec 11383 5 14 (11383-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 11383)^(((11383 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 11383 5 14 ((11383-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 11383)^(((11383 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 11383 5 14 ((11383-1)/3) (by decide)]
      decide +kernel
    have h7 : ((5 : ℕ) : ZMod 11383)^(((11383 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 11383 5 14 ((11383-1)/7) (by decide)]
      decide +kernel
    have h271 : ((5 : ℕ) : ZMod 11383)^(((11383 : ℕ)-1)/271) ≠ 1 := by
      rw [residue_spec 11383 5 14 ((11383-1)/271) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_271, h271⟩, trivial⟩⟩⟩⟩

theorem prime_45533 : Nat.Prime 45533 := by
  apply certificate 45533 2 [2, 2, 11383] (by decide)
  · rw [residue_spec 45533 2 16 (45533-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 45533)^(((45533 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 45533 2 16 ((45533-1)/2) (by decide)]
      decide +kernel
    have h11383 : ((2 : ℕ) : ZMod 45533)^(((45533 : ℕ)-1)/11383) ≠ 1 := by
      rw [residue_spec 45533 2 16 ((45533-1)/11383) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_11383, h11383⟩, trivial⟩⟩⟩

theorem prime_13043506412514653 : Nat.Prime 13043506412514653 := by
  apply certificate 13043506412514653 2 [2, 2, 1039279, 68909, 45533] (by decide)
  · rw [residue_spec 13043506412514653 2 54 (13043506412514653-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 13043506412514653)^(((13043506412514653 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 13043506412514653 2 54 ((13043506412514653-1)/2) (by decide)]
      decide +kernel
    have h1039279 : ((2 : ℕ) : ZMod 13043506412514653)^(((13043506412514653 : ℕ)-1)/1039279) ≠ 1 := by
      rw [residue_spec 13043506412514653 2 54 ((13043506412514653-1)/1039279) (by decide)]
      decide +kernel
    have h68909 : ((2 : ℕ) : ZMod 13043506412514653)^(((13043506412514653 : ℕ)-1)/68909) ≠ 1 := by
      rw [residue_spec 13043506412514653 2 54 ((13043506412514653-1)/68909) (by decide)]
      decide +kernel
    have h45533 : ((2 : ℕ) : ZMod 13043506412514653)^(((13043506412514653 : ℕ)-1)/45533) ≠ 1 := by
      rw [residue_spec 13043506412514653 2 54 ((13043506412514653-1)/45533) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_1039279, h1039279⟩, ⟨⟨prime_68909, h68909⟩, ⟨⟨prime_45533, h45533⟩, trivial⟩⟩⟩⟩⟩

theorem prime_18075560751398680980871 : Nat.Prime 18075560751398680980871 := by
  apply certificate 18075560751398680980871 6 [2, 3, 5, 7, 6599, 13043506412514653] (by decide)
  · rw [residue_spec 18075560751398680980871 6 74 (18075560751398680980871-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 18075560751398680980871)^(((18075560751398680980871 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 18075560751398680980871 6 74 ((18075560751398680980871-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 18075560751398680980871)^(((18075560751398680980871 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 18075560751398680980871 6 74 ((18075560751398680980871-1)/3) (by decide)]
      decide +kernel
    have h5 : ((6 : ℕ) : ZMod 18075560751398680980871)^(((18075560751398680980871 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 18075560751398680980871 6 74 ((18075560751398680980871-1)/5) (by decide)]
      decide +kernel
    have h7 : ((6 : ℕ) : ZMod 18075560751398680980871)^(((18075560751398680980871 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 18075560751398680980871 6 74 ((18075560751398680980871-1)/7) (by decide)]
      decide +kernel
    have h6599 : ((6 : ℕ) : ZMod 18075560751398680980871)^(((18075560751398680980871 : ℕ)-1)/6599) ≠ 1 := by
      rw [residue_spec 18075560751398680980871 6 74 ((18075560751398680980871-1)/6599) (by decide)]
      decide +kernel
    have h13043506412514653 : ((6 : ℕ) : ZMod 18075560751398680980871)^(((18075560751398680980871 : ℕ)-1)/13043506412514653) ≠ 1 := by
      rw [residue_spec 18075560751398680980871 6 74 ((18075560751398680980871-1)/13043506412514653) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_6599, h6599⟩, ⟨⟨prime_13043506412514653, h13043506412514653⟩, trivial⟩⟩⟩⟩⟩⟩


end Erdos396EightOffsets
