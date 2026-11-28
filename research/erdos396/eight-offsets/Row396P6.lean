import Row396P5

namespace Erdos396EightOffsets

theorem prime_2593 : Nat.Prime 2593 := by
  apply certificate 2593 7 [2, 2, 2, 2, 2, 3, 3, 3, 3] (by decide)
  · rw [residue_spec 2593 7 12 (2593-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 2593)^(((2593 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2593 7 12 ((2593-1)/2) (by decide)]
      decide +kernel
    have h3 : ((7 : ℕ) : ZMod 2593)^(((2593 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 2593 7 12 ((2593-1)/3) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_838576201 : Nat.Prime 838576201 := by
  apply certificate 838576201 17 [2, 2, 2, 3, 5, 5, 7, 7, 11, 2593] (by decide)
  · rw [residue_spec 838576201 17 30 (838576201-1) (by decide)]
    decide +kernel
  · have h2 : ((17 : ℕ) : ZMod 838576201)^(((838576201 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 838576201 17 30 ((838576201-1)/2) (by decide)]
      decide +kernel
    have h3 : ((17 : ℕ) : ZMod 838576201)^(((838576201 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 838576201 17 30 ((838576201-1)/3) (by decide)]
      decide +kernel
    have h5 : ((17 : ℕ) : ZMod 838576201)^(((838576201 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 838576201 17 30 ((838576201-1)/5) (by decide)]
      decide +kernel
    have h7 : ((17 : ℕ) : ZMod 838576201)^(((838576201 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 838576201 17 30 ((838576201-1)/7) (by decide)]
      decide +kernel
    have h11 : ((17 : ℕ) : ZMod 838576201)^(((838576201 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 838576201 17 30 ((838576201-1)/11) (by decide)]
      decide +kernel
    have h2593 : ((17 : ℕ) : ZMod 838576201)^(((838576201 : ℕ)-1)/2593) ≠ 1 := by
      rw [residue_spec 838576201 17 30 ((838576201-1)/2593) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_2593, h2593⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_277 : Nat.Prime 277 := by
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

theorem prime_193 : Nat.Prime 193 := by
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

theorem prime_3089 : Nat.Prime 3089 := by
  apply certificate 3089 3 [2, 2, 2, 2, 193] (by decide)
  · rw [residue_spec 3089 3 12 (3089-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 3089)^(((3089 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3089 3 12 ((3089-1)/2) (by decide)]
      decide +kernel
    have h193 : ((3 : ℕ) : ZMod 3089)^(((3089 : ℕ)-1)/193) ≠ 1 := by
      rw [residue_spec 3089 3 12 ((3089-1)/193) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_193, h193⟩, trivial⟩⟩⟩⟩⟩

theorem prime_55603 : Nat.Prime 55603 := by
  apply certificate 55603 2 [2, 3, 3, 3089] (by decide)
  · rw [residue_spec 55603 2 16 (55603-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 55603)^(((55603 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 55603 2 16 ((55603-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 55603)^(((55603 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 55603 2 16 ((55603-1)/3) (by decide)]
      decide +kernel
    have h3089 : ((2 : ℕ) : ZMod 55603)^(((55603 : ℕ)-1)/3089) ≠ 1 := by
      rw [residue_spec 55603 2 16 ((55603-1)/3089) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3089, h3089⟩, trivial⟩⟩⟩⟩

theorem prime_2542413257171 : Nat.Prime 2542413257171 := by
  apply certificate 2542413257171 2 [2, 5, 17, 277, 971, 55603] (by decide)
  · rw [residue_spec 2542413257171 2 42 (2542413257171-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 2542413257171)^(((2542413257171 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2542413257171 2 42 ((2542413257171-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 2542413257171)^(((2542413257171 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 2542413257171 2 42 ((2542413257171-1)/5) (by decide)]
      decide +kernel
    have h17 : ((2 : ℕ) : ZMod 2542413257171)^(((2542413257171 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 2542413257171 2 42 ((2542413257171-1)/17) (by decide)]
      decide +kernel
    have h277 : ((2 : ℕ) : ZMod 2542413257171)^(((2542413257171 : ℕ)-1)/277) ≠ 1 := by
      rw [residue_spec 2542413257171 2 42 ((2542413257171-1)/277) (by decide)]
      decide +kernel
    have h971 : ((2 : ℕ) : ZMod 2542413257171)^(((2542413257171 : ℕ)-1)/971) ≠ 1 := by
      rw [residue_spec 2542413257171 2 42 ((2542413257171-1)/971) (by decide)]
      decide +kernel
    have h55603 : ((2 : ℕ) : ZMod 2542413257171)^(((2542413257171 : ℕ)-1)/55603) ≠ 1 := by
      rw [residue_spec 2542413257171 2 42 ((2542413257171-1)/55603) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_277, h277⟩, ⟨⟨prime_971, h971⟩, ⟨⟨prime_55603, h55603⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_345385174592419896354103 : Nat.Prime 345385174592419896354103 := by
  apply certificate 345385174592419896354103 3 [2, 3, 3, 3, 3, 838576201, 2542413257171] (by decide)
  · rw [residue_spec 345385174592419896354103 3 79 (345385174592419896354103-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 345385174592419896354103)^(((345385174592419896354103 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 345385174592419896354103 3 79 ((345385174592419896354103-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 345385174592419896354103)^(((345385174592419896354103 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 345385174592419896354103 3 79 ((345385174592419896354103-1)/3) (by decide)]
      decide +kernel
    have h838576201 : ((3 : ℕ) : ZMod 345385174592419896354103)^(((345385174592419896354103 : ℕ)-1)/838576201) ≠ 1 := by
      rw [residue_spec 345385174592419896354103 3 79 ((345385174592419896354103-1)/838576201) (by decide)]
      decide +kernel
    have h2542413257171 : ((3 : ℕ) : ZMod 345385174592419896354103)^(((345385174592419896354103 : ℕ)-1)/2542413257171) ≠ 1 := by
      rw [residue_spec 345385174592419896354103 3 79 ((345385174592419896354103-1)/2542413257171) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_838576201, h838576201⟩, ⟨⟨prime_2542413257171, h2542413257171⟩, trivial⟩⟩⟩⟩⟩⟩⟩

theorem prime_459362282207918462150956991 : Nat.Prime 459362282207918462150956991 := by
  apply certificate 459362282207918462150956991 14 [2, 5, 7, 19, 345385174592419896354103] (by decide)
  · rw [residue_spec 459362282207918462150956991 14 89 (459362282207918462150956991-1) (by decide)]
    decide +kernel
  · have h2 : ((14 : ℕ) : ZMod 459362282207918462150956991)^(((459362282207918462150956991 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 459362282207918462150956991 14 89 ((459362282207918462150956991-1)/2) (by decide)]
      decide +kernel
    have h5 : ((14 : ℕ) : ZMod 459362282207918462150956991)^(((459362282207918462150956991 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 459362282207918462150956991 14 89 ((459362282207918462150956991-1)/5) (by decide)]
      decide +kernel
    have h7 : ((14 : ℕ) : ZMod 459362282207918462150956991)^(((459362282207918462150956991 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 459362282207918462150956991 14 89 ((459362282207918462150956991-1)/7) (by decide)]
      decide +kernel
    have h19 : ((14 : ℕ) : ZMod 459362282207918462150956991)^(((459362282207918462150956991 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 459362282207918462150956991 14 89 ((459362282207918462150956991-1)/19) (by decide)]
      decide +kernel
    have h345385174592419896354103 : ((14 : ℕ) : ZMod 459362282207918462150956991)^(((459362282207918462150956991 : ℕ)-1)/345385174592419896354103) ≠ 1 := by
      rw [residue_spec 459362282207918462150956991 14 89 ((459362282207918462150956991-1)/345385174592419896354103) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_345385174592419896354103, h345385174592419896354103⟩, trivial⟩⟩⟩⟩⟩

theorem prime_251 : Nat.Prime 251 := by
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

theorem prime_33581 : Nat.Prime 33581 := by
  apply certificate 33581 2 [2, 2, 5, 23, 73] (by decide)
  · rw [residue_spec 33581 2 16 (33581-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 33581)^(((33581 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 33581 2 16 ((33581-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 33581)^(((33581 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 33581 2 16 ((33581-1)/5) (by decide)]
      decide +kernel
    have h23 : ((2 : ℕ) : ZMod 33581)^(((33581 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 33581 2 16 ((33581-1)/23) (by decide)]
      decide +kernel
    have h73 : ((2 : ℕ) : ZMod 33581)^(((33581 : ℕ)-1)/73) ≠ 1 := by
      rw [residue_spec 33581 2 16 ((33581-1)/73) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_23, h23⟩, ⟨⟨prime_73, h73⟩, trivial⟩⟩⟩⟩⟩

theorem prime_181 : Nat.Prime 181 := by
  apply certificate 181 2 [2, 2, 3, 3, 5] (by decide)
  · rw [residue_spec 181 2 8 (181-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 181)^(((181 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 181 2 8 ((181-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 181)^(((181 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 181 2 8 ((181-1)/3) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 181)^(((181 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 181 2 8 ((181-1)/5) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, trivial⟩⟩⟩⟩⟩

theorem prime_416837933 : Nat.Prime 416837933 := by
  apply certificate 416837933 2 [2, 2, 7, 181, 233, 353] (by decide)
  · rw [residue_spec 416837933 2 29 (416837933-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 416837933)^(((416837933 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 416837933 2 29 ((416837933-1)/2) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 416837933)^(((416837933 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 416837933 2 29 ((416837933-1)/7) (by decide)]
      decide +kernel
    have h181 : ((2 : ℕ) : ZMod 416837933)^(((416837933 : ℕ)-1)/181) ≠ 1 := by
      rw [residue_spec 416837933 2 29 ((416837933-1)/181) (by decide)]
      decide +kernel
    have h233 : ((2 : ℕ) : ZMod 416837933)^(((416837933 : ℕ)-1)/233) ≠ 1 := by
      rw [residue_spec 416837933 2 29 ((416837933-1)/233) (by decide)]
      decide +kernel
    have h353 : ((2 : ℕ) : ZMod 416837933)^(((416837933 : ℕ)-1)/353) ≠ 1 := by
      rw [residue_spec 416837933 2 29 ((416837933-1)/353) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_181, h181⟩, ⟨⟨prime_233, h233⟩, ⟨⟨prime_353, h353⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_801989 : Nat.Prime 801989 := by
  apply certificate 801989 2 [2, 2, 11, 11, 1657] (by decide)
  · rw [residue_spec 801989 2 20 (801989-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 801989)^(((801989 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 801989 2 20 ((801989-1)/2) (by decide)]
      decide +kernel
    have h11 : ((2 : ℕ) : ZMod 801989)^(((801989 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 801989 2 20 ((801989-1)/11) (by decide)]
      decide +kernel
    have h1657 : ((2 : ℕ) : ZMod 801989)^(((801989 : ℕ)-1)/1657) ≠ 1 := by
      rw [residue_spec 801989 2 20 ((801989-1)/1657) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_1657, h1657⟩, trivial⟩⟩⟩⟩⟩

theorem prime_1481 : Nat.Prime 1481 := by
  apply certificate 1481 3 [2, 2, 2, 5, 37] (by decide)
  · rw [residue_spec 1481 3 11 (1481-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 1481)^(((1481 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1481 3 11 ((1481-1)/2) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 1481)^(((1481 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 1481 3 11 ((1481-1)/5) (by decide)]
      decide +kernel
    have h37 : ((3 : ℕ) : ZMod 1481)^(((1481 : ℕ)-1)/37) ≠ 1 := by
      rw [residue_spec 1481 3 11 ((1481-1)/37) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_37, h37⟩, trivial⟩⟩⟩⟩⟩

theorem prime_6623033 : Nat.Prime 6623033 := by
  apply certificate 6623033 3 [2, 2, 2, 13, 43, 1481] (by decide)
  · rw [residue_spec 6623033 3 23 (6623033-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 6623033)^(((6623033 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 6623033 3 23 ((6623033-1)/2) (by decide)]
      decide +kernel
    have h13 : ((3 : ℕ) : ZMod 6623033)^(((6623033 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 6623033 3 23 ((6623033-1)/13) (by decide)]
      decide +kernel
    have h43 : ((3 : ℕ) : ZMod 6623033)^(((6623033 : ℕ)-1)/43) ≠ 1 := by
      rw [residue_spec 6623033 3 23 ((6623033-1)/43) (by decide)]
      decide +kernel
    have h1481 : ((3 : ℕ) : ZMod 6623033)^(((6623033 : ℕ)-1)/1481) ≠ 1 := by
      rw [residue_spec 6623033 3 23 ((6623033-1)/1481) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_43, h43⟩, ⟨⟨prime_1481, h1481⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_658638351966989 : Nat.Prime 658638351966989 := by
  apply certificate 658638351966989 2 [2, 2, 31, 801989, 6623033] (by decide)
  · rw [residue_spec 658638351966989 2 50 (658638351966989-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 658638351966989)^(((658638351966989 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 658638351966989 2 50 ((658638351966989-1)/2) (by decide)]
      decide +kernel
    have h31 : ((2 : ℕ) : ZMod 658638351966989)^(((658638351966989 : ℕ)-1)/31) ≠ 1 := by
      rw [residue_spec 658638351966989 2 50 ((658638351966989-1)/31) (by decide)]
      decide +kernel
    have h801989 : ((2 : ℕ) : ZMod 658638351966989)^(((658638351966989 : ℕ)-1)/801989) ≠ 1 := by
      rw [residue_spec 658638351966989 2 50 ((658638351966989-1)/801989) (by decide)]
      decide +kernel
    have h6623033 : ((2 : ℕ) : ZMod 658638351966989)^(((658638351966989 : ℕ)-1)/6623033) ≠ 1 := by
      rw [residue_spec 658638351966989 2 50 ((658638351966989-1)/6623033) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_31, h31⟩, ⟨⟨prime_801989, h801989⟩, ⟨⟨prime_6623033, h6623033⟩, trivial⟩⟩⟩⟩⟩

theorem prime_222153330563102710592060086218913 : Nat.Prime 222153330563102710592060086218913 := by
  apply certificate 222153330563102710592060086218913 5 [2, 2, 2, 2, 2, 3, 251, 33581, 416837933, 658638351966989] (by decide)
  · rw [residue_spec 222153330563102710592060086218913 5 108 (222153330563102710592060086218913-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 222153330563102710592060086218913)^(((222153330563102710592060086218913 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 222153330563102710592060086218913 5 108 ((222153330563102710592060086218913-1)/2) (by decide)]
      decide +kernel
    have h3 : ((5 : ℕ) : ZMod 222153330563102710592060086218913)^(((222153330563102710592060086218913 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 222153330563102710592060086218913 5 108 ((222153330563102710592060086218913-1)/3) (by decide)]
      decide +kernel
    have h251 : ((5 : ℕ) : ZMod 222153330563102710592060086218913)^(((222153330563102710592060086218913 : ℕ)-1)/251) ≠ 1 := by
      rw [residue_spec 222153330563102710592060086218913 5 108 ((222153330563102710592060086218913-1)/251) (by decide)]
      decide +kernel
    have h33581 : ((5 : ℕ) : ZMod 222153330563102710592060086218913)^(((222153330563102710592060086218913 : ℕ)-1)/33581) ≠ 1 := by
      rw [residue_spec 222153330563102710592060086218913 5 108 ((222153330563102710592060086218913-1)/33581) (by decide)]
      decide +kernel
    have h416837933 : ((5 : ℕ) : ZMod 222153330563102710592060086218913)^(((222153330563102710592060086218913 : ℕ)-1)/416837933) ≠ 1 := by
      rw [residue_spec 222153330563102710592060086218913 5 108 ((222153330563102710592060086218913-1)/416837933) (by decide)]
      decide +kernel
    have h658638351966989 : ((5 : ℕ) : ZMod 222153330563102710592060086218913)^(((222153330563102710592060086218913 : ℕ)-1)/658638351966989) ≠ 1 := by
      rw [residue_spec 222153330563102710592060086218913 5 108 ((222153330563102710592060086218913-1)/658638351966989) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_251, h251⟩, ⟨⟨prime_33581, h33581⟩, ⟨⟨prime_416837933, h416837933⟩, ⟨⟨prime_658638351966989, h658638351966989⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩


end Erdos396EightOffsets
