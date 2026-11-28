import Row396P1

namespace Erdos396EightOffsets

theorem prime_419 : Nat.Prime 419 := by
  apply certificate 419 2 [2, 11, 19] (by decide)
  · rw [residue_spec 419 2 9 (419-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 419)^(((419 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 419 2 9 ((419-1)/2) (by decide)]
      decide +kernel
    have h11 : ((2 : ℕ) : ZMod 419)^(((419 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 419 2 9 ((419-1)/11) (by decide)]
      decide +kernel
    have h19 : ((2 : ℕ) : ZMod 419)^(((419 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 419 2 9 ((419-1)/19) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_19, h19⟩, trivial⟩⟩⟩

theorem prime_127 : Nat.Prime 127 := by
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

theorem prime_6841 : Nat.Prime 6841 := by
  apply certificate 6841 22 [2, 2, 2, 3, 3, 5, 19] (by decide)
  · rw [residue_spec 6841 22 13 (6841-1) (by decide)]
    decide +kernel
  · have h2 : ((22 : ℕ) : ZMod 6841)^(((6841 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 6841 22 13 ((6841-1)/2) (by decide)]
      decide +kernel
    have h3 : ((22 : ℕ) : ZMod 6841)^(((6841 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 6841 22 13 ((6841-1)/3) (by decide)]
      decide +kernel
    have h5 : ((22 : ℕ) : ZMod 6841)^(((6841 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 6841 22 13 ((6841-1)/5) (by decide)]
      decide +kernel
    have h19 : ((22 : ℕ) : ZMod 6841)^(((6841 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 6841 22 13 ((6841-1)/19) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_19, h19⟩, trivial⟩⟩⟩⟩⟩⟩⟩

theorem prime_34752281 : Nat.Prime 34752281 := by
  apply certificate 34752281 6 [2, 2, 2, 5, 127, 6841] (by decide)
  · rw [residue_spec 34752281 6 26 (34752281-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 34752281)^(((34752281 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 34752281 6 26 ((34752281-1)/2) (by decide)]
      decide +kernel
    have h5 : ((6 : ℕ) : ZMod 34752281)^(((34752281 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 34752281 6 26 ((34752281-1)/5) (by decide)]
      decide +kernel
    have h127 : ((6 : ℕ) : ZMod 34752281)^(((34752281 : ℕ)-1)/127) ≠ 1 := by
      rw [residue_spec 34752281 6 26 ((34752281-1)/127) (by decide)]
      decide +kernel
    have h6841 : ((6 : ℕ) : ZMod 34752281)^(((34752281 : ℕ)-1)/6841) ≠ 1 := by
      rw [residue_spec 34752281 6 26 ((34752281-1)/6841) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_127, h127⟩, ⟨⟨prime_6841, h6841⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_101 : Nat.Prime 101 := by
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

theorem prime_607 : Nat.Prime 607 := by
  apply certificate 607 3 [2, 3, 101] (by decide)
  · rw [residue_spec 607 3 10 (607-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 607)^(((607 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 607 3 10 ((607-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 607)^(((607 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 607 3 10 ((607-1)/3) (by decide)]
      decide +kernel
    have h101 : ((3 : ℕ) : ZMod 607)^(((607 : ℕ)-1)/101) ≠ 1 := by
      rw [residue_spec 607 3 10 ((607-1)/101) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_101, h101⟩, trivial⟩⟩⟩

theorem prime_491 : Nat.Prime 491 := by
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

theorem prime_157 : Nat.Prime 157 := by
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

theorem prime_53381 : Nat.Prime 53381 := by
  apply certificate 53381 2 [2, 2, 5, 17, 157] (by decide)
  · rw [residue_spec 53381 2 16 (53381-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 53381)^(((53381 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 53381 2 16 ((53381-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 53381)^(((53381 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 53381 2 16 ((53381-1)/5) (by decide)]
      decide +kernel
    have h17 : ((2 : ℕ) : ZMod 53381)^(((53381 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 53381 2 16 ((53381-1)/17) (by decide)]
      decide +kernel
    have h157 : ((2 : ℕ) : ZMod 53381)^(((53381 : ℕ)-1)/157) ≠ 1 := by
      rw [residue_spec 53381 2 16 ((53381-1)/157) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_157, h157⟩, trivial⟩⟩⟩⟩⟩

theorem prime_13314716069 : Nat.Prime 13314716069 := by
  apply certificate 13314716069 2 [2, 2, 127, 491, 53381] (by decide)
  · rw [residue_spec 13314716069 2 34 (13314716069-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 13314716069)^(((13314716069 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 13314716069 2 34 ((13314716069-1)/2) (by decide)]
      decide +kernel
    have h127 : ((2 : ℕ) : ZMod 13314716069)^(((13314716069 : ℕ)-1)/127) ≠ 1 := by
      rw [residue_spec 13314716069 2 34 ((13314716069-1)/127) (by decide)]
      decide +kernel
    have h491 : ((2 : ℕ) : ZMod 13314716069)^(((13314716069 : ℕ)-1)/491) ≠ 1 := by
      rw [residue_spec 13314716069 2 34 ((13314716069-1)/491) (by decide)]
      decide +kernel
    have h53381 : ((2 : ℕ) : ZMod 13314716069)^(((13314716069 : ℕ)-1)/53381) ≠ 1 := by
      rw [residue_spec 13314716069 2 34 ((13314716069-1)/53381) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_127, h127⟩, ⟨⟨prime_491, h491⟩, ⟨⟨prime_53381, h53381⟩, trivial⟩⟩⟩⟩⟩

theorem prime_1713390922623197 : Nat.Prime 1713390922623197 := by
  apply certificate 1713390922623197 3 [2, 2, 53, 607, 13314716069] (by decide)
  · rw [residue_spec 1713390922623197 3 51 (1713390922623197-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 1713390922623197)^(((1713390922623197 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1713390922623197 3 51 ((1713390922623197-1)/2) (by decide)]
      decide +kernel
    have h53 : ((3 : ℕ) : ZMod 1713390922623197)^(((1713390922623197 : ℕ)-1)/53) ≠ 1 := by
      rw [residue_spec 1713390922623197 3 51 ((1713390922623197-1)/53) (by decide)]
      decide +kernel
    have h607 : ((3 : ℕ) : ZMod 1713390922623197)^(((1713390922623197 : ℕ)-1)/607) ≠ 1 := by
      rw [residue_spec 1713390922623197 3 51 ((1713390922623197-1)/607) (by decide)]
      decide +kernel
    have h13314716069 : ((3 : ℕ) : ZMod 1713390922623197)^(((1713390922623197 : ℕ)-1)/13314716069) ≠ 1 := by
      rw [residue_spec 1713390922623197 3 51 ((1713390922623197-1)/13314716069) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_53, h53⟩, ⟨⟨prime_607, h607⟩, ⟨⟨prime_13314716069, h13314716069⟩, trivial⟩⟩⟩⟩⟩

theorem prime_113940496354442600501 : Nat.Prime 113940496354442600501 := by
  apply certificate 113940496354442600501 2 [2, 2, 5, 5, 5, 7, 19, 1713390922623197] (by decide)
  · rw [residue_spec 113940496354442600501 2 67 (113940496354442600501-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 113940496354442600501)^(((113940496354442600501 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 113940496354442600501 2 67 ((113940496354442600501-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 113940496354442600501)^(((113940496354442600501 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 113940496354442600501 2 67 ((113940496354442600501-1)/5) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 113940496354442600501)^(((113940496354442600501 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 113940496354442600501 2 67 ((113940496354442600501-1)/7) (by decide)]
      decide +kernel
    have h19 : ((2 : ℕ) : ZMod 113940496354442600501)^(((113940496354442600501 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 113940496354442600501 2 67 ((113940496354442600501-1)/19) (by decide)]
      decide +kernel
    have h1713390922623197 : ((2 : ℕ) : ZMod 113940496354442600501)^(((113940496354442600501 : ℕ)-1)/1713390922623197) ≠ 1 := by
      rw [residue_spec 113940496354442600501 2 67 ((113940496354442600501-1)/1713390922623197) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_1713390922623197, h1713390922623197⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_23758152879534389105888956687 : Nat.Prime 23758152879534389105888956687 := by
  apply certificate 23758152879534389105888956687 3 [2, 3, 34752281, 113940496354442600501] (by decide)
  · rw [residue_spec 23758152879534389105888956687 3 95 (23758152879534389105888956687-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 23758152879534389105888956687)^(((23758152879534389105888956687 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 23758152879534389105888956687 3 95 ((23758152879534389105888956687-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 23758152879534389105888956687)^(((23758152879534389105888956687 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 23758152879534389105888956687 3 95 ((23758152879534389105888956687-1)/3) (by decide)]
      decide +kernel
    have h34752281 : ((3 : ℕ) : ZMod 23758152879534389105888956687)^(((23758152879534389105888956687 : ℕ)-1)/34752281) ≠ 1 := by
      rw [residue_spec 23758152879534389105888956687 3 95 ((23758152879534389105888956687-1)/34752281) (by decide)]
      decide +kernel
    have h113940496354442600501 : ((3 : ℕ) : ZMod 23758152879534389105888956687)^(((23758152879534389105888956687 : ℕ)-1)/113940496354442600501) ≠ 1 := by
      rw [residue_spec 23758152879534389105888956687 3 95 ((23758152879534389105888956687-1)/113940496354442600501) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_34752281, h34752281⟩, ⟨⟨prime_113940496354442600501, h113940496354442600501⟩, trivial⟩⟩⟩⟩

theorem prime_358367978034896725273229022666709 : Nat.Prime 358367978034896725273229022666709 := by
  apply certificate 358367978034896725273229022666709 2 [2, 2, 3, 3, 419, 23758152879534389105888956687] (by decide)
  · rw [residue_spec 358367978034896725273229022666709 2 109 (358367978034896725273229022666709-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 358367978034896725273229022666709)^(((358367978034896725273229022666709 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 358367978034896725273229022666709 2 109 ((358367978034896725273229022666709-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 358367978034896725273229022666709)^(((358367978034896725273229022666709 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 358367978034896725273229022666709 2 109 ((358367978034896725273229022666709-1)/3) (by decide)]
      decide +kernel
    have h419 : ((2 : ℕ) : ZMod 358367978034896725273229022666709)^(((358367978034896725273229022666709 : ℕ)-1)/419) ≠ 1 := by
      rw [residue_spec 358367978034896725273229022666709 2 109 ((358367978034896725273229022666709-1)/419) (by decide)]
      decide +kernel
    have h23758152879534389105888956687 : ((2 : ℕ) : ZMod 358367978034896725273229022666709)^(((358367978034896725273229022666709 : ℕ)-1)/23758152879534389105888956687) ≠ 1 := by
      rw [residue_spec 358367978034896725273229022666709 2 109 ((358367978034896725273229022666709-1)/23758152879534389105888956687) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_419, h419⟩, ⟨⟨prime_23758152879534389105888956687, h23758152879534389105888956687⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_809 : Nat.Prime 809 := by
  apply certificate 809 3 [2, 2, 2, 101] (by decide)
  · rw [residue_spec 809 3 10 (809-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 809)^(((809 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 809 3 10 ((809-1)/2) (by decide)]
      decide +kernel
    have h101 : ((3 : ℕ) : ZMod 809)^(((809 : ℕ)-1)/101) ≠ 1 := by
      rw [residue_spec 809 3 10 ((809-1)/101) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_101, h101⟩, trivial⟩⟩⟩⟩

theorem prime_1619 : Nat.Prime 1619 := by
  apply certificate 1619 2 [2, 809] (by decide)
  · rw [residue_spec 1619 2 11 (1619-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 1619)^(((1619 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1619 2 11 ((1619-1)/2) (by decide)]
      decide +kernel
    have h809 : ((2 : ℕ) : ZMod 1619)^(((1619 : ℕ)-1)/809) ≠ 1 := by
      rw [residue_spec 1619 2 11 ((1619-1)/809) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_809, h809⟩, trivial⟩⟩

theorem prime_61 : Nat.Prime 61 := by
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

theorem prime_367 : Nat.Prime 367 := by
  apply certificate 367 6 [2, 3, 61] (by decide)
  · rw [residue_spec 367 6 9 (367-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 367)^(((367 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 367 6 9 ((367-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 367)^(((367 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 367 6 9 ((367-1)/3) (by decide)]
      decide +kernel
    have h61 : ((6 : ℕ) : ZMod 367)^(((367 : ℕ)-1)/61) ≠ 1 := by
      rw [residue_spec 367 6 9 ((367-1)/61) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_61, h61⟩, trivial⟩⟩⟩

theorem prime_855722891 : Nat.Prime 855722891 := by
  apply certificate 855722891 2 [2, 5, 11, 11, 41, 47, 367] (by decide)
  · rw [residue_spec 855722891 2 30 (855722891-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 855722891)^(((855722891 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 855722891 2 30 ((855722891-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 855722891)^(((855722891 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 855722891 2 30 ((855722891-1)/5) (by decide)]
      decide +kernel
    have h11 : ((2 : ℕ) : ZMod 855722891)^(((855722891 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 855722891 2 30 ((855722891-1)/11) (by decide)]
      decide +kernel
    have h41 : ((2 : ℕ) : ZMod 855722891)^(((855722891 : ℕ)-1)/41) ≠ 1 := by
      rw [residue_spec 855722891 2 30 ((855722891-1)/41) (by decide)]
      decide +kernel
    have h47 : ((2 : ℕ) : ZMod 855722891)^(((855722891 : ℕ)-1)/47) ≠ 1 := by
      rw [residue_spec 855722891 2 30 ((855722891-1)/47) (by decide)]
      decide +kernel
    have h367 : ((2 : ℕ) : ZMod 855722891)^(((855722891 : ℕ)-1)/367) ≠ 1 := by
      rw [residue_spec 855722891 2 30 ((855722891-1)/367) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_41, h41⟩, ⟨⟨prime_47, h47⟩, ⟨⟨prime_367, h367⟩, trivial⟩⟩⟩⟩⟩⟩⟩

theorem prime_436418674411 : Nat.Prime 436418674411 := by
  apply certificate 436418674411 3 [2, 3, 5, 17, 855722891] (by decide)
  · rw [residue_spec 436418674411 3 39 (436418674411-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 436418674411)^(((436418674411 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 436418674411 3 39 ((436418674411-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 436418674411)^(((436418674411 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 436418674411 3 39 ((436418674411-1)/3) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 436418674411)^(((436418674411 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 436418674411 3 39 ((436418674411-1)/5) (by decide)]
      decide +kernel
    have h17 : ((3 : ℕ) : ZMod 436418674411)^(((436418674411 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 436418674411 3 39 ((436418674411-1)/17) (by decide)]
      decide +kernel
    have h855722891 : ((3 : ℕ) : ZMod 436418674411)^(((436418674411 : ℕ)-1)/855722891) ≠ 1 := by
      rw [residue_spec 436418674411 3 39 ((436418674411-1)/855722891) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_855722891, h855722891⟩, trivial⟩⟩⟩⟩⟩

theorem prime_1657 : Nat.Prime 1657 := by
  apply certificate 1657 11 [2, 2, 2, 3, 3, 23] (by decide)
  · rw [residue_spec 1657 11 11 (1657-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 1657)^(((1657 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1657 11 11 ((1657-1)/2) (by decide)]
      decide +kernel
    have h3 : ((11 : ℕ) : ZMod 1657)^(((1657 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1657 11 11 ((1657-1)/3) (by decide)]
      decide +kernel
    have h23 : ((11 : ℕ) : ZMod 1657)^(((1657 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 1657 11 11 ((1657-1)/23) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_23, h23⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_5867 : Nat.Prime 5867 := by
  apply certificate 5867 5 [2, 7, 419] (by decide)
  · rw [residue_spec 5867 5 13 (5867-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 5867)^(((5867 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 5867 5 13 ((5867-1)/2) (by decide)]
      decide +kernel
    have h7 : ((5 : ℕ) : ZMod 5867)^(((5867 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 5867 5 13 ((5867-1)/7) (by decide)]
      decide +kernel
    have h419 : ((5 : ℕ) : ZMod 5867)^(((5867 : ℕ)-1)/419) ≠ 1 := by
      rw [residue_spec 5867 5 13 ((5867-1)/419) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_419, h419⟩, trivial⟩⟩⟩

theorem prime_37963 : Nat.Prime 37963 := by
  apply certificate 37963 2 [2, 3, 3, 3, 19, 37] (by decide)
  · rw [residue_spec 37963 2 16 (37963-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 37963)^(((37963 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 37963 2 16 ((37963-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 37963)^(((37963 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 37963 2 16 ((37963-1)/3) (by decide)]
      decide +kernel
    have h19 : ((2 : ℕ) : ZMod 37963)^(((37963 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 37963 2 16 ((37963-1)/19) (by decide)]
      decide +kernel
    have h37 : ((2 : ℕ) : ZMod 37963)^(((37963 : ℕ)-1)/37) ≠ 1 := by
      rw [residue_spec 37963 2 16 ((37963-1)/37) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_19, h19⟩, ⟨⟨prime_37, h37⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_5166865509359 : Nat.Prime 5166865509359 := by
  apply certificate 5166865509359 7 [2, 7, 1657, 5867, 37963] (by decide)
  · rw [residue_spec 5166865509359 7 43 (5166865509359-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 5166865509359)^(((5166865509359 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 5166865509359 7 43 ((5166865509359-1)/2) (by decide)]
      decide +kernel
    have h7 : ((7 : ℕ) : ZMod 5166865509359)^(((5166865509359 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 5166865509359 7 43 ((5166865509359-1)/7) (by decide)]
      decide +kernel
    have h1657 : ((7 : ℕ) : ZMod 5166865509359)^(((5166865509359 : ℕ)-1)/1657) ≠ 1 := by
      rw [residue_spec 5166865509359 7 43 ((5166865509359-1)/1657) (by decide)]
      decide +kernel
    have h5867 : ((7 : ℕ) : ZMod 5166865509359)^(((5166865509359 : ℕ)-1)/5867) ≠ 1 := by
      rw [residue_spec 5166865509359 7 43 ((5166865509359-1)/5867) (by decide)]
      decide +kernel
    have h37963 : ((7 : ℕ) : ZMod 5166865509359)^(((5166865509359 : ℕ)-1)/37963) ≠ 1 := by
      rw [residue_spec 5166865509359 7 43 ((5166865509359-1)/37963) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_1657, h1657⟩, ⟨⟨prime_5867, h5867⟩, ⟨⟨prime_37963, h37963⟩, trivial⟩⟩⟩⟩⟩

theorem prime_43808519635915521620304201973 : Nat.Prime 43808519635915521620304201973 := by
  apply certificate 43808519635915521620304201973 2 [2, 2, 3, 1619, 436418674411, 5166865509359] (by decide)
  · rw [residue_spec 43808519635915521620304201973 2 96 (43808519635915521620304201973-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 43808519635915521620304201973)^(((43808519635915521620304201973 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 43808519635915521620304201973 2 96 ((43808519635915521620304201973-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 43808519635915521620304201973)^(((43808519635915521620304201973 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 43808519635915521620304201973 2 96 ((43808519635915521620304201973-1)/3) (by decide)]
      decide +kernel
    have h1619 : ((2 : ℕ) : ZMod 43808519635915521620304201973)^(((43808519635915521620304201973 : ℕ)-1)/1619) ≠ 1 := by
      rw [residue_spec 43808519635915521620304201973 2 96 ((43808519635915521620304201973-1)/1619) (by decide)]
      decide +kernel
    have h436418674411 : ((2 : ℕ) : ZMod 43808519635915521620304201973)^(((43808519635915521620304201973 : ℕ)-1)/436418674411) ≠ 1 := by
      rw [residue_spec 43808519635915521620304201973 2 96 ((43808519635915521620304201973-1)/436418674411) (by decide)]
      decide +kernel
    have h5166865509359 : ((2 : ℕ) : ZMod 43808519635915521620304201973)^(((43808519635915521620304201973 : ℕ)-1)/5166865509359) ≠ 1 := by
      rw [residue_spec 43808519635915521620304201973 2 96 ((43808519635915521620304201973-1)/5166865509359) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_1619, h1619⟩, ⟨⟨prime_436418674411, h436418674411⟩, ⟨⟨prime_5166865509359, h5166865509359⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_305345381862331185693520287751811 : Nat.Prime 305345381862331185693520287751811 := by
  apply certificate 305345381862331185693520287751811 2 [2, 5, 17, 41, 43808519635915521620304201973] (by decide)
  · rw [residue_spec 305345381862331185693520287751811 2 108 (305345381862331185693520287751811-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 305345381862331185693520287751811)^(((305345381862331185693520287751811 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 305345381862331185693520287751811 2 108 ((305345381862331185693520287751811-1)/2) (by decide)]
      decide +kernel
    have h5 : ((2 : ℕ) : ZMod 305345381862331185693520287751811)^(((305345381862331185693520287751811 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 305345381862331185693520287751811 2 108 ((305345381862331185693520287751811-1)/5) (by decide)]
      decide +kernel
    have h17 : ((2 : ℕ) : ZMod 305345381862331185693520287751811)^(((305345381862331185693520287751811 : ℕ)-1)/17) ≠ 1 := by
      rw [residue_spec 305345381862331185693520287751811 2 108 ((305345381862331185693520287751811-1)/17) (by decide)]
      decide +kernel
    have h41 : ((2 : ℕ) : ZMod 305345381862331185693520287751811)^(((305345381862331185693520287751811 : ℕ)-1)/41) ≠ 1 := by
      rw [residue_spec 305345381862331185693520287751811 2 108 ((305345381862331185693520287751811-1)/41) (by decide)]
      decide +kernel
    have h43808519635915521620304201973 : ((2 : ℕ) : ZMod 305345381862331185693520287751811)^(((305345381862331185693520287751811 : ℕ)-1)/43808519635915521620304201973) ≠ 1 := by
      rw [residue_spec 305345381862331185693520287751811 2 108 ((305345381862331185693520287751811-1)/43808519635915521620304201973) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_17, h17⟩, ⟨⟨prime_41, h41⟩, ⟨⟨prime_43808519635915521620304201973, h43808519635915521620304201973⟩, trivial⟩⟩⟩⟩⟩


end Erdos396EightOffsets
