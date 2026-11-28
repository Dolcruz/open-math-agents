import Row396P2

namespace Erdos396EightOffsets

theorem prime_223 : Nat.Prime 223 := by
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

theorem prime_18287 : Nat.Prime 18287 := by
  apply certificate 18287 5 [2, 41, 223] (by decide)
  · rw [residue_spec 18287 5 15 (18287-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 18287)^(((18287 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 18287 5 15 ((18287-1)/2) (by decide)]
      decide +kernel
    have h41 : ((5 : ℕ) : ZMod 18287)^(((18287 : ℕ)-1)/41) ≠ 1 := by
      rw [residue_spec 18287 5 15 ((18287-1)/41) (by decide)]
      decide +kernel
    have h223 : ((5 : ℕ) : ZMod 18287)^(((18287 : ℕ)-1)/223) ≠ 1 := by
      rw [residue_spec 18287 5 15 ((18287-1)/223) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_41, h41⟩, ⟨⟨prime_223, h223⟩, trivial⟩⟩⟩

theorem prime_3923 : Nat.Prime 3923 := by
  apply certificate 3923 2 [2, 37, 53] (by decide)
  · rw [residue_spec 3923 2 12 (3923-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 3923)^(((3923 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3923 2 12 ((3923-1)/2) (by decide)]
      decide +kernel
    have h37 : ((2 : ℕ) : ZMod 3923)^(((3923 : ℕ)-1)/37) ≠ 1 := by
      rw [residue_spec 3923 2 12 ((3923-1)/37) (by decide)]
      decide +kernel
    have h53 : ((2 : ℕ) : ZMod 3923)^(((3923 : ℕ)-1)/53) ≠ 1 := by
      rw [residue_spec 3923 2 12 ((3923-1)/53) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_37, h37⟩, ⟨⟨prime_53, h53⟩, trivial⟩⟩⟩

theorem prime_5413741 : Nat.Prime 5413741 := by
  apply certificate 5413741 6 [2, 2, 3, 5, 23, 3923] (by decide)
  · rw [residue_spec 5413741 6 23 (5413741-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 5413741)^(((5413741 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 5413741 6 23 ((5413741-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 5413741)^(((5413741 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 5413741 6 23 ((5413741-1)/3) (by decide)]
      decide +kernel
    have h5 : ((6 : ℕ) : ZMod 5413741)^(((5413741 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 5413741 6 23 ((5413741-1)/5) (by decide)]
      decide +kernel
    have h23 : ((6 : ℕ) : ZMod 5413741)^(((5413741 : ℕ)-1)/23) ≠ 1 := by
      rw [residue_spec 5413741 6 23 ((5413741-1)/23) (by decide)]
      decide +kernel
    have h3923 : ((6 : ℕ) : ZMod 5413741)^(((5413741 : ℕ)-1)/3923) ≠ 1 := by
      rw [residue_spec 5413741 6 23 ((5413741-1)/3923) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_23, h23⟩, ⟨⟨prime_3923, h3923⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_191 : Nat.Prime 191 := by
  apply certificate 191 19 [2, 5, 19] (by decide)
  · rw [residue_spec 191 19 8 (191-1) (by decide)]
    decide +kernel
  · have h2 : ((19 : ℕ) : ZMod 191)^(((191 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 191 19 8 ((191-1)/2) (by decide)]
      decide +kernel
    have h5 : ((19 : ℕ) : ZMod 191)^(((191 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 191 19 8 ((191-1)/5) (by decide)]
      decide +kernel
    have h19 : ((19 : ℕ) : ZMod 191)^(((191 : ℕ)-1)/19) ≠ 1 := by
      rw [residue_spec 191 19 8 ((191-1)/19) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_19, h19⟩, trivial⟩⟩⟩

theorem prime_971 : Nat.Prime 971 := by
  apply certificate 971 6 [2, 5, 97] (by decide)
  · rw [residue_spec 971 6 10 (971-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 971)^(((971 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 971 6 10 ((971-1)/2) (by decide)]
      decide +kernel
    have h5 : ((6 : ℕ) : ZMod 971)^(((971 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 971 6 10 ((971-1)/5) (by decide)]
      decide +kernel
    have h97 : ((6 : ℕ) : ZMod 971)^(((971 : ℕ)-1)/97) ≠ 1 := by
      rw [residue_spec 971 6 10 ((971-1)/97) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_97, h97⟩, trivial⟩⟩⟩

theorem prime_19421 : Nat.Prime 19421 := by
  apply certificate 19421 3 [2, 2, 5, 971] (by decide)
  · rw [residue_spec 19421 3 15 (19421-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 19421)^(((19421 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 19421 3 15 ((19421-1)/2) (by decide)]
      decide +kernel
    have h5 : ((3 : ℕ) : ZMod 19421)^(((19421 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 19421 3 15 ((19421-1)/5) (by decide)]
      decide +kernel
    have h971 : ((3 : ℕ) : ZMod 19421)^(((19421 : ℕ)-1)/971) ≠ 1 := by
      rw [residue_spec 19421 3 15 ((19421-1)/971) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_971, h971⟩, trivial⟩⟩⟩⟩

theorem prime_504947 : Nat.Prime 504947 := by
  apply certificate 504947 5 [2, 13, 19421] (by decide)
  · rw [residue_spec 504947 5 19 (504947-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 504947)^(((504947 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 504947 5 19 ((504947-1)/2) (by decide)]
      decide +kernel
    have h13 : ((5 : ℕ) : ZMod 504947)^(((504947 : ℕ)-1)/13) ≠ 1 := by
      rw [residue_spec 504947 5 19 ((504947-1)/13) (by decide)]
      decide +kernel
    have h19421 : ((5 : ℕ) : ZMod 504947)^(((504947 : ℕ)-1)/19421) ≠ 1 := by
      rw [residue_spec 504947 5 19 ((504947-1)/19421) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_13, h13⟩, ⟨⟨prime_19421, h19421⟩, trivial⟩⟩⟩

theorem prime_385779509 : Nat.Prime 385779509 := by
  apply certificate 385779509 2 [2, 2, 191, 504947] (by decide)
  · rw [residue_spec 385779509 2 29 (385779509-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 385779509)^(((385779509 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 385779509 2 29 ((385779509-1)/2) (by decide)]
      decide +kernel
    have h191 : ((2 : ℕ) : ZMod 385779509)^(((385779509 : ℕ)-1)/191) ≠ 1 := by
      rw [residue_spec 385779509 2 29 ((385779509-1)/191) (by decide)]
      decide +kernel
    have h504947 : ((2 : ℕ) : ZMod 385779509)^(((385779509 : ℕ)-1)/504947) ≠ 1 := by
      rw [residue_spec 385779509 2 29 ((385779509-1)/504947) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_191, h191⟩, ⟨⟨prime_504947, h504947⟩, trivial⟩⟩⟩⟩

theorem prime_509 : Nat.Prime 509 := by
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

theorem prime_21379 : Nat.Prime 21379 := by
  apply certificate 21379 2 [2, 3, 7, 509] (by decide)
  · rw [residue_spec 21379 2 15 (21379-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 21379)^(((21379 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 21379 2 15 ((21379-1)/2) (by decide)]
      decide +kernel
    have h3 : ((2 : ℕ) : ZMod 21379)^(((21379 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 21379 2 15 ((21379-1)/3) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 21379)^(((21379 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 21379 2 15 ((21379-1)/7) (by decide)]
      decide +kernel
    have h509 : ((2 : ℕ) : ZMod 21379)^(((21379 : ℕ)-1)/509) ≠ 1 := by
      rw [residue_spec 21379 2 15 ((21379-1)/509) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_509, h509⟩, trivial⟩⟩⟩⟩

theorem prime_73 : Nat.Prime 73 := by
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

theorem prime_439 : Nat.Prime 439 := by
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

theorem prime_18439 : Nat.Prime 18439 := by
  apply certificate 18439 3 [2, 3, 7, 439] (by decide)
  · rw [residue_spec 18439 3 15 (18439-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 18439)^(((18439 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 18439 3 15 ((18439-1)/2) (by decide)]
      decide +kernel
    have h3 : ((3 : ℕ) : ZMod 18439)^(((18439 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 18439 3 15 ((18439-1)/3) (by decide)]
      decide +kernel
    have h7 : ((3 : ℕ) : ZMod 18439)^(((18439 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 18439 3 15 ((18439-1)/7) (by decide)]
      decide +kernel
    have h439 : ((3 : ℕ) : ZMod 18439)^(((18439 : ℕ)-1)/439) ≠ 1 := by
      rw [residue_spec 18439 3 15 ((18439-1)/439) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_439, h439⟩, trivial⟩⟩⟩⟩

theorem prime_317 : Nat.Prime 317 := by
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

theorem prime_443 : Nat.Prime 443 := by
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

theorem prime_3089483 : Nat.Prime 3089483 := by
  apply certificate 3089483 2 [2, 11, 317, 443] (by decide)
  · rw [residue_spec 3089483 2 22 (3089483-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 3089483)^(((3089483 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 3089483 2 22 ((3089483-1)/2) (by decide)]
      decide +kernel
    have h11 : ((2 : ℕ) : ZMod 3089483)^(((3089483 : ℕ)-1)/11) ≠ 1 := by
      rw [residue_spec 3089483 2 22 ((3089483-1)/11) (by decide)]
      decide +kernel
    have h317 : ((2 : ℕ) : ZMod 3089483)^(((3089483 : ℕ)-1)/317) ≠ 1 := by
      rw [residue_spec 3089483 2 22 ((3089483-1)/317) (by decide)]
      decide +kernel
    have h443 : ((2 : ℕ) : ZMod 3089483)^(((3089483 : ℕ)-1)/443) ≠ 1 := by
      rw [residue_spec 3089483 2 22 ((3089483-1)/443) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_11, h11⟩, ⟨⟨prime_317, h317⟩, ⟨⟨prime_443, h443⟩, trivial⟩⟩⟩⟩

theorem prime_2435794004148047 : Nat.Prime 2435794004148047 := by
  apply certificate 2435794004148047 5 [2, 21379, 18439, 3089483] (by decide)
  · rw [residue_spec 2435794004148047 5 52 (2435794004148047-1) (by decide)]
    decide +kernel
  · have h2 : ((5 : ℕ) : ZMod 2435794004148047)^(((2435794004148047 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2435794004148047 5 52 ((2435794004148047-1)/2) (by decide)]
      decide +kernel
    have h21379 : ((5 : ℕ) : ZMod 2435794004148047)^(((2435794004148047 : ℕ)-1)/21379) ≠ 1 := by
      rw [residue_spec 2435794004148047 5 52 ((2435794004148047-1)/21379) (by decide)]
      decide +kernel
    have h18439 : ((5 : ℕ) : ZMod 2435794004148047)^(((2435794004148047 : ℕ)-1)/18439) ≠ 1 := by
      rw [residue_spec 2435794004148047 5 52 ((2435794004148047-1)/18439) (by decide)]
      decide +kernel
    have h3089483 : ((5 : ℕ) : ZMod 2435794004148047)^(((2435794004148047 : ℕ)-1)/3089483) ≠ 1 := by
      rw [residue_spec 2435794004148047 5 52 ((2435794004148047-1)/3089483) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_21379, h21379⟩, ⟨⟨prime_18439, h18439⟩, ⟨⟨prime_3089483, h3089483⟩, trivial⟩⟩⟩⟩

theorem prime_593 : Nat.Prime 593 := by
  apply certificate 593 3 [2, 2, 2, 2, 37] (by decide)
  · rw [residue_spec 593 3 10 (593-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 593)^(((593 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 593 3 10 ((593-1)/2) (by decide)]
      decide +kernel
    have h37 : ((3 : ℕ) : ZMod 593)^(((593 : ℕ)-1)/37) ≠ 1 := by
      rw [residue_spec 593 3 10 ((593-1)/37) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_37, h37⟩, trivial⟩⟩⟩⟩⟩

theorem prime_1187 : Nat.Prime 1187 := by
  apply certificate 1187 2 [2, 593] (by decide)
  · rw [residue_spec 1187 2 11 (1187-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 1187)^(((1187 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1187 2 11 ((1187-1)/2) (by decide)]
      decide +kernel
    have h593 : ((2 : ℕ) : ZMod 1187)^(((1187 : ℕ)-1)/593) ≠ 1 := by
      rw [residue_spec 1187 2 11 ((1187-1)/593) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_593, h593⟩, trivial⟩⟩

theorem prime_16619 : Nat.Prime 16619 := by
  apply certificate 16619 2 [2, 7, 1187] (by decide)
  · rw [residue_spec 16619 2 15 (16619-1) (by decide)]
    decide +kernel
  · have h2 : ((2 : ℕ) : ZMod 16619)^(((16619 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 16619 2 15 ((16619-1)/2) (by decide)]
      decide +kernel
    have h7 : ((2 : ℕ) : ZMod 16619)^(((16619 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 16619 2 15 ((16619-1)/7) (by decide)]
      decide +kernel
    have h1187 : ((2 : ℕ) : ZMod 16619)^(((16619 : ℕ)-1)/1187) ≠ 1 := by
      rw [residue_spec 16619 2 15 ((16619-1)/1187) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_1187, h1187⟩, trivial⟩⟩⟩

theorem prime_132953 : Nat.Prime 132953 := by
  apply certificate 132953 3 [2, 2, 2, 16619] (by decide)
  · rw [residue_spec 132953 3 18 (132953-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 132953)^(((132953 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 132953 3 18 ((132953-1)/2) (by decide)]
      decide +kernel
    have h16619 : ((3 : ℕ) : ZMod 132953)^(((132953 : ℕ)-1)/16619) ≠ 1 := by
      rw [residue_spec 132953 3 18 ((132953-1)/16619) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_16619, h16619⟩, trivial⟩⟩⟩⟩

theorem prime_111680521 : Nat.Prime 111680521 := by
  apply certificate 111680521 34 [2, 2, 2, 3, 5, 7, 132953] (by decide)
  · rw [residue_spec 111680521 34 27 (111680521-1) (by decide)]
    decide +kernel
  · have h2 : ((34 : ℕ) : ZMod 111680521)^(((111680521 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 111680521 34 27 ((111680521-1)/2) (by decide)]
      decide +kernel
    have h3 : ((34 : ℕ) : ZMod 111680521)^(((111680521 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 111680521 34 27 ((111680521-1)/3) (by decide)]
      decide +kernel
    have h5 : ((34 : ℕ) : ZMod 111680521)^(((111680521 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 111680521 34 27 ((111680521-1)/5) (by decide)]
      decide +kernel
    have h7 : ((34 : ℕ) : ZMod 111680521)^(((111680521 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 111680521 34 27 ((111680521-1)/7) (by decide)]
      decide +kernel
    have h132953 : ((34 : ℕ) : ZMod 111680521)^(((111680521 : ℕ)-1)/132953) ≠ 1 := by
      rw [residue_spec 111680521 34 27 ((111680521-1)/132953) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_132953, h132953⟩, trivial⟩⟩⟩⟩⟩⟩⟩

theorem prime_929 : Nat.Prime 929 := by
  apply certificate 929 3 [2, 2, 2, 2, 2, 29] (by decide)
  · rw [residue_spec 929 3 10 (929-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 929)^(((929 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 929 3 10 ((929-1)/2) (by decide)]
      decide +kernel
    have h29 : ((3 : ℕ) : ZMod 929)^(((929 : ℕ)-1)/29) ≠ 1 := by
      rw [residue_spec 929 3 10 ((929-1)/29) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_29, h29⟩, trivial⟩⟩⟩⟩⟩⟩

theorem prime_659591 : Nat.Prime 659591 := by
  apply certificate 659591 11 [2, 5, 71, 929] (by decide)
  · rw [residue_spec 659591 11 20 (659591-1) (by decide)]
    decide +kernel
  · have h2 : ((11 : ℕ) : ZMod 659591)^(((659591 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 659591 11 20 ((659591-1)/2) (by decide)]
      decide +kernel
    have h5 : ((11 : ℕ) : ZMod 659591)^(((659591 : ℕ)-1)/5) ≠ 1 := by
      rw [residue_spec 659591 11 20 ((659591-1)/5) (by decide)]
      decide +kernel
    have h71 : ((11 : ℕ) : ZMod 659591)^(((659591 : ℕ)-1)/71) ≠ 1 := by
      rw [residue_spec 659591 11 20 ((659591-1)/71) (by decide)]
      decide +kernel
    have h929 : ((11 : ℕ) : ZMod 659591)^(((659591 : ℕ)-1)/929) ≠ 1 := by
      rw [residue_spec 659591 11 20 ((659591-1)/929) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_5, h5⟩, ⟨⟨prime_71, h71⟩, ⟨⟨prime_929, h929⟩, trivial⟩⟩⟩⟩

theorem prime_2769617 : Nat.Prime 2769617 := by
  apply certificate 2769617 3 [2, 2, 2, 2, 29, 47, 127] (by decide)
  · rw [residue_spec 2769617 3 22 (2769617-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 2769617)^(((2769617 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 2769617 3 22 ((2769617-1)/2) (by decide)]
      decide +kernel
    have h29 : ((3 : ℕ) : ZMod 2769617)^(((2769617 : ℕ)-1)/29) ≠ 1 := by
      rw [residue_spec 2769617 3 22 ((2769617-1)/29) (by decide)]
      decide +kernel
    have h47 : ((3 : ℕ) : ZMod 2769617)^(((2769617 : ℕ)-1)/47) ≠ 1 := by
      rw [residue_spec 2769617 3 22 ((2769617-1)/47) (by decide)]
      decide +kernel
    have h127 : ((3 : ℕ) : ZMod 2769617)^(((2769617 : ℕ)-1)/127) ≠ 1 := by
      rw [residue_spec 2769617 3 22 ((2769617-1)/127) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_29, h29⟩, ⟨⟨prime_47, h47⟩, ⟨⟨prime_127, h127⟩, trivial⟩⟩⟩⟩⟩⟩⟩

theorem prime_66470809 : Nat.Prime 66470809 := by
  apply certificate 66470809 7 [2, 2, 2, 3, 2769617] (by decide)
  · rw [residue_spec 66470809 7 26 (66470809-1) (by decide)]
    decide +kernel
  · have h2 : ((7 : ℕ) : ZMod 66470809)^(((66470809 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 66470809 7 26 ((66470809-1)/2) (by decide)]
      decide +kernel
    have h3 : ((7 : ℕ) : ZMod 66470809)^(((66470809 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 66470809 7 26 ((66470809-1)/3) (by decide)]
      decide +kernel
    have h2769617 : ((7 : ℕ) : ZMod 66470809)^(((66470809 : ℕ)-1)/2769617) ≠ 1 := by
      rw [residue_spec 66470809 7 26 ((66470809-1)/2769617) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_2769617, h2769617⟩, trivial⟩⟩⟩⟩⟩

theorem prime_136090371064785377 : Nat.Prime 136090371064785377 := by
  apply certificate 136090371064785377 3 [2, 2, 2, 2, 2, 97, 659591, 66470809] (by decide)
  · rw [residue_spec 136090371064785377 3 57 (136090371064785377-1) (by decide)]
    decide +kernel
  · have h2 : ((3 : ℕ) : ZMod 136090371064785377)^(((136090371064785377 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 136090371064785377 3 57 ((136090371064785377-1)/2) (by decide)]
      decide +kernel
    have h97 : ((3 : ℕ) : ZMod 136090371064785377)^(((136090371064785377 : ℕ)-1)/97) ≠ 1 := by
      rw [residue_spec 136090371064785377 3 57 ((136090371064785377-1)/97) (by decide)]
      decide +kernel
    have h659591 : ((3 : ℕ) : ZMod 136090371064785377)^(((136090371064785377 : ℕ)-1)/659591) ≠ 1 := by
      rw [residue_spec 136090371064785377 3 57 ((136090371064785377-1)/659591) (by decide)]
      decide +kernel
    have h66470809 : ((3 : ℕ) : ZMod 136090371064785377)^(((136090371064785377 : ℕ)-1)/66470809) ≠ 1 := by
      rw [residue_spec 136090371064785377 3 57 ((136090371064785377-1)/66470809) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_97, h97⟩, ⟨⟨prime_659591, h659591⟩, ⟨⟨prime_66470809, h66470809⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem prime_1276686057662278675149479029 : Nat.Prime 1276686057662278675149479029 := by
  apply certificate 1276686057662278675149479029 6 [2, 2, 3, 7, 111680521, 136090371064785377] (by decide)
  · rw [residue_spec 1276686057662278675149479029 6 91 (1276686057662278675149479029-1) (by decide)]
    decide +kernel
  · have h2 : ((6 : ℕ) : ZMod 1276686057662278675149479029)^(((1276686057662278675149479029 : ℕ)-1)/2) ≠ 1 := by
      rw [residue_spec 1276686057662278675149479029 6 91 ((1276686057662278675149479029-1)/2) (by decide)]
      decide +kernel
    have h3 : ((6 : ℕ) : ZMod 1276686057662278675149479029)^(((1276686057662278675149479029 : ℕ)-1)/3) ≠ 1 := by
      rw [residue_spec 1276686057662278675149479029 6 91 ((1276686057662278675149479029-1)/3) (by decide)]
      decide +kernel
    have h7 : ((6 : ℕ) : ZMod 1276686057662278675149479029)^(((1276686057662278675149479029 : ℕ)-1)/7) ≠ 1 := by
      rw [residue_spec 1276686057662278675149479029 6 91 ((1276686057662278675149479029-1)/7) (by decide)]
      decide +kernel
    have h111680521 : ((6 : ℕ) : ZMod 1276686057662278675149479029)^(((1276686057662278675149479029 : ℕ)-1)/111680521) ≠ 1 := by
      rw [residue_spec 1276686057662278675149479029 6 91 ((1276686057662278675149479029-1)/111680521) (by decide)]
      decide +kernel
    have h136090371064785377 : ((6 : ℕ) : ZMod 1276686057662278675149479029)^(((1276686057662278675149479029 : ℕ)-1)/136090371064785377) ≠ 1 := by
      rw [residue_spec 1276686057662278675149479029 6 91 ((1276686057662278675149479029-1)/136090371064785377) (by decide)]
      decide +kernel
    exact ⟨⟨prime_2, h2⟩, ⟨⟨prime_2, h2⟩, ⟨⟨prime_3, h3⟩, ⟨⟨prime_7, h7⟩, ⟨⟨prime_111680521, h111680521⟩, ⟨⟨prime_136090371064785377, h136090371064785377⟩, trivial⟩⟩⟩⟩⟩⟩


end Erdos396EightOffsets
