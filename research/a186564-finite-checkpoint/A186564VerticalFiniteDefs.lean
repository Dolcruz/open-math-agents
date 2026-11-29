/- Draft definitions reconstructed from the interrupted patch. Not yet kernel checked. -/
namespace A186564Vertical

open A186564Finite

def row3 (s r : ℕ) : ℕ :=
  digit (s / 6561) r + 3 * digit (s / 81 % 81) r + 9 * digit (s % 81) r

def vok (s : ℕ) : Bool :=
  qok (729 * row3 s 0 + 27 * row3 s 1 + row3 s 2) (row3 s 3)

def step4 (s d : ℕ) : Bool :=
  vok ((s % 6561) * 81 + d) &&
    qok (top 3 s) (d % 27) && qok (bottom 3 s) (d / 3)

def ValidFourCode : ℕ → ℕ → Prop
  | 0, x => x < 531441 ∧ vok x
  | k+1, x => ValidFourCode k (x / 81) ∧ step4 ((x / 81) % 531441) (x % 81)

instance (k x : ℕ) : Decidable (ValidFourCode k x) := by
  induction k generalizing x with
  | zero => unfold ValidFourCode; infer_instance
  | succ k ih => unfold ValidFourCode; infer_instance

def transposeCode (q : ℕ) : ℕ :=
  let r0 := q / 19683
  let r1 := q / 729 % 27
  let r2 := q / 27 % 27
  let r3 := q % 27
  let col := fun j => digit r0 j + 3 * digit r1 j + 9 * digit r2 j + 27 * digit r3 j
  6561 * col 0 + 81 * col 1 + col 2

def transposeBack (s : ℕ) : ℕ :=
  19683 * row3 s 0 + 729 * row3 s 1 + 27 * row3 s 2 + row3 s 3

end A186564Vertical
