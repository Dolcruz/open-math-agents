import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Card

/-!
Finite balanced-tournament certificates.

The definition follows the name and first comment of OEIS A274332:
there are 2n+1 players and matches, one player rests in each match,
and every pair plays n-1 times together and n times against each other.
Team labels 1 and 2 carry no relation between different matches.
-/

namespace FiniteBalancedCertificate

abbrev Schedule (n : ℕ) := Fin (2 * n + 1) → Fin (2 * n + 1) → Fin 3

def teamSize {n : ℕ} (schedule : Schedule n) (round : Fin (2 * n + 1))
    (team : Fin 3) : ℕ :=
  (Finset.univ.filter fun player => schedule round player = team).card

def togetherCount {n : ℕ} (schedule : Schedule n)
    (p q : Fin (2 * n + 1)) : ℕ :=
  (Finset.univ.filter fun round =>
    schedule round p ≠ 0 ∧ schedule round p = schedule round q).card

def againstCount {n : ℕ} (schedule : Schedule n)
    (p q : Fin (2 * n + 1)) : ℕ :=
  (Finset.univ.filter fun round =>
    schedule round p ≠ 0 ∧ schedule round q ≠ 0 ∧
      schedule round p ≠ schedule round q).card

def Balanced {n : ℕ} (schedule : Schedule n) : Prop :=
  (∀ round, teamSize schedule round 0 = 1 ∧
    teamSize schedule round 1 = n ∧ teamSize schedule round 2 = n) ∧
  ∀ p q, p ≠ q →
    togetherCount schedule p q = n - 1 ∧ againstCount schedule p q = n

def ExistsBalanced (n : ℕ) : Prop := ∃ schedule : Schedule n, Balanced schedule

def certificate : Schedule 4 := fun round player =>
  match round.val, player.val with
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 1
  | 0, 3 => 1
  | 0, 4 => 2
  | 0, 5 => 2
  | 0, 6 => 1
  | 0, 7 => 2
  | 0, 8 => 2
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 1
  | 1, 3 => 2
  | 1, 4 => 1
  | 1, 5 => 2
  | 1, 6 => 2
  | 1, 7 => 1
  | 1, 8 => 2
  | 2, 0 => 1
  | 2, 1 => 1
  | 2, 2 => 0
  | 2, 3 => 2
  | 2, 4 => 2
  | 2, 5 => 1
  | 2, 6 => 2
  | 2, 7 => 2
  | 2, 8 => 1
  | 3, 0 => 1
  | 3, 1 => 2
  | 3, 2 => 2
  | 3, 3 => 0
  | 3, 4 => 1
  | 3, 5 => 1
  | 3, 6 => 1
  | 3, 7 => 2
  | 3, 8 => 2
  | 4, 0 => 2
  | 4, 1 => 1
  | 4, 2 => 2
  | 4, 3 => 1
  | 4, 4 => 0
  | 4, 5 => 1
  | 4, 6 => 2
  | 4, 7 => 1
  | 4, 8 => 2
  | 5, 0 => 2
  | 5, 1 => 2
  | 5, 2 => 1
  | 5, 3 => 1
  | 5, 4 => 1
  | 5, 5 => 0
  | 5, 6 => 2
  | 5, 7 => 2
  | 5, 8 => 1
  | 6, 0 => 1
  | 6, 1 => 2
  | 6, 2 => 2
  | 6, 3 => 1
  | 6, 4 => 2
  | 6, 5 => 2
  | 6, 6 => 0
  | 6, 7 => 1
  | 6, 8 => 1
  | 7, 0 => 2
  | 7, 1 => 1
  | 7, 2 => 2
  | 7, 3 => 2
  | 7, 4 => 1
  | 7, 5 => 2
  | 7, 6 => 1
  | 7, 7 => 0
  | 7, 8 => 1
  | 8, 0 => 2
  | 8, 1 => 2
  | 8, 2 => 1
  | 8, 3 => 2
  | 8, 4 => 2
  | 8, 5 => 1
  | 8, 6 => 1
  | 8, 7 => 1
  | 8, 8 => 0
  | _, _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem certificate_balanced : Balanced certificate := by
  unfold Balanced
  decide

theorem certified_existence : ExistsBalanced 4 :=
  ⟨certificate, certificate_balanced⟩

end FiniteBalancedCertificate
