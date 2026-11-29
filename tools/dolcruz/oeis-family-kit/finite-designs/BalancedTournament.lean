import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Card

/-!
Finite balanced-tournament certificates.

The definition follows the name and first comment of OEIS A274332:
there are 2n+1 players and matches, one player rests in each match,
and every pair plays n-1 times together and n times against each other.
Team labels 1 and 2 carry no relation between different matches.
-/

namespace BalancedTournament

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

/-- Label the nine players by the cells of a 3 by 3 grid.
The player labeling the match rests. The four cells sharing its row or
column form team 1; the other four cells form team 2. -/
def rookSchedule : Schedule 4 := fun round player =>
  if round = player then 0
  else if round.val / 3 = player.val / 3 ∨ round.val % 3 = player.val % 3 then 1
  else 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem rookSchedule_balanced : Balanced rookSchedule := by
  unfold Balanced
  decide

theorem existsBalanced_four : ExistsBalanced 4 := ⟨rookSchedule, rookSchedule_balanced⟩

theorem prime_characterization_false :
    ¬ (∀ n : ℕ, 1 ≤ n → (ExistsBalanced n ↔ (2 * n + 1).Prime)) := by
  intro h
  have hp : Nat.Prime 9 := (h 4 (by decide)).mp existsBalanced_four
  exact (by decide : ¬ Nat.Prime 9) hp

end BalancedTournament
