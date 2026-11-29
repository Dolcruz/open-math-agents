import Mathlib

namespace Erdos396StableCarries

/-- A residue separated from both ends of the upper half stays there after a shift. -/
theorem transfer {n n' m gap : ℕ} (left : n ≤ n'+gap) (right : n' ≤ n+gap)
    (lower : m+2*gap ≤ 2*(n%m)) (upper : n%m+gap < m) : m ≤ 2*(n'%m) := by
  have division := Nat.div_add_mod n m
  have lo : m*(n/m) ≤ n' := by omega
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le lo
  have small : z < m := by omega
  simpa [hz,Nat.add_mod,Nat.mod_eq_of_lt small] using (show m ≤ 2*z by omega)

def endpoint (t : ℤ) := 840*t^2+782*t+182
def x (t : ℤ) := 840*t+391
def radius (h : ℤ) := 41+840*h
def offset (h : ℤ) := 840*h^2+82*h+2

theorem centered (t h : ℤ) :
    840*(endpoint t-offset h)=(x (t-h)-41)*(x (t+h)+41) := by
  unfold x endpoint offset
  ring

theorem difference (t h : ℤ) :
    endpoint (t+h)-endpoint t=h*(1680*t+840*h+782) := by
  unfold endpoint
  ring

theorem anchor_residues :
    ∀ u : Fin 840, Nat.Coprime u.val 840 →
      ((350*u.val)^2%840=700) ∧
      ((432*u.val)^2%840 ∈ ({144,456,576,624,744,816} : Finset ℕ)) := by
  decide +kernel

theorem budget {s r l : ℚ} (hs : s<4787/100000)
    (hr : r<12444/100000) (hl : l<109862/100000) :
    (1018/10000:ℚ)<1-4*s-2*r-(5/12)*l := by linarith

#print axioms transfer
#print axioms centered
#print axioms difference
#print axioms anchor_residues
#print axioms budget

end Erdos396StableCarries
