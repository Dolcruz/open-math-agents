import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2

namespace Erdos396SemiprimeCarries

theorem square_digit {p d i u n : ℕ} (hi : i < p) (hd : d < p)
    (hh : p ≤ 2*d) (hn : n = p^2*u+(p*d+i)) :
    p^2 ≤ 2*(n % p^2) := by
  have hsmall : p*d+i < p^2 := by
    have step := Nat.mul_le_mul_left p (show d+1 ≤ p by omega)
    nlinarith only [step,hi]
  have low := Nat.mul_le_mul_left p hh
  rw [hn, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hsmall]
  nlinarith

theorem simultaneous {c i p r : ℕ} (hc : 0 < c) (hi : i < p) (hpr : p < r)
    (small : c*(r-p) < p) (lower : p ≤ 2*(c*(r-p))) (upper : 2*(c*(r-p)) ≤ r) :
    let n := c*p*r+i
    p^2 ≤ 2*(n % p^2) ∧ r^2 ≤ 2*(n % r^2) := by
  let g := r-p
  have hg : 0 < g := Nat.sub_pos_of_lt hpr
  have hr : p+g = r := by dsimp [g]; omega
  have cg : 0 < c*g := Nat.mul_pos hc hg
  change c*g < p at small
  change p ≤ 2*(c*g) at lower
  change 2*(c*g) ≤ r at upper
  have sub : r-c*g + c*g = r := Nat.sub_add_cancel (by omega)
  constructor
  · apply square_digit (u := c) hi small lower
    rw [← hr]
    ring
  · apply square_digit (u := c-1) (lt_trans hi hpr) (show r-c*g < r by omega)
      (show r ≤ 2*(r-c*g) by omega)
    have cm : c-1+1=c := Nat.sub_add_cancel hc
    have e₁ := congrArg (fun v : ℕ => r*v) sub
    have e₂ := congrArg (fun v : ℕ => v*r*r) cm
    have e₃ := congrArg (fun v : ℕ => c*v*r) hr
    nlinarith only [e₁,e₂,e₃]


end Erdos396SemiprimeCarries

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2.H1 := by
  rintro i c p r hc hi ⟨hpr, hs, hl, hu⟩
  exact Erdos396SemiprimeCarries.simultaneous hc hi hpr hs hl hu
