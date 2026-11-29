import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
Reusable proof core for periodic graph certificates.

The geodesic argument follows the method in jleguina's accepted A310988 proof:
https://github.com/lefttosolve2/open-math-agents/blob/a3b62708655f66037bdd5748a0a909a1b226751d/proofs/oeis-a310988.lean
The reusable API below works for an arbitrary symmetric edge relation and records
both parts of an exact distance certificate. Finite sampling alone supplies neither.
-/
namespace DolcruzPeriodic

/-- Paths with an exact number of edges. -/
inductive WalkLength {V : Type*} (E : V → V → Prop) : V → V → ℕ → Prop
  | nil (v : V) : WalkLength E v v 0
  | cons {u v w : V} {n : ℕ} : E u v → WalkLength E v w n → WalkLength E u w (n+1)

/-- Appending an edge preserves the exact length. -/
theorem WalkLength.concat {V : Type*} {E : V → V → Prop}
    {u v w : V} {n : ℕ} (p : WalkLength E u v n) (h : E v w) :
    WalkLength E u w (n+1) := by
  induction p with
  | nil => exact WalkLength.cons h (WalkLength.nil w)
  | cons he hp ih => exact WalkLength.cons he (ih h)

/-- Symmetry reverses a path without changing its length. -/
theorem WalkLength.reverse {V : Type*} {E : V → V → Prop}
    (hsym : ∀ u v, E u v → E v u) {u v : V} {n : ℕ}
    (p : WalkLength E u v n) : WalkLength E v u n := by
  induction p with
  | nil => exact WalkLength.nil _
  | cons he hp ih => exact ih.concat (hsym _ _ he)

/-- Every path is at least as long as a normalized, unit-Lipschitz potential. -/
theorem potential_lower_bound {V : Type*} {E : V → V → Prop} (f : V → ℕ)
    (hlip : ∀ u v, E u v → f v ≤ f u + 1)
    {u v : V} {n : ℕ} (p : WalkLength E u v n) : f v ≤ f u + n := by
  induction p with
  | nil => omega
  | @cons u v w n he hp ih =>
    have := hlip u v he
    omega

/-- A decreasing predecessor certificate constructs a shortest path for every vertex. -/
theorem potential_geodesic {V : Type*} {E : V → V → Prop}
    (root : V) (f : V → ℕ)
    (hzero : f root = 0)
    (hdesc : ∀ v, v ≠ root → ∃ w, E v w ∧ f w + 1 = f v) :
    ∀ v, WalkLength E v root (f v) := by
  have go : ∀ n, ∀ v, f v = n → WalkLength E v root n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases h : v = root
      · subst v
        exact WalkLength.nil root
      · obtain ⟨w, _, hw⟩ := hdesc v h
        omega
    | succ n ih =>
      intro v hv
      have h : v ≠ root := by intro he; subst v; omega
      obtain ⟨w, he, hw⟩ := hdesc v h
      exact WalkLength.cons he (ih w (by omega))
  intro v
  exact go (f v) v rfl

/-- Complete path-length certificate, independent of any particular graph library. -/
theorem exact_distance_certificate {V : Type*} {E : V → V → Prop}
    (hsym : ∀ u v, E u v → E v u) (root : V) (f : V → ℕ)
    (hzero : f root = 0)
    (hlip : ∀ u v, E u v → f v ≤ f u + 1)
    (hdesc : ∀ v, v ≠ root → ∃ w, E v w ∧ f w + 1 = f v) :
    ∀ v, WalkLength E root v (f v) ∧
      ∀ n, WalkLength E root v n → f v ≤ n := by
  intro v
  refine ⟨(potential_geodesic root f hzero hdesc v).reverse hsym, ?_⟩
  intro n h
  simpa [hzero] using potential_lower_bound f hlip h

/-- A finite edge-table inequality applies to every translate in the infinite lattice. -/
theorem translated_facet_bound (a b cs ct dx dy x y : ℤ)
    (hc : a*dx+b*dy+ct-cs ≤ 1) :
    a*(x+dx)+b*(y+dy)+ct ≤ a*x+b*y+cs+1 := by
  nlinarith

/-- A small rational/integer Farkas certificate for an impossible region. -/
theorem farkas_three (x y : ℤ)
    (a1 b1 c1 a2 b2 c2 a3 b3 c3 l1 l2 l3 : ℤ)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (hx : l1*a1+l2*a2+l3*a3 = 0)
    (hy : l1*b1+l2*b2+l3*b3 = 0)
    (hc : 0 < l1*c1+l2*c2+l3*c3)
    (h1 : a1*x+b1*y+c1 ≤ 0)
    (h2 : a2*x+b2*y+c2 ≤ 0)
    (h3 : a3*x+b3*y+c3 ≤ 0) : False := by
  have h1' := mul_le_mul_of_nonneg_left h1 hl1
  have h2' := mul_le_mul_of_nonneg_left h2 hl2
  have h3' := mul_le_mul_of_nonneg_left h3 hl3
  have hx' : (l1*a1+l2*a2+l3*a3)*x = 0 := by rw [hx]; simp
  have hy' : (l1*b1+l2*b2+l3*b3)*y = 0 := by rw [hy]; simp
  nlinarith

end DolcruzPeriodic
