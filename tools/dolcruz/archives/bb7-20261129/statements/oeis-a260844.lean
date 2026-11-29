import Mathlib

/-!
# A260844: Field discriminant of n-th composite, f(f(...f(r)...)), where r = 5 and f(x) = [x, x, x, ...] (continued fraction).

Source: https://oeis.org/A260844
Credit: @dotneet

For `x > 0`, the infinite periodic continued fraction `[x; x, x, ...]` evaluates to the positive
real root `f(x) = (x + √(4 + x²)) / 2` of `y² - x y - 1 = 0`. Iterating `f` from `r = 5` produces
real algebraic numbers `xₙ = f^[n](5)` generating the number fields `Kₙ = ℚ(xₙ) ⊆ ℝ`. The sequence
A260844(n) is the absolute field discriminant `a(n) = discr(Kₙ)`, beginning
`1, 29, 4205, 59075645525, 10427850191150022432969513125, ...`.

Conjecture (Clark Kimberling, OEIS A260844): `a(n + 1)` is divisible by `a(n)^2` for all `n ≥ 1`.

Conventions:
* `f` is defined on `ℝ` by `f x = (x + Real.sqrt (4 + x ^ 2)) / 2`, matching `[x; x, x, ...]` for
  positive real `x` (and all iterates `f^[n] 5` are positive).
* `K n` is the intermediate field `IntermediateField.adjoin ℚ {f^[n] (5 : ℝ)}` of `ℝ` over `ℚ`.
* Because `NumberField` is a `Prop`-valued class and no auxiliary proofs are placed in a statement
  file, `main` existentially quantifies over the `NumberField` witnesses `h₁ : NumberField (K n)`
  and `h₂ : NumberField (K (n + 1))`, asserting both that `K n` and `K (n + 1)` are number fields
  and that `(@NumberField.discr (K n) _ h₁) ^ 2 ∣ (@NumberField.discr (K (n + 1)) _ h₂)`.
-/

namespace OMA.S_oeis_a260844

/-- The periodic continued fraction `f(x) = [x; x, x, ...] = (x + √(4 + x²)) / 2`. -/
noncomputable def f (x : ℝ) : ℝ :=
  (x + Real.sqrt (4 + x ^ 2)) / 2

/-- The field `ℚ(f^[n](5))` generated over `ℚ` inside `ℝ` by the `n`-th iterate of `f` at `5`. -/
noncomputable def K (n : ℕ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {f^[n] (5 : ℝ)}

/-- Conjecture (OEIS A260844): for every `n ≥ 1`, the field discriminant `a(n)` of `ℚ(f^[n](5))`
satisfies `a(n)^2 ∣ a(n + 1)`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ (h₁ : NumberField (K n)) (h₂ : NumberField (K (n + 1))),
        (@NumberField.discr (K n) _ h₁) ^ 2 ∣ (@NumberField.discr (K (n + 1)) _ h₂) := by
  sorry

end OMA.S_oeis_a260844
