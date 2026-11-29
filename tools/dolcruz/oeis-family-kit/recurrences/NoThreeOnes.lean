import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite transfer certificates for whole sequence recurrences.
A single exact vector identity is transported by the transition operator.
The inputs are an integer transition matrix, a start vector, and an output weight.
A source-specific bijection between the OEIS objects and these states must be
proved before using the generated recurrence in an OEIS solution.
-/

namespace TransferCertificate

open scoped BigOperators

def step {d : ℕ} (T : Fin d → Fin d → ℤ) (v : Fin d → ℤ) : Fin d → ℤ :=
  fun i => ∑ j : Fin d, T i j * v j

def orbit {d : ℕ} (T : Fin d → Fin d → ℤ) (v : Fin d → ℤ) : ℕ → (Fin d → ℤ)
  | 0 => v
  | n + 1 => step T (orbit T v n)

def output {d : ℕ} (w v : Fin d → ℤ) : ℤ := ∑ i : Fin d, w i * v i

def count {d : ℕ} (T : Fin d → Fin d → ℤ) (v w : Fin d → ℤ) (n : ℕ) : ℤ :=
  output w (orbit T v n)

lemma step_sum {d r : ℕ} (T : Fin d → Fin d → ℤ)
    (c : Fin r → ℤ) (u : Fin r → Fin d → ℤ) :
    step T (fun i => ∑ j : Fin r, c j * u j i) =
      fun i => ∑ j : Fin r, c j * step T (u j) i := by
  funext i
  simp only [step, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- A finite initial certificate gives the recurrence at every shift. -/
theorem orbit_recurrence {d r : ℕ} (T : Fin d → Fin d → ℤ)
    (v : Fin d → ℤ) (c : Fin r → ℤ)
    (certificate : orbit T v r = fun k => ∑ j : Fin r, c j * orbit T v j.val k) :
    ∀ n : ℕ, orbit T v (n + r) =
      fun k => ∑ j : Fin r, c j * orbit T v (n + j.val) k := by
  intro n
  induction n with
  | zero => simpa using certificate
  | succ n ih =>
      simp only [Nat.succ_add, orbit]
      rw [ih, step_sum]

/-- Applying any linear output weight preserves the certified recurrence. -/
theorem count_recurrence {d r : ℕ} (T : Fin d → Fin d → ℤ)
    (v w : Fin d → ℤ) (c : Fin r → ℤ)
    (certificate : orbit T v r = fun k => ∑ j : Fin r, c j * orbit T v j.val k) :
    ∀ n : ℕ, count T v w (n + r) =
      ∑ j : Fin r, c j * count T v w (n + j.val) := by
  intro n
  unfold count output
  rw [orbit_recurrence T v c certificate n]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Weight of a state trajectory, including a terminal weight. -/
def pathWeight {d : ℕ} (T : Fin d → Fin d → ℤ) (terminal : Fin d → ℤ) :
    (n : ℕ) → (Fin (n + 1) → Fin d) → ℤ
  | 0, p => terminal (p 0)
  | n + 1, p => T (p 0) (p 1) * pathWeight T terminal n (Fin.tail p)

/-- Direct sum over all length-n trajectories from a prescribed state. -/
def pathsFrom {d : ℕ} (T : Fin d → Fin d → ℤ) (terminal : Fin d → ℤ)
    (n : ℕ) (i : Fin d) : ℤ :=
  ∑ p : Fin n → Fin d, pathWeight T terminal n (Fin.cons i p)

lemma pathsFrom_zero {d : ℕ} (T : Fin d → Fin d → ℤ)
    (terminal : Fin d → ℤ) (i : Fin d) : pathsFrom T terminal 0 i = terminal i := by
  simp [pathsFrom, pathWeight]

lemma pathsFrom_succ {d : ℕ} (T : Fin d → Fin d → ℤ)
    (terminal : Fin d → ℤ) (n : ℕ) (i : Fin d) :
    pathsFrom T terminal (n + 1) i =
      ∑ j : Fin d, T i j * pathsFrom T terminal n j := by
  unfold pathsFrom
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin d).sum_comp]
  rw [Fintype.sum_prod_type]
  simp [pathWeight, Fin.consEquiv, Finset.mul_sum]

/-- The transfer state agrees with direct enumeration for every length. -/
theorem pathsFrom_eq_orbit {d : ℕ} (T : Fin d → Fin d → ℤ)
    (terminal : Fin d → ℤ) : ∀ n : ℕ, pathsFrom T terminal n = orbit T terminal n := by
  intro n
  induction n with
  | zero => funext i; exact pathsFrom_zero T terminal i
  | succ n ih =>
      funext i
      rw [pathsFrom_succ, ih]
      rfl

/-- Count letters inducing each transition of a deterministic automaton. -/
def automatonMatrix {d alphabet : ℕ} (next : Fin d → Fin alphabet → Fin d) :
    Fin d → Fin d → ℤ :=
  fun i j => ∑ a : Fin alphabet, if next i a = j then 1 else 0

lemma automaton_step {d alphabet : ℕ} (next : Fin d → Fin alphabet → Fin d)
    (v : Fin d → ℤ) (i : Fin d) :
    step (automatonMatrix next) v i = ∑ a : Fin alphabet, v (next i a) := by
  unfold step automatonMatrix
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

/-- Run a deterministic automaton on a word of exactly n letters. -/
def runWord {d alphabet : ℕ} (next : Fin d → Fin alphabet → Fin d) :
    (n : ℕ) → Fin d → (Fin n → Fin alphabet) → Fin d
  | 0, i, _ => i
  | n + 1, i, word => runWord next n (next i (word 0)) (Fin.tail word)

/-- Direct weighted sum over every word, independently of matrix dynamics. -/
def wordsFrom {d alphabet : ℕ} (next : Fin d → Fin alphabet → Fin d)
    (terminal : Fin d → ℤ) (n : ℕ) (i : Fin d) : ℤ :=
  ∑ word : Fin n → Fin alphabet, terminal (runWord next n i word)

lemma wordsFrom_zero {d alphabet : ℕ} (next : Fin d → Fin alphabet → Fin d)
    (terminal : Fin d → ℤ) (i : Fin d) : wordsFrom next terminal 0 i = terminal i := by
  simp [wordsFrom, runWord]

lemma wordsFrom_succ {d alphabet : ℕ} (next : Fin d → Fin alphabet → Fin d)
    (terminal : Fin d → ℤ) (n : ℕ) (i : Fin d) :
    wordsFrom next terminal (n + 1) i =
      ∑ a : Fin alphabet, wordsFrom next terminal n (next i a) := by
  unfold wordsFrom
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin alphabet).sum_comp]
  rw [Fintype.sum_prod_type]
  simp [runWord, Fin.consEquiv]

/-- Formal all-n bridge from words to the transfer vector. -/
theorem wordsFrom_eq_orbit {d alphabet : ℕ} (next : Fin d → Fin alphabet → Fin d)
    (terminal : Fin d → ℤ) :
    ∀ n : ℕ, wordsFrom next terminal n = orbit (automatonMatrix next) terminal n := by
  intro n
  induction n with
  | zero => funext i; exact wordsFrom_zero next terminal i
  | succ n ih =>
      funext i
      rw [wordsFrom_succ, ih]
      exact (automaton_step next (orbit (automatonMatrix next) terminal n) i).symm

/-- Cardinality of the recognized language, in the integer coefficient ring. -/
theorem accepted_words {d alphabet : ℕ} (next : Fin d → Fin alphabet → Fin d)
    (accept : Fin d → Bool) (n : ℕ) (i : Fin d) :
    (((Finset.univ : Finset (Fin n → Fin alphabet)).filter
      (fun word => accept (runWord next n i word))).card : ℤ) =
      orbit (automatonMatrix next) (fun j => if accept j then 1 else 0) n i := by
  rw [← wordsFrom_eq_orbit]
  simp [wordsFrom, Finset.sum_boole]

/-- Number of accepted words; this is defined by direct finite enumeration. -/
def languageCount {d alphabet : ℕ} (next : Fin d → Fin alphabet → Fin d)
    (accept : Fin d → Bool) (start : Fin d) (n : ℕ) : ℤ :=
  ((Finset.univ : Finset (Fin n → Fin alphabet)).filter
    (fun word => accept (runWord next n start word))).card

/-- A finite vector certificate proves a recurrence of language cardinalities. -/
theorem language_recurrence {d alphabet r : ℕ}
    (next : Fin d → Fin alphabet → Fin d) (accept : Fin d → Bool)
    (start : Fin d) (c : Fin r → ℤ)
    (certificate : orbit (automatonMatrix next) (fun j => if accept j then 1 else 0) r =
      fun k => ∑ j : Fin r, c j *
        orbit (automatonMatrix next) (fun j => if accept j then 1 else 0) j.val k) :
    ∀ n : ℕ, languageCount next accept start (n + r) =
      ∑ j : Fin r, c j * languageCount next accept start (n + j.val) := by
  intro n
  simp only [languageCount, accepted_words]
  exact congrFun (orbit_recurrence (automatonMatrix next)
    (fun j => if accept j then 1 else 0) c certificate n) start

end TransferCertificate

namespace NoThreeOnes

open TransferCertificate

def transition : Fin 4 → Fin 4 → ℤ := ![![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 0, 0, 2]]
def initial : Fin 4 → ℤ := ![1, 1, 1, 0]
def weight : Fin 4 → ℤ := ![1, 0, 0, 0]
def coefficients : Fin 3 → ℤ := ![1, 1, 1]

lemma certificate : orbit transition initial 3 =
    fun k => ∑ j : Fin 3, coefficients j * orbit transition initial j.val k := by
  funext k
  have verified : ∀ i : Fin 4, orbit transition initial 3 i =
      ∑ j : Fin 3, coefficients j * orbit transition initial j.val i := by
    decide
  exact verified k

theorem recurrence (n : ℕ) : count transition initial weight (n + 3) =
    ∑ j : Fin 3, coefficients j * count transition initial weight (n + j.val) :=
  count_recurrence transition initial weight coefficients certificate n

def next : Fin 4 → Fin 2 → Fin 4 := ![![0, 1], ![0, 2], ![0, 3], ![3, 3]]
def accept : Fin 4 → Bool := ![true, true, true, false]
def start : Fin 4 := 0

lemma matrix_matches : automatonMatrix next = transition := by
  funext i j
  have verified : ∀ a b : Fin 4, automatonMatrix next a b = transition a b := by
    decide
  exact verified i j

lemma terminal_matches : (fun j => if accept j then (1 : ℤ) else 0) = initial := by
  funext j
  have verified : ∀ k : Fin 4, (if accept k then (1 : ℤ) else 0) = initial k := by
    decide
  exact verified j

/-- An all-length result about the cardinality of an explicitly defined language. -/
theorem language_recurrence (n : ℕ) : languageCount next accept start (n + 3) =
    ∑ j : Fin 3, coefficients j * languageCount next accept start (n + j.val) := by
  apply TransferCertificate.language_recurrence next accept start coefficients
  rw [matrix_matches, terminal_matches]
  exact certificate

end NoThreeOnes

#print axioms NoThreeOnes.recurrence
#print axioms NoThreeOnes.language_recurrence
