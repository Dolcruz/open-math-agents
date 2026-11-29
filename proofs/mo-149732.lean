import OMAStatements.S_mo_149732

/-!
Counterexample from the MathOverflow answer, adapted from the previously filed
proof in https://github.com/lefttosolve2/open-math-agents/pull/78987.
The uniform four-point probability measure is expressed as normalized counting measure.
This proof targets the merged square-integrable statement from PR #69624.
The interval sigma algebra is normalized through its equivalent Finset.Icc form;
the absolute square and MemLp hypothesis follow the current statement exactly.
-/

namespace OMA.P_mo_149732

open MeasureTheory Filter Topology OMA.S_mo_149732

/-! The counterexample from the answer: `Ω = {±1}²` with the uniform measure, `X = ω₂`,
`A_n = σ({ω₁ = ω₂})` for odd `n` and `A_n = σ({ω₁ = 1})` for even `n`. -/

abbrev Ω := Bool × Bool

private lemma B_eq_finset {Ω : Type} (A : ℕ → MeasurableSpace Ω) (q p : ℕ) :
    B A q p = ⨆ (n : ℕ) (_ : n ∈ Finset.Icc p q), A n := by
  simp only [B, Finset.mem_Icc]

noncomputable def μ : Measure Ω :=
  ((Measure.count : Measure Ω) Set.univ)⁻¹ • Measure.count

instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

def g1 (ω : Ω) : Bool := decide (ω.1 = ω.2)
def g2 (ω : Ω) : Bool := ω.1

noncomputable def X (ω : Ω) : ℝ := if ω.2 then 1 else -1

def A (n : ℕ) : MeasurableSpace Ω :=
  if n % 2 = 1 then MeasurableSpace.comap g1 inferInstance
  else MeasurableSpace.comap g2 inferInstance

lemma all_meas (s : Set Ω) : MeasurableSet s := (Set.toFinite s).measurableSet

lemma le_top' (m : MeasurableSpace Ω) : m ≤ (Prod.instMeasurableSpace : MeasurableSpace Ω) :=
  fun s _ => all_meas s

lemma real_singleton (x : Ω) : μ.real {x} = 1 / 4 := by
  simp [Measure.real, μ, Measure.smul_apply, ENat.card_eq_coe_fintype_card,
    Fintype.card_prod, Fintype.card_bool]

lemma setIntegral_X (s : Set Ω) :
    ∫ x in s, X x ∂μ = (1 / 4 : ℝ) * ∑ x, s.indicator X x := by
  rw [← integral_indicator (all_meas s), integral_fintype Integrable.of_finite]
  simp only [real_singleton, smul_eq_mul, Finset.mul_sum]

lemma integral_g (g : Ω → Bool) (hg : g = g1 ∨ g = g2) (t : Set Bool) :
    ∫ x in g ⁻¹' t, X x ∂μ = 0 := by
  rw [setIntegral_X]
  rcases hg with rfl | rfl <;>
  · by_cases h1 : true ∈ t <;> by_cases h2 : false ∈ t <;>
      simp [Fintype.sum_prod_type, h1, h2, g1, g2, X]

lemma condExp_A (n : ℕ) : μ[X | A n] =ᵐ[μ] 0 := by
  have key : ∀ (g : Ω → Bool), (g = g1 ∨ g = g2) →
      μ[X | MeasurableSpace.comap g inferInstance] =ᵐ[μ] 0 := by
    intro g hg
    refine (ae_eq_condExp_of_forall_setIntegral_eq (le_top' _) Integrable.of_finite
      (by intro s _ _; exact integrableOn_zero) ?_ aestronglyMeasurable_zero).symm
    intro s hs _
    obtain ⟨t, -, rfl⟩ := hs
    simp only [Pi.zero_apply, integral_zero]
    exact (integral_g g hg t).symm
  unfold A
  split_ifs
  · exact key g1 (Or.inl rfl)
  · exact key g2 (Or.inr rfl)

lemma meas_of (m : MeasurableSpace Ω) (n : ℕ) (h1 : A n ≤ m) (h2 : A (n + 1) ≤ m) :
    Measurable[m] g1 ∧ Measurable[m] g2 := by
  have c1 : Measurable[MeasurableSpace.comap g1 inferInstance] g1 := comap_measurable g1
  have c2 : Measurable[MeasurableSpace.comap g2 inferInstance] g2 := comap_measurable g2
  unfold A at h1 h2
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h' : (n + 1) % 2 = 1 := by omega
    rw [if_neg (by omega)] at h1
    rw [if_pos h'] at h2
    exact ⟨c1.mono h2 le_rfl, c2.mono h1 le_rfl⟩
  · have h' : ¬ (n + 1) % 2 = 1 := by omega
    rw [if_pos h] at h1
    rw [if_neg h'] at h2
    exact ⟨c1.mono h1 le_rfl, c2.mono h2 le_rfl⟩

lemma X_eq : X = fun ω => if g1 ω = g2 ω then (1 : ℝ) else -1 := by
  funext ω
  rcases ω with ⟨a, b⟩
  cases a <;> cases b <;> simp [X, g1, g2]

lemma set_eq : {ω : Ω | g1 ω = g2 ω} =
    (g1 ⁻¹' {true} ∩ g2 ⁻¹' {true}) ∪ (g1 ⁻¹' {false} ∩ g2 ⁻¹' {false}) := by
  ext ω
  rcases ω with ⟨a, b⟩
  cases a <;> cases b <;> simp [g1, g2]

lemma measX (m : MeasurableSpace Ω) (n : ℕ) (h1 : A n ≤ m) (h2 : A (n + 1) ≤ m) :
    Measurable[m] X := by
  obtain ⟨m1, m2⟩ := meas_of m n h1 h2
  rw [X_eq]
  have hs : MeasurableSet[m] {ω : Ω | g1 ω = g2 ω} := by
    rw [set_eq]
    exact ((m1 (measurableSet_singleton true)).inter (m2 (measurableSet_singleton true))).union
      ((m1 (measurableSet_singleton false)).inter (m2 (measurableSet_singleton false)))
  exact Measurable.ite hs measurable_const measurable_const

lemma B_lt (q p : ℕ) (h : p < q) : μ[X | B A q p] = X := by
  have h1 : A p ≤ B A q p := by
    rw [B_eq_finset]; exact le_iSup₂ (f := fun n (_ : n ∈ Finset.Icc p q) => A n) p
      (Finset.mem_Icc.2 ⟨le_rfl, h.le⟩)
  have h2 : A (p + 1) ≤ B A q p := by
    rw [B_eq_finset]; exact le_iSup₂ (f := fun n (_ : n ∈ Finset.Icc p q) => A n) (p + 1)
      (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  exact condExp_of_stronglyMeasurable (le_top' _)
    (measX _ p h1 h2).stronglyMeasurable Integrable.of_finite

lemma integral_X : ∫ x, X x ∂μ = 0 := by
  have := integral_g g2 (Or.inr rfl) Set.univ
  rwa [Set.preimage_univ, Measure.restrict_univ] at this

lemma B_ge (q p : ℕ) (h : q ≤ p) : μ[X | B A q p] =ᵐ[μ] 0 := by
  rcases h.lt_or_eq with h | rfl
  · have hB : B A q p = ⊥ := by
      rw [B_eq_finset]
      have : Finset.Icc p q = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this]; simp
    rw [hB, condExp_bot', integral_X]
    exact Eventually.of_forall (fun _ => by simp)
  · have hB : B A q q = A q := by
      rw [B_eq_finset]; rw [Finset.Icc_self]; simp
    rw [hB]; exact condExp_A q

lemma u_val (q p : ℕ) : u μ A X q p = if p < q then 1 else 0 := by
  unfold u
  simp only [sq_abs]
  split_ifs with h
  · rw [B_lt q p h]
    have : (fun ω => (X ω - μ[X | A q] ω) ^ 2) =ᵐ[μ] fun _ => (1 : ℝ) := by
      filter_upwards [condExp_A q] with ω hω
      rw [hω]; rcases ω with ⟨a, b⟩; cases b <;> simp [X]
    rw [integral_congr_ae this]; simp
  · have : (fun ω => (μ[X | B A q p] ω - μ[X | A q] ω) ^ 2) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [B_ge q p (by omega), condExp_A q] with ω h1 h2
      rw [h1, h2]; simp
    rw [integral_congr_ae this]; simp

lemma Binf_ge (p : ℕ) : A p ≤ Binf A p ∧ A (p + 1) ≤ Binf A p := by
  unfold Binf
  exact ⟨le_iSup₂ (f := fun n (_ : p ≤ n) => A n) p le_rfl,
    le_iSup₂ (f := fun n (_ : p ≤ n) => A n) (p + 1) (by omega)⟩

theorem solution_main : ¬ Claim := by
  intro H
  have hA : ∀ n, A n ≤ (inferInstance : MeasurableSpace Ω) := fun n => le_top' _
  have hfin : ∀ n, {s : Set Ω | MeasurableSet[A n] s}.Finite := fun n => Set.toFinite _
  have hk : ∀ k p, k < p → A k ≤ Binf A p := by
    intro k p _
    obtain ⟨m1, m2⟩ := meas_of (Binf A p) p (Binf_ge p).1 (Binf_ge p).2
    unfold A
    split_ifs
    · exact m1.comap_le
    · exact m2.comap_le
  have hX : ∀ p, Measurable[Binf A p] X := fun p => measX _ p (Binf_ge p).1 (Binf_ge p).2
  have hu : ∀ q p, 1 ≤ p → u μ A X (q + 1) p = u μ A X q (p - 1) := by
    intro q p hp
    rw [u_val, u_val]
    by_cases h : p < q + 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  have ht : Tendsto (fun n => u μ A X (n + 1) 0 - u μ A X n 0) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [u_val, u_val, if_pos (by omega), if_pos (by omega)]
    ring
  have conv := H Ω μ A X hA hfin hk hX MemLp.of_discrete hu ht
  have zero : ∀ᵐ ω ∂μ, ∀ n, μ[X | A n] ω = 0 := ae_all_iff.2 (fun n => condExp_A n)
  have bad : ∀ᵐ ω ∂μ, False := by
    filter_upwards [conv, zero] with ω hc hz
    have h0 : Tendsto (fun n => μ[X | A n] ω) atTop (𝓝 0) := by
      simp only [hz]; exact tendsto_const_nhds
    have := tendsto_nhds_unique hc h0
    rcases ω with ⟨a, b⟩
    cases b <;> simp [X] at this
  rw [ae_iff] at bad
  simp at bad

end OMA.P_mo_149732

theorem OMA.solution : type_of% @OMA.S_mo_149732.main := OMA.P_mo_149732.solution_main
