import OMAStatements.S_mo_482071

/-!
Proof of mo-482071. Lower bound: write each hyperplane as the kernel of a nonzero functional,
pick functionals among them forming a basis of the dual space (coordinates on V), and show by
induction on the dimension that for any q - 2 further nonzero forms some point with all
coordinates nonzero avoids all of them. Upper bound: the coordinate hyperplanes x_2 = 0, ..., x_n = 0
together with the q hyperplanes x_1 = c x_2 for c in F.
-/

namespace OMA.D_mo_482071

open Module

section Key

variable {F : Type*} [Field F] [Fintype F]

/-- If `L` holds at most `q - 2` nonzero coefficient vectors, then some point `y` of `F^N`
with all coordinates nonzero satisfies `∑ j, a j * y j ≠ 0` for every `a ∈ L`. -/
theorem key : ∀ (N : ℕ) (L : Finset (Fin N → F)), (0 : Fin N → F) ∉ L →
    L.card + 2 ≤ Fintype.card F →
    ∃ y : Fin N → F, (∀ j, y j ≠ 0) ∧ ∀ a ∈ L, ∑ j, a j * y j ≠ 0 := by
  classical
  intro N
  induction N with
  | zero =>
    intro L h0 _
    refine ⟨0, fun j => j.elim0, fun a ha => ?_⟩
    have : a = 0 := funext (fun j => j.elim0)
    exact absurd (this ▸ ha) h0
  | succ N ih =>
    intro L h0 hc
    obtain ⟨y', hy'0, hy'L⟩ := ih ((L.filter (fun a => a 0 = 0)).image Fin.tail) (by
      intro hmem
      obtain ⟨a, ha, hta⟩ := Finset.mem_image.1 hmem
      rw [Finset.mem_filter] at ha
      apply h0
      have : a = 0 := by
        funext j
        refine Fin.cases ha.2 (fun j => ?_) j
        exact congrFun hta j
      exact this ▸ ha.1) (by
      have h1 := Finset.card_image_le (s := L.filter (fun a => a 0 = 0)) (f := Fin.tail)
      have h2 := Finset.card_filter_le L (fun a => a 0 = 0)
      omega)
    obtain ⟨z, hz⟩ : ∃ z, z ∉ insert 0 ((L.filter (fun a => a 0 ≠ 0)).image
        (fun a => -(∑ j, Fin.tail a j * y' j) / a 0)) := by
      by_contra h
      simp only [not_exists, not_not] at h
      have hsub := Finset.card_le_card (fun z (_ : z ∈ (Finset.univ : Finset F)) => h z)
      rw [Finset.card_univ] at hsub
      have h1 := Finset.card_insert_le (0 : F) ((L.filter (fun a => a 0 ≠ 0)).image
        (fun a => -(∑ j, Fin.tail a j * y' j) / a 0))
      have h2 := Finset.card_image_le (s := L.filter (fun a => a 0 ≠ 0))
        (f := fun a => -(∑ j, Fin.tail a j * y' j) / a 0)
      have h3 := Finset.card_filter_le L (fun a => a 0 ≠ 0)
      omega
    refine ⟨Fin.cons z y', ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]
        intro h
        exact hz (by rw [h]; exact Finset.mem_insert_self 0 _)
      · simp only [Fin.cons_succ]
        exact hy'0 j
    · intro a ha
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      by_cases ha0 : a 0 = 0
      · rw [ha0, zero_mul, zero_add]
        exact hy'L (Fin.tail a) (Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, ha0⟩, rfl⟩)
      · intro hsum
        apply hz
        apply Finset.mem_insert_of_mem
        refine Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, ha0⟩, ?_⟩
        have : ∑ j, Fin.tail a j * y' j = -(a 0 * z) := by
          simp only [Fin.tail]
          linear_combination hsum
        rw [this, neg_neg, mul_div_cancel_left₀ _ ha0]

/-- `key` for an arbitrary finite index type. -/
theorem key' {ι : Type*} [Fintype ι] (L : Finset (ι → F)) (h0 : (0 : ι → F) ∉ L)
    (hc : L.card + 2 ≤ Fintype.card F) :
    ∃ y : ι → F, (∀ j, y j ≠ 0) ∧ ∀ a ∈ L, ∑ j, a j * y j ≠ 0 := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨y, hy0, hyL⟩ := key (Fintype.card ι) (L.image (fun a => a ∘ e.symm)) (by
      intro h
      obtain ⟨a, ha, ha0⟩ := Finset.mem_image.1 h
      apply h0
      have : a = 0 := by
        funext j
        have := congrFun ha0 (e j)
        simpa using this
      exact this ▸ ha) (by
      have := Finset.card_image_le (s := L) (f := fun a => a ∘ e.symm)
      omega)
  refine ⟨y ∘ e, fun j => hy0 (e j), fun a ha => ?_⟩
  have h1 := hyL (a ∘ e.symm) (Finset.mem_image_of_mem _ ha)
  have h2 : ∑ j, a j * (y ∘ e) j = ∑ k, (a ∘ e.symm) k * y k := by
    rw [← Equiv.sum_comp e]
    simp
  rw [h2]
  exact h1

end Key

section Linear

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

theorem finrank_ker_add_one (f : Module.Dual F V) (hf : f ≠ 0) :
    finrank F (LinearMap.ker f) + 1 = finrank F V := by
  have h := LinearMap.finrank_range_add_finrank_ker f
  have h1 : finrank F (LinearMap.range f) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range f)
    rwa [Module.finrank_self] at this
  have h2 : finrank F (LinearMap.range f) ≠ 0 := by
    intro h0
    rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    exact hf h0
  omega

theorem exists_dual_ker_eq (W : Submodule F V) (hW : finrank F W + 1 = finrank F V) :
    ∃ f : Module.Dual F V, f ≠ 0 ∧ LinearMap.ker f = W := by
  have hlt : W < ⊤ := by
    apply lt_top_iff_ne_top.2
    intro h
    rw [h, finrank_top] at hW
    omega
  obtain ⟨f, hf, hle⟩ := W.exists_le_ker_of_lt_top hlt
  refine ⟨f, hf, (Submodule.eq_of_le_of_finrank_eq hle ?_).symm⟩
  have := finrank_ker_add_one f hf
  omega

theorem upper (k : ℕ) (hn : finrank F V = k + 2) :
    ∃ W : (F ⊕ Fin (k + 1)) → Submodule F V,
      (∀ i, finrank F (W i) + 1 = finrank F V) ∧ (∀ x, ∃ i, x ∈ W i) ∧
      (∀ x, (∀ i, x ∈ W i) → x = 0) := by
  classical
  let b := Module.finBasisOfFinrankEq F V hn
  let G : F ⊕ Fin (k + 1) → Module.Dual F V := fun ι => match ι with
    | Sum.inl c => b.coord 0 - c • b.coord 1
    | Sum.inr j => b.coord j.succ
  refine ⟨fun ι => LinearMap.ker (G ι), ?_, ?_, ?_⟩
  · rintro (c | j)
    · apply finrank_ker_add_one
      intro h
      have := LinearMap.congr_fun h (b 0)
      simp [G] at this
    · apply finrank_ker_add_one
      intro h
      have := LinearMap.congr_fun h (b j.succ)
      simp [G] at this
  · intro x
    by_cases h1 : b.coord 1 x = 0
    · refine ⟨Sum.inr 0, ?_⟩
      simp [G, h1]
    · refine ⟨Sum.inl (b.coord 0 x / b.coord 1 x), ?_⟩
      have h1' : b.repr x 1 ≠ 0 := by simpa using h1
      simp only [G, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        Basis.coord_apply]
      rw [div_mul_cancel₀ _ h1', sub_self]
  · intro x hx
    rw [← b.forall_coord_eq_zero_iff]
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · have := hx (Sum.inl 0)
      simpa [G] using this
    · have := hx (Sum.inr j)
      simpa [G] using this

variable [Fintype F]

theorem lower (m : ℕ) (W : Fin m → Submodule F V)
    (hW : ∀ i, finrank F (W i) + 1 = finrank F V)
    (hcov : ∀ x : V, ∃ i, x ∈ W i) (hinf : ∀ x : V, (∀ i, x ∈ W i) → x = 0) :
    finrank F V + Fintype.card F ≤ m + 1 := by
  classical
  choose f hf0 hfW using fun i => exists_dual_ker_eq (W i) (hW i)
  have hmem : ∀ i x, x ∈ W i ↔ f i x = 0 := by
    intro i x
    rw [← hfW i, LinearMap.mem_ker]
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' F f
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let Ψ : V →ₗ[F] (κ → F) := LinearMap.pi (fun k => f (a k))
  have hΨ : ∀ x k, Ψ x k = f (a k) x := fun x k => rfl
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    apply hinf x
    intro i
    rw [hmem]
    have hle : Submodule.span F (Set.range f) ≤ LinearMap.ker (Module.Dual.eval F V x) := by
      rw [← hsp, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, Module.Dual.eval_apply, Function.comp]
      rw [LinearMap.mem_ker] at hx
      exact congrFun hx k
    have := hle (Submodule.subset_span ⟨i, rfl⟩)
    simpa using this
  have hc1 : finrank F V ≤ Fintype.card κ := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have hc2 : Fintype.card κ ≤ finrank F V := by
    have := hli.fintype_card_le_finrank
    rwa [Subspace.dual_finrank_eq] at this
  have hsurj : Function.Surjective Ψ := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).1 hinj
    rw [Module.finrank_fintype_fun_eq_card]
    omega
  have hrep : ∀ i, ∃ c : κ → F, ∑ k, c k • f (a k) = f i := by
    intro i
    have : f i ∈ Submodule.span F (Set.range (f ∘ a)) := hsp ▸ Submodule.subset_span ⟨i, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun F).1 this
  choose c hc using hrep
  by_contra hlt
  rw [not_le] at hlt
  have hJ : ((Finset.univ.image a)ᶜ).card + Fintype.card κ = m := by
    have h1 : (Finset.univ.image a).card = Fintype.card κ := by
      rw [Finset.card_image_of_injective _ ha, Finset.card_univ]
    have h2 := Finset.card_le_univ (Finset.univ.image a)
    rw [Finset.card_compl, Fintype.card_fin]
    rw [Fintype.card_fin] at h2
    omega
  obtain ⟨y, hy0, hyL⟩ := key' (((Finset.univ.image a)ᶜ).image c) (by
      intro h0
      obtain ⟨i, _, hci⟩ := Finset.mem_image.1 h0
      apply hf0 i
      rw [← hc i, hci]
      simp) (by
      have := Finset.card_image_le (s := (Finset.univ.image a)ᶜ) (f := c)
      omega)
  obtain ⟨x, hx⟩ := hsurj y
  obtain ⟨i, hi⟩ := hcov x
  rw [hmem] at hi
  by_cases hia : ∃ k, a k = i
  · obtain ⟨k, rfl⟩ := hia
    apply hy0 k
    rw [← hx, hΨ]
    exact hi
  · apply hyL (c i) (Finset.mem_image_of_mem _ (by simpa using hia))
    calc ∑ j, c i j * y j = (∑ k, c i k • f (a k)) x := by
          rw [LinearMap.sum_apply]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [LinearMap.smul_apply, smul_eq_mul, ← hx]
          rfl
      _ = f i x := by rw [hc i]
      _ = 0 := hi

end Linear

end OMA.D_mo_482071

open OMA.D_mo_482071 in
theorem OMA.solution : type_of% @OMA.S_mo_482071.main := by
  intro F V _ _ _ _ _ n q hn hq h2
  subst hn hq
  constructor
  · obtain ⟨k, hk⟩ : ∃ k, Module.finrank F V = k + 2 := ⟨Module.finrank F V - 2, by omega⟩
    obtain ⟨W, hW1, hW2, hW3⟩ := upper k hk
    have hcard : Fintype.card (F ⊕ Fin (k + 1)) =
        Module.finrank F V + Fintype.card F - 1 := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    let e := Fintype.equivFinOfCardEq hcard
    rw [Set.mem_ofPred_eq]
    refine ⟨fun i => W (e.symm i), fun i => ?_, ?_, ?_⟩
    · have := hW1 (e.symm i)
      show Module.finrank F (W (e.symm i)) = _
      omega
    · apply Set.eq_univ_of_forall
      intro x
      obtain ⟨ι, hι⟩ := hW2 x
      exact Set.mem_iUnion.2 ⟨e ι, by simpa using hι⟩
    · rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_iInf] at hx
      rw [Submodule.mem_bot]
      exact hW3 x (fun ι => by simpa using hx (e ι))
  · intro m hm
    rw [Set.mem_ofPred_eq] at hm
    obtain ⟨W, hW1, hW2, hW3⟩ := hm
    have := lower m W (fun i => by have := hW1 i; omega)
      (fun x => by
        have hx : x ∈ ⋃ i, (W i : Set V) := hW2 ▸ Set.mem_univ x
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
        exact ⟨i, hi⟩)
      (fun x hx => by
        have hx' : x ∈ ⨅ i, W i := Submodule.mem_iInf _ |>.2 hx
        rw [hW3] at hx'
        exact (Submodule.mem_bot F).1 hx')
    omega

