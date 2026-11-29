namespace A186564EncodedCounts

open A186564Bridge A186564Codec A186564Vertical

theorem start_count_encoded (S : Finset ℕ) (classOf : ℕ → Fin 32)
    (hS : ∀ t : Triple, code t ∈ S ↔ hGood t)
    (hbound : ∀ x ∈ S, x < 27 ^ 7) (c : Fin 32) :
    ((Finset.univ : Finset Triple).filter
      (fun t => hGood t ∧ classOf (code t) = c)).card =
      (S.filter (fun x => classOf x = c)).card := by
  classical
  apply Finset.card_bij (fun t _ => code t)
  · intro t ht
    obtain ⟨_, ht⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(hS t).mpr ht.1, ht.2⟩
  · intro t _ u _ h
    exact code_injective h
  · intro x hx
    obtain ⟨hx, hc⟩ := Finset.mem_filter.mp hx
    obtain ⟨t, ht⟩ := code_surjective x (hbound x hx)
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ht⟩
    constructor
    · apply (hS t).mp
      rwa [ht]
    · rwa [ht]

theorem row_count_encoded (E : Finset ℕ) (classOf : ℕ → Fin 32)
    (hE : ∀ t : Triple, ∀ d : Row,
      pairCode t d ∈ E ↔ hGood t ∧ nextOK t d)
    (hbound : ∀ x ∈ E, x < 81 ^ 7)
    (t : Triple) (ht : hGood t) (c : Fin 32) :
    ((Finset.univ : Finset Row).filter (fun d =>
      nextOK t d ∧ classOf (code (TripleWindow.shift t d)) = c)).card =
      (E.filter (fun x => top 7 x = code t ∧ classOf (bottom 7 x) = c)).card := by
  classical
  apply Finset.card_bij (fun d _ => pairCode t d)
  · intro d hd
    obtain ⟨_, hd⟩ := Finset.mem_filter.mp hd
    apply Finset.mem_filter.mpr
    refine ⟨(hE t d).mpr ⟨ht, hd.1⟩, ?_⟩
    simpa only [top_pairCode, bottom_pairCode, true_and] using hd.2
  · intro d _ e _ he
    exact congrArg Prod.snd (pairCode_injective he)
  · intro x hx
    obtain ⟨hx, htop, hclass⟩ := Finset.mem_filter.mp hx
    obtain ⟨u, d, hud⟩ := pairCode_surjective x (hbound x hx)
    have hu : u = t := by
      apply code_injective
      calc
        code u = top 7 (pairCode u d) := (top_pairCode u d).symm
        _ = top 7 x := congrArg (top 7) hud
        _ = code t := htop
    subst u
    have hpair : pairCode t d ∈ E := by rwa [hud]
    refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hud⟩
    refine ⟨((hE t d).mp hpair).2, ?_⟩
    rwa [← bottom_pairCode, hud]

end A186564EncodedCounts
