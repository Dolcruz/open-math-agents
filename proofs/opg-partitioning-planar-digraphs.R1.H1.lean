import OMAReductions.R_opg_partitioning_planar_digraphs_R1

/-!
An induced drawing retains the original vertex positions and edge arcs. Mapping an
induced edge to its original endpoints is injective, so distinct induced edges
inherit the nonintersecting-interior condition as well as every endpoint and
vertex-avoidance condition. This proves the exact plane-drawing predicate from
statements/opg-partitioning-planar-digraphs.lean (source formalization by @pyaf).
-/

open OMA.S_opg_partitioning_planar_digraphs

theorem OMA.solution : OMA.R_opg_partitioning_planar_digraphs_R1.H1 := by
  intro V G S h
  obtain ⟨pos, arc, hpos, hinj, hend, havoid, hdis⟩ := h
  let H : SimpleGraph S := SimpleGraph.fromRel (fun a b : S => G.Adj a.1 b.1)
  have hmap : ∀ e : Sym2 S, e ∈ H.edgeSet →
      Sym2.map Subtype.val e ∈ (SimpleGraph.fromRel G.Adj).edgeSet := by
    intro e
    induction e using Sym2.inductionOn with
    | hf a b =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj, Sym2.map_mk]
      intro he
      exact ⟨fun heq => he.1 (Subtype.ext heq), he.2⟩
  let mapEdge : H.edgeSet → (SimpleGraph.fromRel G.Adj).edgeSet :=
    fun e => ⟨Sym2.map Subtype.val e.1, hmap e.1 e.2⟩
  have hmapinj : Function.Injective mapEdge := by
    intro e f hef
    apply Subtype.ext
    apply Sym2.map.injective Subtype.val_injective
    exact congrArg Subtype.val hef
  refine ⟨fun v => pos v.1, fun e => arc (mapEdge e),
    hpos.comp Subtype.val_injective, fun e => hinj (mapEdge e), ?_, ?_, ?_⟩
  · intro e
    change Sym2.map (pos ∘ Subtype.val) e.1 = _
    rw [← Sym2.map_map]
    exact hend (mapEdge e)
  · intro e t ht v
    exact havoid (mapEdge e) t ht v.1
  · intro e f hef s t hs ht
    exact hdis (mapEdge e) (mapEdge f) (fun heq => hef (hmapinj heq)) s t hs ht
