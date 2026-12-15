import ShapeLAtomPartition
import Target

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.VertexConnectivity
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity connectivity_le_cut)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem ShapeLAtomPartition.induce_connected {A : Finset V} (hA : IsAtom G A) :
    (G.induce (A : Set V)).Connected := by
  classical
  obtain ⟨a, ha⟩ := hA.1.1
  let base : A := ⟨a,ha⟩
  have hreach (v : A) : (G.induce (A : Set V)).Reachable base v := by
    by_contra hnot
    let R := A.filter fun x => ∃ hx : x ∈ A,
      (G.induce (A : Set V)).Reachable base ⟨x,hx⟩
    have hsub : R ⊆ A := filter_subset _ _
    have haR : a ∈ R := mem_filter.mpr ⟨ha,ha,SimpleGraph.Reachable.refl _⟩
    have hvR : v.val ∉ R := fun h => by
      obtain ⟨_, hmem, hwalk⟩ := mem_filter.mp h
      exact hnot hwalk
    have hproper : R ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hvR (he.symm ▸ v.prop)⟩
    have hB : boundary G R ⊆ boundary G A := by
      intro y hy
      obtain ⟨hyR, x, hxR, hxy⟩ := mem_boundary.mp hy
      refine mem_boundary.mpr ⟨?_, x, hsub hxR, hxy⟩
      intro hyA
      obtain ⟨_, hxA, hxr⟩ := mem_filter.mp hxR
      have hxy' : (G.induce (A : Set V)).Adj ⟨x,hxA⟩ ⟨y,hyA⟩ := hxy
      exact hyR (mem_filter.mpr ⟨hyA,hyA,hxr.trans hxy'.reachable⟩)
    have hO : (opposite G R).Nonempty := by
      obtain ⟨y,hy⟩ := hA.1.2.1
      refine ⟨y, mem_opposite.mpr ?_⟩
      intro hyR
      apply mem_opposite.mp hy
      rcases mem_closure.mp hyR with h | ⟨x,hx,hxy⟩
      · exact mem_closure.mpr (Or.inl (hsub h))
      · exact mem_closure.mpr (Or.inr ⟨x,hsub hx,hxy⟩)
    have hsize : (boundary G R).card = vertexConnectivity G := le_antisymm
      ((card_le_card hB).trans_eq hA.1.2.2)
      (connectivity_le_cut G (boundary_separates ⟨a,haR⟩ hO))
    exact (not_le_of_gt (card_lt_card hproper)) (hA.2 R ⟨⟨a,haR⟩,hO,hsize⟩)
  let : Nonempty A := ⟨base⟩
  exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩

omit [DecidableRel G.Adj] in
theorem ShapeLAtomPartition.standard_connectivity_eq :
    BasicPotocnikVertexConnectivity G = vertexConnectivity G := rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem ShapeLAtomPartition.standard_shapeL_iff (U : Finset V) :
    BasicPotocnikShapeL G U ↔ ShapeL G U := by
  constructor
  · rintro ⟨hp, hv, hn, hi, hc, hie, hce⟩
    exact ⟨hp, hv, hn, hi, hc, hie, hce⟩
  · intro h
    exact ⟨h.preserves,h.vertex_trans,h.no_adj_outside,h.internal_nonempty,h.cross_nonempty,
      h.internal_trans,h.cross_trans⟩
