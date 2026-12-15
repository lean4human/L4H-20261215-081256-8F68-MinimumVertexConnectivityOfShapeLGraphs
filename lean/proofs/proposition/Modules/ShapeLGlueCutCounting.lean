import ShapeLGlue

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.VertexConnectivity
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity connectivity_le_cut)

variable {V : Type*} [DecidableEq V] {A B : Finset V} {k : ℕ}

def ShapeLGlue.leftCut (C : Finset (ShapeLGlue.Vertex A B k)) (i : Fin k) : Finset A :=
  univ.filter fun a => Sum.inl (i,a) ∈ C

def ShapeLGlue.rightSide (C : Finset (ShapeLGlue.Vertex A B k))
    (color : ShapeLGlue.Vertex A B k → Bool) (s : Bool) : Finset B :=
  univ.filter fun w => Sum.inr w ∉ C ∧ color (Sum.inr w) = s

theorem ShapeLGlue.cut_card (C : Finset (ShapeLGlue.Vertex A B k)) :
    C.toRight.card + ∑ i : Fin k, (ShapeLGlue.leftCut C i).card = C.card := by
  have hcount : C.toLeft.card = ∑ i : Fin k,
      (C.toLeft.filter fun p => p.1 = i).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have hfiber (i : Fin k) :
      C.toLeft.filter (fun p => p.1 = i) =
        (ShapeLGlue.leftCut C i).map ⟨Prod.mk i, Prod.mk_right_injective i⟩ := by
    ext ⟨j,a⟩
    simp only [mem_filter, mem_toLeft, mem_map, Function.Embedding.coeFn_mk,
      ShapeLGlue.leftCut, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨hm, rfl⟩
      exact ⟨a,hm,rfl,rfl⟩
    · rintro ⟨b, hb, rfl, rfl⟩
      exact ⟨hb,rfl⟩
  simp only [hfiber, card_map] at hcount
  rw [← hcount, add_comm, card_toLeft_add_card_toRight]

theorem ShapeLGlue.right_card (C : Finset (ShapeLGlue.Vertex A B k))
    (color : ShapeLGlue.Vertex A B k → Bool) (s : Bool) :
    (ShapeLGlue.rightSide C color s).card + (ShapeLGlue.rightSide C color (!s)).card +
      C.toRight.card = B.card := by
  have hdis : Disjoint (ShapeLGlue.rightSide C color s) (ShapeLGlue.rightSide C color (!s)) := by
    apply Finset.disjoint_left.mpr
    intro w hw hz
    have hs := (mem_filter.mp hw).2.2
    have ht := (mem_filter.mp hz).2.2
    cases s <;> simp_all
  have hun : ShapeLGlue.rightSide C color s ∪ ShapeLGlue.rightSide C color (!s) =
      (univ : Finset B) \ C.toRight := by
    ext w
    cases s <;> cases hc : color (Sum.inr w) <;> simp [ShapeLGlue.rightSide, hc]
  rw [← card_union_of_disjoint hdis, hun, card_sdiff_of_subset (subset_univ _), card_univ,
    Fintype.card_coe]
  exact Nat.sub_add_cancel (by
    simpa only [card_univ, Fintype.card_coe] using (card_le_card (subset_univ C.toRight)))

theorem ShapeLGlue.side_budget [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hA : IsAtom G A)
    (C : Finset (ShapeLGlue.Vertex A (boundary G A) k))
    (color : ShapeLGlue.Vertex A (boundary G A) k → Bool)
    (hclosed : ∀ {u v}, u ∉ C → v ∉ C → (ShapeLGlue.graph G A (boundary G A) k).Adj u v →
      color u = color v)
    {i : Fin k} {a : A} (ha : Sum.inl (i,a) ∉ C) :
    (ShapeLGlue.rightSide C color (!(color (Sum.inl (i,a))))).card ≤
      (ShapeLGlue.leftCut C i).card := by
  classical
  let s := color (Sum.inl (i,a))
  let P : Finset A := univ.filter fun b => Sum.inl (i,b) ∉ C ∧ color (Sum.inl (i,b)) = s
  let eA : A ↪ V := Function.Embedding.subtype _
  let eB : boundary G A ↪ V := Function.Embedding.subtype _
  let R := P.map eA
  let D := (ShapeLGlue.leftCut C i).map eA
  let W := (C.toRight ∪ ShapeLGlue.rightSide C color s).map eB
  have hP : R.Nonempty := ⟨a.val,mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha,rfl⟩,rfl⟩⟩
  have hsub : R ⊆ A := by
    intro v hv
    obtain ⟨b, _, rfl⟩ := mem_map.mp hv
    exact b.prop
  have hO : (opposite G R).Nonempty := by
    obtain ⟨z, hz⟩ := hA.1.2.1
    refine ⟨z,mem_opposite.mpr ?_⟩
    intro hzR
    apply mem_opposite.mp hz
    rcases mem_closure.mp hzR with h | ⟨v,hv,hvz⟩
    · exact mem_closure.mpr (Or.inl (hsub h))
    · exact mem_closure.mpr (Or.inr ⟨v,hsub hv,hvz⟩)
  have hB : boundary G R ⊆ D ∪ W := by
    intro z hz
    obtain ⟨hzR, y, hy, hyz⟩ := mem_boundary.mp hz
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    obtain ⟨_, hbC, hbS⟩ := mem_filter.mp hb
    by_cases hzA : z ∈ A
    · let zA : A := ⟨z,hzA⟩
      apply mem_union_left W
      apply mem_map.mpr
      refine ⟨zA, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      by_contra hzC
      have hadj : (ShapeLGlue.graph G A (boundary G A) k).Adj
          (Sum.inl (i,b)) (Sum.inl (i,zA)) := ⟨rfl,hyz⟩
      have he : color (Sum.inl (i,zA)) = s := (hclosed hbC hzC hadj).symm.trans hbS
      exact hzR (mem_map.mpr ⟨zA,mem_filter.mpr ⟨mem_univ _,hzC,he⟩,rfl⟩)
    · let zw : boundary G A := ⟨z,mem_boundary.mpr ⟨hzA, b.val,b.prop,hyz⟩⟩
      apply mem_union_right D
      apply mem_map.mpr
      refine ⟨zw, ?_, rfl⟩
      by_cases hzC : Sum.inr zw ∈ C
      · exact mem_union_left _ (mem_toRight.mpr hzC)
      · have hadj : (ShapeLGlue.graph G A (boundary G A) k).Adj
            (Sum.inl (i,b)) (Sum.inr zw) := hyz
        have he : color (Sum.inr zw) = s := (hclosed hbC hzC hadj).symm.trans hbS
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hzC,he⟩)
  have hcut : vertexConnectivity G ≤ (boundary G R).card :=
    connectivity_le_cut G (boundary_separates hP hO)
  have hlim : vertexConnectivity G ≤
      (ShapeLGlue.leftCut C i).card + C.toRight.card + (ShapeLGlue.rightSide C color s).card := by
    refine hcut.trans ((card_le_card hB).trans ((card_union_le _ _).trans ?_))
    simp only [D, W, card_map]
    exact (Nat.add_le_add_left (card_union_le _ _) _).trans_eq (Nat.add_assoc _ _ _).symm
  have hparts := ShapeLGlue.right_card C color s
  rw [hA.1.2.2] at hparts
  dsimp [s] at hlim hparts ⊢
  omega
