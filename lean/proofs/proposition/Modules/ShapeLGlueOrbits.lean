import ShapeLGlueConnectivity

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.VertexConnectivity
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)

variable {V : Type*} {G : SimpleGraph V} {A B U : Finset V} {k : ℕ}

def ShapeLGlue.lift (f : G ≃g G) (π : Equiv.Perm (Fin k))
    (hA : ∀ a, a ∈ A ↔ f a ∈ A) (hB : ∀ w, w ∈ B ↔ f w ∈ B) :
    ShapeLGlue.graph G A B k ≃g ShapeLGlue.graph G A B k := by
  let eA : A ≃ A := f.toEquiv.subtypeEquiv hA
  let eB : B ≃ B := f.toEquiv.subtypeEquiv hB
  refine ⟨Equiv.sumCongr (Equiv.prodCongr π eA) eB, ?_⟩
  rintro (⟨i,a⟩ | w) (⟨j,b⟩ | z)
  · change (π i = π j ∧ G.Adj (f a.val) (f b.val)) ↔ i = j ∧ G.Adj a.val b.val
    exact and_congr π.injective.eq_iff f.map_adj_iff
  · exact f.map_adj_iff
  · exact f.map_adj_iff
  · exact Iff.rfl

theorem ShapeLGlue.lift_left (f : G ≃g G) (π : Equiv.Perm (Fin k))
    (hA : ∀ a, a ∈ A ↔ f a ∈ A) (hB : ∀ w, w ∈ B ↔ f w ∈ B)
    (i : Fin k) (a : A) :
    ShapeLGlue.lift f π hA hB (.inl (i,a)) =
      .inl (π i,⟨f a.val,(hA _).mp a.prop⟩) := rfl

theorem ShapeLGlue.lift_right (f : G ≃g G) (π : Equiv.Perm (Fin k))
    (hA : ∀ a, a ∈ A ↔ f a ∈ A) (hB : ∀ w, w ∈ B ↔ f w ∈ B) (w : B) :
    ShapeLGlue.lift f π hA hB (.inr w) = .inr ⟨f w.val,(hB _).mp w.prop⟩ := rfl

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem ShapeLGlue.stabilizes_atom (hA : IsAtom G A) {a b : V}
    (ha : a ∈ A) (hb : b ∈ A) {f : G ≃g G} (hf : f a = b) :
    ∀ z, z ∈ A ↔ f z ∈ A := by
  have hmap : A.map f.toEquiv.toEmbedding = A := (hA.map f).eq_of_inter_nonempty hA
    ⟨b,mem_inter.mpr ⟨mem_map.mpr ⟨a,ha,hf⟩,hb⟩⟩
  intro z
  constructor
  · intro hz
    rw [← hmap]
    exact mem_map.mpr ⟨z,hz,rfl⟩
  · intro hz
    have hmem : f z ∈ A.map f.toEquiv.toEmbedding := hmap.symm ▸ hz
    obtain ⟨w,hw,heq⟩ := mem_map.mp hmem
    exact f.injective (show f w = f z from heq) ▸ hw

theorem ShapeLGlue.stabilizes_boundary {f : G ≃g G} (hf : ∀ v, v ∈ A ↔ f v ∈ A) :
    ∀ w, w ∈ boundary G A ↔ f w ∈ boundary G A := by
  intro w
  simp only [mem_boundary]
  constructor
  · rintro ⟨hw,a,ha,haw⟩
    exact ⟨fun h => hw ((hf _).mpr h), f a, (hf _).mp ha, f.map_adj_iff.mpr haw⟩
  · rintro ⟨hw,b,hb,hbw⟩
    obtain ⟨a,rfl⟩ := f.surjective b
    exact ⟨fun h => hw ((hf _).mp h), a, (hf _).mpr hb, f.map_adj_iff.mp hbw⟩

theorem ShapeLGlue.left_trans (hA : IsAtom G A) (hL : ShapeL G U) (hsub : A ⊆ U)
    (i j : Fin k) (a b : A) :
    ∃ f : ShapeLGlue.graph G A (boundary G A) k ≃g ShapeLGlue.graph G A (boundary G A) k,
      f (.inl (i,a)) = .inl (j,b) := by
  obtain ⟨f,hf⟩ := hL.vertex_trans (u := a.val) (v := b.val) (by simp [hsub a.prop,hsub b.prop])
  have hfA := ShapeLGlue.stabilizes_atom hA a.prop b.prop hf
  let g := ShapeLGlue.lift f (Equiv.swap i j) hfA (ShapeLGlue.stabilizes_boundary hfA)
  refine ⟨g, ?_⟩
  unfold g
  rw [ShapeLGlue.lift_left, Equiv.swap_apply_left]
  exact congrArg (fun z : A => Sum.inl (j,z)) (Subtype.ext hf)

theorem ShapeLGlue.inner_trans (hA : IsAtom G A) (hL : ShapeL G U) (hsub : A ⊆ U)
    (i j : Fin k) (a b x y : A) (hab : G.Adj a.val b.val) (hxy : G.Adj x.val y.val) :
    ∃ f : ShapeLGlue.graph G A (boundary G A) k ≃g ShapeLGlue.graph G A (boundary G A) k,
      (f (.inl (i,a)) = .inl (j,x) ∧ f (.inl (i,b)) = .inl (j,y)) ∨
      (f (.inl (i,a)) = .inl (j,y) ∧ f (.inl (i,b)) = .inl (j,x)) := by
  obtain ⟨f,hf⟩ := hL.internal_trans
    (hsub a.prop) (hsub b.prop) (hsub x.prop) (hsub y.prop) hab hxy
  have hfA : ∀ z, z ∈ A ↔ f z ∈ A :=
    hf.elim (fun h => ShapeLGlue.stabilizes_atom hA a.prop x.prop h.1)
      (fun h => ShapeLGlue.stabilizes_atom hA a.prop y.prop h.1)
  let g := ShapeLGlue.lift f (Equiv.swap i j) hfA (ShapeLGlue.stabilizes_boundary hfA)
  have hmap {u v : A} (h : f u.val = v.val) : g (.inl (i,u)) = .inl (j,v) := by
    unfold g
    rw [ShapeLGlue.lift_left, Equiv.swap_apply_left]
    exact congrArg (fun z : A => Sum.inl (j,z)) (Subtype.ext h)
  exact ⟨g, hf.elim (fun h => Or.inl ⟨hmap h.1,hmap h.2⟩) (fun h => Or.inr ⟨hmap h.1,hmap h.2⟩)⟩

theorem ShapeLGlue.cross_trans (hA : IsAtom G A) (hL : ShapeL G U) (hsub : A ⊆ U)
    (hB : ∀ w ∈ boundary G A, w ∉ U) (i j : Fin k) (a b : A) (w z : boundary G A)
    (haw : G.Adj a.val w.val) (hbz : G.Adj b.val z.val) :
    ∃ f : ShapeLGlue.graph G A (boundary G A) k ≃g ShapeLGlue.graph G A (boundary G A) k,
      f (.inl (i,a)) = .inl (j,b) ∧ f (.inr w) = .inr z := by
  obtain ⟨f,hfa,hfw⟩ := hL.cross_trans (hsub a.prop) (hB _ w.prop)
    (hsub b.prop) (hB _ z.prop) haw hbz
  have hfA := ShapeLGlue.stabilizes_atom hA a.prop b.prop hfa
  let g := ShapeLGlue.lift f (Equiv.swap i j) hfA (ShapeLGlue.stabilizes_boundary hfA)
  refine ⟨g, ?_, ?_⟩
  · unfold g
    rw [ShapeLGlue.lift_left, Equiv.swap_apply_left]
    exact congrArg (fun t : A => Sum.inl (j,t)) (Subtype.ext hfa)
  · unfold g
    rw [ShapeLGlue.lift_right]
    exact congrArg Sum.inr (Subtype.ext hfw)
