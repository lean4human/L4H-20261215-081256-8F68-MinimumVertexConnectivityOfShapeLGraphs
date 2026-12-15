import ShapeLGlueOrbits

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.VertexConnectivity
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A U : Finset V} {k : ℕ}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem ShapeLGlue.left_mem {B : Finset V} (i : Fin k) (a : A) :
    Sum.inl (i,a) ∈ ShapeLGlue.copy_vertices A B k := by simp [ShapeLGlue.copy_vertices]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem ShapeLGlue.right_not_mem {B : Finset V} (w : B) :
    Sum.inr w ∉ ShapeLGlue.copy_vertices A B k := by simp [ShapeLGlue.copy_vertices]

def ShapeLGlue.layer {V : Type*} (A B : Finset V) {k : ℕ} (i : Fin k) :
    Finset (ShapeLGlue.Vertex A B k) :=
  univ.map ⟨fun a => .inl (i,a), fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem ShapeLGlue.mem_layer_left {B : Finset V} {i j : Fin k} {a : A} :
    Sum.inl (j,a) ∈ ShapeLGlue.layer A B i ↔ j = i := by
  constructor
  · intro h
    obtain ⟨b, _, heq⟩ := mem_map.mp h
    change Sum.inl (i,b) = Sum.inl (j,a) at heq
    exact (congrArg Prod.fst (Sum.inl.inj heq)).symm
  · intro h
    subst j
    exact mem_map.mpr ⟨a,mem_univ _,rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem ShapeLGlue.not_mem_layer_right {B : Finset V} {i : Fin k} {w : B} :
    Sum.inr w ∉ ShapeLGlue.layer A B i := by simp [ShapeLGlue.layer]

theorem ShapeLGlue.layer_fragment (hA : IsAtom G A) (hk : 2 ≤ k)
    (heq : vertexConnectivity (ShapeLGlue.graph G A (boundary G A) k) = vertexConnectivity G)
    (i : Fin k) :
    IsFragment (ShapeLGlue.graph G A (boundary G A) k) (ShapeLGlue.layer A (boundary G A) i) := by
  classical
  let B := boundary G A
  let H := ShapeLGlue.graph G A B k
  let L := ShapeLGlue.layer A B i
  obtain ⟨a,ha⟩ := hA.1.1
  let a' : A := ⟨a,ha⟩
  have hnon : L.Nonempty := ⟨.inl (i,a'),ShapeLGlue.mem_layer_left.mpr rfl⟩
  let j : Fin k := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj : j ≠ i := by
    intro hj'
    have hv := congrArg Fin.val hj'
    by_cases hi : i.val = 0
    · simp [j,hi] at hv
    · simp [j,hi,Ne.symm hi] at hv
  have hopp : (opposite H L).Nonempty := by
    refine ⟨.inl (j,a'),mem_opposite.mpr ?_⟩
    intro h
    rcases mem_closure.mp h with hm | ⟨z,hz,hadj⟩
    · exact hj (ShapeLGlue.mem_layer_left.mp hm)
    · rcases z with ⟨l,b⟩ | w
      · have hli : l = i := ShapeLGlue.mem_layer_left.mp hz
        have hlj : l = j := hadj.1
        exact hj (hlj.symm.trans hli)
      · exact ShapeLGlue.not_mem_layer_right hz
  have hb : boundary H L = ShapeLGlue.boundary_vertices A B k := by
    ext z
    rcases z with ⟨j,b⟩ | w
    · have hnot : Sum.inl (j,b) ∉ boundary H L := by
        intro h
        obtain ⟨hjL,z,hz,hzj⟩ := mem_boundary.mp h
        rcases z with ⟨l,c⟩ | v
        · have hli : l = i := ShapeLGlue.mem_layer_left.mp hz
          have hlj : l = j := hzj.1
          exact hjL (ShapeLGlue.mem_layer_left.mpr (hlj.symm.trans hli))
        · exact ShapeLGlue.not_mem_layer_right hz
      simp [hnot, ShapeLGlue.boundary_vertices]
    · obtain ⟨_,v,hv,hvw⟩ := mem_boundary.mp w.prop
      have hm : Sum.inr w ∈ boundary H L := mem_boundary.mpr
        ⟨ShapeLGlue.not_mem_layer_right, .inl (i,⟨v,hv⟩),ShapeLGlue.mem_layer_left.mpr rfl,hvw⟩
      simp [hm,ShapeLGlue.boundary_vertices]
  refine ⟨hnon,hopp,?_⟩
  change (boundary H L).card = vertexConnectivity H
  rw [hb, ShapeLGlue.boundary_vertices, card_map, card_univ, Fintype.card_coe, heq]
  exact hA.1.2.2

omit [Fintype V] [DecidableRel G.Adj] in
theorem ShapeLGlue.atom_has_left {d : ℕ} {B : Finset V}
    {M : Finset (ShapeLGlue.Vertex A B k)}
    (hM : IsAtom (ShapeLGlue.graph G A B k) M)
    (hreg : ∀ v, (ShapeLGlue.graph G A B k).degree v = d)
    (hlt : vertexConnectivity (ShapeLGlue.graph G A B k) < d) :
    ∃ i : Fin k, ∃ a : A, Sum.inl (i,a) ∈ M := by
  classical
  let H := ShapeLGlue.graph G A B k
  obtain ⟨v,hv⟩ := hM.1.1
  rcases v with ⟨i,a⟩ | w
  · exact ⟨i,a,hv⟩
  · have hex : ∃ z ∈ M, H.Adj (.inr w) z := by
      by_contra hn
      have hsub : H.neighborFinset (.inr w) ⊆ boundary H M := by
        intro z hz
        have hwz := (H.mem_neighborFinset _ _).mp hz
        exact mem_boundary.mpr ⟨fun hz' => hn ⟨z,hz',hwz⟩, .inr w,hv,hwz⟩
      have hle := card_le_card hsub
      rw [H.card_neighborFinset_eq_degree, hreg, hM.1.2.2] at hle
      omega
    obtain ⟨z,hz,hadj⟩ := hex
    rcases z with ⟨i,a⟩ | b
    · exact ⟨i,a,hz⟩
    · exact False.elim hadj

theorem ShapeLGlue.atom_cover_iff (hA : IsAtom G A) (hL : ShapeL G U) (hsub : A ⊆ U)
    {d : ℕ} (hk : 2 ≤ k)
    (heq : vertexConnectivity (ShapeLGlue.graph G A (boundary G A) k) = vertexConnectivity G)
    (hreg : ∀ v, (ShapeLGlue.graph G A (boundary G A) k).degree v = d)
    (hlt : vertexConnectivity G < d) :
    ∀ z : ShapeLGlue.Vertex A (boundary G A) k,
      z ∈ ShapeLGlue.copy_vertices A (boundary G A) k ↔
      ∃ M, IsAtom (ShapeLGlue.graph G A (boundary G A) k) M ∧ z ∈ M := by
  classical
  let H := ShapeLGlue.graph G A (boundary G A) k
  have hlt' : vertexConnectivity H < d := heq.trans_lt hlt
  obtain ⟨a,ha⟩ := hA.1.1
  have hnon : Nonempty (ShapeLGlue.Vertex A (boundary G A) k) :=
    ⟨.inl (⟨0,by omega⟩,⟨a,ha⟩)⟩
  obtain ⟨M,hM⟩ := exists_atom_of_vertexConnectivity_lt_degree hreg hnon hlt'
  obtain ⟨i,b,hb⟩ := ShapeLGlue.atom_has_left hM hreg hlt'
  intro z
  constructor
  · intro hz
    rcases z with ⟨j,c⟩ | w
    · obtain ⟨f,hf⟩ := ShapeLGlue.left_trans hA hL hsub i j b c
      exact ⟨_,hM.map f,mem_map.mpr ⟨.inl (i,b),hb,hf⟩⟩
    · exact (ShapeLGlue.right_not_mem w hz).elim
  · rintro ⟨N,hN,hz⟩
    obtain ⟨j,c,hc⟩ := ShapeLGlue.atom_has_left hN hreg hlt'
    have hF := ShapeLGlue.layer_fragment hA hk heq j
    have hNM := hN.subset_of_inter_nonempty hF
      ⟨.inl (j,c),mem_inter.mpr ⟨hc,ShapeLGlue.mem_layer_left.mpr rfl⟩⟩
    rcases z with ⟨l,x⟩ | w
    · exact ShapeLGlue.left_mem l x
    · exact (ShapeLGlue.not_mem_layer_right (hNM hz)).elim
