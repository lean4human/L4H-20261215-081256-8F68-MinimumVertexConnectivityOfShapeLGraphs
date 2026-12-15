import ShapeLGlueSmallCut

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.VertexConnectivity
open D5.S3.Combinatorics.Graph.MutualVisibility
  (vertexConnectivity connectivity_le_cut connectivity_attained Separates)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A : Finset V} {k : ℕ}

theorem ShapeLGlue.small_cut_preconnected {d t : ℕ}
    (hA : IsAtom G A) (hk : 2 ≤ k) (ht : t ≤ A.card) (hkt : d = k*t)
    (hlt : vertexConnectivity G < d)
    (hreg : ∀ v, (ShapeLGlue.graph G A (boundary G A) k).degree v = d)
    (C : Finset (ShapeLGlue.Vertex A (boundary G A) k)) (hC : C.card < vertexConnectivity G) :
    ((ShapeLGlue.graph G A (boundary G A) k).induce {v | v ∉ C}).Preconnected := by
  classical
  let H := ShapeLGlue.graph G A (boundary G A) k
  intro u v
  let color (z : ShapeLGlue.Vertex A (boundary G A) k) :=
    decide (∃ hz : z ∉ C, (H.induce {y | y ∉ C}).Reachable u ⟨z,hz⟩)
  have hclosed {y z} (hy : y ∉ C) (hz : z ∉ C) (hyz : H.Adj y z) : color y = color z := by
    apply Bool.eq_iff_iff.mpr
    simp only [color, decide_eq_true_eq]
    have h : (H.induce {r | r ∉ C}).Adj ⟨y,hy⟩ ⟨z,hz⟩ := hyz
    exact ⟨fun ⟨_, hy'⟩ => ⟨hz,hy'.trans h.reachable⟩,
      fun ⟨_, hz'⟩ => ⟨hy,hz'.trans h.symm.reachable⟩⟩
  have hu : color u.val = true := decide_eq_true ⟨u.prop, .refl _⟩
  have he := ShapeLGlue.small_cut_one_color hA hk ht hkt hlt hreg C hC color hclosed u.prop v.prop
  have hv : color v.val = true := he.symm.trans hu
  exact (of_decide_eq_true hv).elim fun _ hr => hr

theorem ShapeLGlue.boundary_cut (hA : IsAtom G A) (hk : 2 ≤ k) :
    Separates (ShapeLGlue.graph G A (boundary G A) k)
      (ShapeLGlue.boundary_vertices A (boundary G A) k) := by
  classical
  let B := boundary G A
  let H := ShapeLGlue.graph G A B k
  let C := ShapeLGlue.boundary_vertices A B k
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hij : j ≠ i := fun h => by have h' := congrArg Fin.val h; simp [i,j] at h'
  obtain ⟨a,ha⟩ := hA.1.1
  have hleft (l : Fin k) (b : A) : Sum.inl (l,b) ∉ C := by
    simp [C, ShapeLGlue.boundary_vertices]
  have hright (z : B) : Sum.inr z ∈ C := by
    simp [C, ShapeLGlue.boundary_vertices]
  let u : {v : ShapeLGlue.Vertex A B k // v ∉ C} := ⟨.inl (i,⟨a,ha⟩),hleft i _⟩
  let v : {v : ShapeLGlue.Vertex A B k // v ∉ C} := ⟨.inl (j,⟨a,ha⟩),hleft j _⟩
  right
  intro hpre
  obtain ⟨walk⟩ := hpre u v
  let S : Set {v : ShapeLGlue.Vertex A B k // v ∉ C} :=
    {z | ∃ b : A, z.val = Sum.inl (i,b)}
  have hs : u ∈ S := ⟨⟨a,ha⟩,rfl⟩
  have hclosed : ∀ x ∈ S, ∀ y, (H.induce {v | v ∉ C}).Adj x y → y ∈ S := by
    intro x hx y hxy
    obtain ⟨b,hxb⟩ := hx
    have hadj : H.Adj (Sum.inl (i,b)) y.val := hxb ▸ hxy
    rcases hy : y.val with ⟨l,b'⟩ | z
    · rw [hy] at hadj
      have hli : i = l := hadj.1
      exact ⟨b', hli.symm ▸ hy⟩
    · exact (y.prop (hy.symm ▸ hright z)).elim
  have hv : v ∈ S := BrooksSubcubic.mem_of_walk_closed _ S hclosed walk hs
  obtain ⟨b,hb⟩ := hv
  have hEq : (j, (⟨a,ha⟩ : A)) = (i,b) := Sum.inl.inj hb
  exact hij (congrArg Prod.fst hEq)

theorem ShapeLGlue.connectivity {d t : ℕ}
    (hA : IsAtom G A) (hk : 2 ≤ k) (ht : t ≤ A.card) (hkt : d = k*t)
    (hlt : vertexConnectivity G < d)
    (hreg : ∀ v, (ShapeLGlue.graph G A (boundary G A) k).degree v = d) :
    vertexConnectivity (ShapeLGlue.graph G A (boundary G A) k) = vertexConnectivity G := by
  classical
  let B := boundary G A
  let H := ShapeLGlue.graph G A B k
  have hup := connectivity_le_cut H (ShapeLGlue.boundary_cut hA hk)
  rw [ShapeLGlue.boundary_vertices, card_map, card_univ, Fintype.card_coe, hA.1.2.2] at hup
  obtain ⟨C,hC,hsep⟩ := connectivity_attained H
  refine le_antisymm hup ?_
  by_contra! hbad
  have hsmall : C.card < vertexConnectivity G := hC.trans_lt hbad
  rcases hsep with hs | hs
  · obtain ⟨a,ha⟩ := hA.1.1
    let v : ShapeLGlue.Vertex A B k := .inl (⟨0, by omega⟩,⟨a,ha⟩)
    have hdeg := H.degree_lt_card_verts v
    rw [hreg] at hdeg
    have hsize := card_compl_add_card C
    change (Finset.univ \ C).card + C.card = Fintype.card _ at hsize
    omega
  · exact hs (ShapeLGlue.small_cut_preconnected hA hk ht hkt hlt hreg C hsmall)
