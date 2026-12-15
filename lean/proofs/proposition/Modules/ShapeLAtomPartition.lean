import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.VertexConnectivity
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {U : Finset V}

theorem ShapeLAtomPartition.boundary_nonempty (hconn : G.Connected) {A : Finset V}
    (hA : IsFragment G A) : (boundary G A).Nonempty := by
  obtain ⟨a, ha⟩ := hA.1
  obtain ⟨b, hb⟩ := hA.2.1
  by_contra hn
  obtain ⟨p⟩ := hconn.preconnected a b
  have hbA := BrooksSubcubic.mem_of_walk_closed G (A : Set V) (by
    intro u hu v huv
    by_contra hv
    exact hn ⟨v, mem_boundary.mpr ⟨hv, u, hu, huv⟩⟩) p ha
  exact mem_opposite.mp hb (mem_closure.mpr (Or.inl hbA))

theorem ShapeLAtomPartition.image_endpoints {A : Finset V} (hA : IsAtom G A)
    {u w x z : V} (hu : u ∈ A) (hw : w ∈ A)
    (f : G ≃g G) (hfu : f u = x) (hfw : f w = z) :
    ∃ B, IsAtom G B ∧ x ∈ B ∧ z ∈ B :=
  ⟨A.map f.toEquiv.toEmbedding, hA.map f,
    mem_map.mpr ⟨u, hu, hfu⟩, mem_map.mpr ⟨w, hw, hfw⟩⟩

theorem ShapeLAtomPartition.atoms_in_U (hL : ShapeL G U) (hconn : G.Connected)
    {d : ℕ} (hreg : ∀ v, G.degree v = d) (hlt : vertexConnectivity G < d)
    {A : Finset V} (hA : IsAtom G A) : A ⊆ U := by
  classical
  intro w hw
  by_contra hwU
  have hinterior : ∃ u ∈ A, G.Adj u w := by
    by_contra hnone
    have hsub : G.neighborFinset w ⊆ boundary G A := by
      intro u hu
      have hadj := (mem_neighborFinset G w u).mp hu
      exact mem_boundary.mpr ⟨fun huA => hnone ⟨u, huA, hadj.symm⟩, w, hw, hadj⟩
    have hc := card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hreg, hA.1.2.2] at hc
    omega
  obtain ⟨u, hu, huw⟩ := hinterior
  have huU : u ∈ U := by
    by_contra h
    exact hL.no_adj_outside h hwU huw
  have hcross {x z : V} (hx : x ∈ U) (hz : z ∉ U) (hxz : G.Adj x z) :
      ∃ B, IsAtom G B ∧ x ∈ B ∧ z ∈ B := by
    obtain ⟨f, hfx, hfz⟩ := hL.cross_trans huU hwU hx hz huw hxz
    exact ShapeLAtomPartition.image_endpoints hA hu hw f hfx hfz
  have hcovered (v : V) : ∃ B, IsAtom G B ∧ v ∈ B := by
    obtain ⟨y, hvy, hy⟩ := hL.cross_neighbor v
    by_cases hv : v ∈ U
    · obtain ⟨B, hB, hvB, _⟩ := hcross hv (by simp [hy, hv]) hvy
      exact ⟨B, hB, hvB⟩
    · obtain ⟨B, hB, _, hvB⟩ := hcross (hy.mpr hv) hv hvy.symm
      exact ⟨B, hB, hvB⟩
  have hlarge : d < A.card := by
    have hsub : G.neighborFinset w ⊆ A.erase w := by
      intro x hx
      have hwx := (mem_neighborFinset G w x).mp hx
      have hxU : x ∈ U := by
        by_contra h
        exact hL.no_adj_outside hwU h hwx
      obtain ⟨B, hB, hxB, hwB⟩ := hcross hxU hwU hwx.symm
      have hEq := hB.eq_of_inter_nonempty hA ⟨w, mem_inter.mpr ⟨hwB, hw⟩⟩
      exact mem_erase.mpr ⟨G.ne_of_adj hwx.symm, hEq ▸ hxB⟩
    have hc := card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hreg, card_erase_of_mem hw] at hc
    have hpos := card_pos.mpr hA.1.1
    omega
  obtain ⟨z, hz⟩ := ShapeLAtomPartition.boundary_nonempty hconn hA.1
  obtain ⟨B, hB, hzB⟩ := hcovered z
  have hBA := card_le_card (hB.subset_boundary_of_mem hA.1 hzB hz)
  rw [hA.1.2.2] at hBA
  exact (not_lt_of_ge (le_trans (hA.2 B hB.1) (hBA.trans hlt.le))) hlarge

theorem ShapeLAtomPartition.partition (hL : ShapeL G U) (hconn : G.Connected)
    {d : ℕ} (hreg : ∀ v, G.degree v = d) (hlt : vertexConnectivity G < d)
    {A : Finset V} (hA : IsAtom G A) :
    (∀ B, IsAtom G B → B ⊆ U) ∧
    (∀ u ∈ U, ∃ B, IsAtom G B ∧ u ∈ B) ∧
    (∀ B, IsAtom G B → ∀ w ∈ boundary G B, w ∉ U) := by
  classical
  have hsub : ∀ B, IsAtom G B → B ⊆ U :=
    fun _ hB => ShapeLAtomPartition.atoms_in_U hL hconn hreg hlt hB
  obtain ⟨a, ha⟩ := hA.1.1
  have hcover : ∀ u ∈ U, ∃ B, IsAtom G B ∧ u ∈ B := by
    intro u hu
    obtain ⟨f, hf⟩ := hL.vertex_trans (u := a) (v := u) (by simp [hsub A hA ha, hu])
    exact ⟨_, hA.map f, mem_map.mpr ⟨a, ha, hf⟩⟩
  have hinterior : ∃ b ∈ A, G.Adj a b := by
    by_contra hnone
    have h : G.neighborFinset a ⊆ boundary G A := by
      intro b hb
      have hab := (mem_neighborFinset G a b).mp hb
      exact mem_boundary.mpr ⟨fun hbA => hnone ⟨b, hbA, hab⟩, a, ha, hab⟩
    have hc := card_le_card h
    rw [G.card_neighborFinset_eq_degree, hreg, hA.1.2.2] at hc
    omega
  obtain ⟨b, hb, hab⟩ := hinterior
  refine ⟨hsub, hcover, ?_⟩
  intro C hC w hw hwU
  obtain ⟨hwC, v, hv, hvw⟩ := mem_boundary.mp hw
  obtain ⟨f, hf⟩ := hL.internal_trans (hsub A hA ha) (hsub A hA hb)
    (hsub C hC hv) hwU hab hvw
  have hpair : ∃ D, IsAtom G D ∧ v ∈ D ∧ w ∈ D := by
    rcases hf with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ShapeLAtomPartition.image_endpoints hA ha hb f h₁ h₂
    · exact ShapeLAtomPartition.image_endpoints hA hb ha f h₂ h₁
  obtain ⟨D, hD, hvD, hwD⟩ := hpair
  have heq := hD.eq_of_inter_nonempty hC ⟨v, mem_inter.mpr ⟨hvD,hv⟩⟩
  exact hwC (heq ▸ hwD)
