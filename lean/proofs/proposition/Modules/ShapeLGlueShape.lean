import ShapeLGlueAtomCover

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.VertexConnectivity
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A U : Finset V} {k d : ℕ}

theorem ShapeLGlue.shape (hA : IsAtom G A) (hL : ShapeL G U) (hconn : G.Connected)
    (hreg : ∀ v, G.degree v = d) (hlt : vertexConnectivity G < d)
    (hsub : A ⊆ U) (hB : ∀ w ∈ boundary G A, w ∉ U) (hk : 2 ≤ k)
    (heq : vertexConnectivity (ShapeLGlue.graph G A (boundary G A) k) = vertexConnectivity G)
    (hHReg : ∀ v, (ShapeLGlue.graph G A (boundary G A) k).degree v = d) :
    BasicPotocnikShapeL (ShapeLGlue.graph G A (boundary G A) k)
      (ShapeLGlue.copy_vertices A (boundary G A) k) := by
  classical
  let B := boundary G A
  let H := ShapeLGlue.graph G A B k
  let X := ShapeLGlue.copy_vertices A B k
  let i : Fin k := ⟨0,by omega⟩
  have hcover := ShapeLGlue.atom_cover_iff hA hL hsub hk heq hHReg hlt
  have hforward (f : H ≃g H) (z : ShapeLGlue.Vertex A B k) (hz : z ∈ X) : f z ∈ X := by
    obtain ⟨M,hM,hzM⟩ := (hcover z).mp hz
    exact (hcover (f z)).mpr ⟨_,hM.map f,mem_map.mpr ⟨z,hzM,rfl⟩⟩
  have stable (f : H ≃g H) (z : ShapeLGlue.Vertex A B k) : f z ∈ X ↔ z ∈ X :=
    ⟨fun hz => by simpa using hforward f.symm (f z) hz, hforward f z⟩
  have hleft (j : Fin k) (a : A) : Sum.inl (j,a) ∈ X := ShapeLGlue.left_mem j a
  have hright (w : B) : Sum.inr w ∉ X := ShapeLGlue.right_not_mem w
  have hB_neigh (w : B) : ∃ a : A, G.Adj a.val w.val := by
    obtain ⟨_,a,ha,haw⟩ := mem_boundary.mp w.prop
    exact ⟨⟨a,ha⟩,haw⟩
  have hA_inner (a : A) : ∃ b : A, G.Adj a.val b.val := by
    by_contra hn
    have hs : G.neighborFinset a.val ⊆ B := by
      intro z hz
      have haz := (G.mem_neighborFinset _ _).mp hz
      exact mem_boundary.mpr ⟨fun hzA => hn ⟨⟨z,hzA⟩,haz⟩,a.val,a.prop,haz⟩
    have hn' := card_le_card hs
    rw [G.card_neighborFinset_eq_degree,hreg,hA.1.2.2] at hn'
    omega
  have orbit {u v : ShapeLGlue.Vertex A B k} (h : u ∈ X ↔ v ∈ X) :
      ∃ f : H ≃g H, f u = v := by
    rcases u with ⟨j,a⟩ | w <;> rcases v with ⟨l,b⟩ | z
    · exact ShapeLGlue.left_trans hA hL hsub j l a b
    · exact (hright z (h.mp (hleft j a))).elim
    · exact (hright w (h.mpr (hleft l b))).elim
    · obtain ⟨a,haw⟩ := hB_neigh w
      obtain ⟨b,hbz⟩ := hB_neigh z
      obtain ⟨f,_,hf⟩ := ShapeLGlue.cross_trans hA hL hsub hB i i a b w z haw hbz
      exact ⟨f,hf⟩
  have noOutside {u v : ShapeLGlue.Vertex A B k} (hu : u ∉ X) (hv : v ∉ X) :
      ¬ H.Adj u v := by
    rcases u with ⟨j,a⟩ | w <;> rcases v with ⟨l,b⟩ | z
    · exact (hu (hleft j a)).elim
    · exact (hu (hleft j a)).elim
    · exact (hv (hleft l b)).elim
    · exact id
  obtain ⟨a₀,ha₀⟩ := hA.1.1
  let a : A := ⟨a₀,ha₀⟩
  obtain ⟨b,hab⟩ := hA_inner a
  obtain ⟨w,hw⟩ := ShapeLAtomPartition.boundary_nonempty hconn hA.1
  let w' : B := ⟨w,hw⟩
  obtain ⟨c,hcw⟩ := hB_neigh w'
  refine ⟨stable,@orbit,@noOutside,
    ⟨.inl (i,a),hleft _ _,.inl (i,b),hleft _ _,rfl,hab⟩,
    ⟨.inl (i,c),hleft _ _,.inr w',hright w',hcw⟩, ?_, ?_⟩
  · intro u v x y hu hv hx hy huv hxy
    obtain ⟨j,p,rfl⟩ : ∃ j : Fin k, ∃ a : A, u = .inl (j,a) := by
      rcases u with ⟨j,a⟩ | z
      · exact ⟨j,a,rfl⟩
      · exact (hright z hu).elim
    obtain ⟨j',q,rfl⟩ : ∃ j' : Fin k, ∃ b : A, v = .inl (j',b) := by
      rcases v with ⟨j,b⟩ | z
      · exact ⟨j,b,rfl⟩
      · exact (hright z hv).elim
    obtain ⟨l,r,rfl⟩ : ∃ l : Fin k, ∃ a : A, x = .inl (l,a) := by
      rcases x with ⟨l,a⟩ | z
      · exact ⟨l,a,rfl⟩
      · exact (hright z hx).elim
    obtain ⟨l',s,rfl⟩ : ∃ l' : Fin k, ∃ b : A, y = .inl (l',b) := by
      rcases y with ⟨l,b⟩ | z
      · exact ⟨l,b,rfl⟩
      · exact (hright z hy).elim
    obtain ⟨rfl,hpq⟩ : j=j' ∧ G.Adj p.val q.val := huv
    obtain ⟨rfl,hrs⟩ : l=l' ∧ G.Adj r.val s.val := hxy
    exact ShapeLGlue.inner_trans hA hL hsub j l p q r s hpq hrs
  · intro u w x z hu hw' hx hz huw hxz
    obtain ⟨j,p,rfl⟩ : ∃ j : Fin k, ∃ a : A, u = .inl (j,a) := by
      rcases u with ⟨j,a⟩ | y
      · exact ⟨j,a,rfl⟩
      · exact (hright y hu).elim
    obtain ⟨b,rfl⟩ : ∃ b : B, w = .inr b := by
      rcases w with ⟨j,a⟩ | w'
      · exact (hw' (hleft j a)).elim
      · exact ⟨w',rfl⟩
    obtain ⟨l,q,rfl⟩ : ∃ l : Fin k, ∃ a : A, x = .inl (l,a) := by
      rcases x with ⟨l,a⟩ | y
      · exact ⟨l,a,rfl⟩
      · exact (hright y hx).elim
    obtain ⟨c,rfl⟩ : ∃ c : B, z = .inr c := by
      rcases z with ⟨j,a⟩ | z'
      · exact (hz (hleft j a)).elim
      · exact ⟨z',rfl⟩
    exact ShapeLGlue.cross_trans hA hL hsub hB j l p q b c huw hxz
