import ShapeLConnectivity

open SimpleGraph

private theorem mapped_shapeL {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (U : Finset V) (h : BasicPotocnikShapeL G U) :
    BasicPotocnikShapeL H (U.map e.toEquiv.toEmbedding) := by
  have hm (v : V) : e v ∈ U.map e.toEquiv.toEmbedding ↔ v ∈ U := by
    rw [Finset.mem_map_equiv]
    change e.symm (e v) ∈ _ ↔ _
    rw [e.symm_apply_apply]
  obtain ⟨stable, orbit, noAdj, inner, cross, innerOrbit, crossOrbit⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g w
    obtain ⟨v, rfl⟩ := e.surjective w
    have hs := stable ((e.trans g).trans e.symm) v
    change e.symm (g (e v)) ∈ U ↔ v ∈ U at hs
    rw [Finset.mem_map_equiv, hm]
    exact hs
  · intro x y hxy
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    rw [hm, hm] at hxy
    obtain ⟨f, hf⟩ := orbit hxy
    exact ⟨(e.symm.trans f).trans e, by change e (f (e.symm (e u))) = e v; simp [hf]⟩
  · intro x y hx hy
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    rw [hm] at hx hy
    exact fun hh => noAdj hx hy (e.map_rel_iff.mp hh)
  · obtain ⟨u,hu,v,hv,ha⟩ := inner
    exact ⟨e u,(hm _).mpr hu,e v,(hm _).mpr hv,e.map_rel_iff.mpr ha⟩
  · obtain ⟨u,hu,v,hv,ha⟩ := cross
    exact ⟨e u,(hm _).mpr hu,e v,fun he => hv ((hm _).mp he),e.map_rel_iff.mpr ha⟩
  · intro a b c d ha hb hc hd hab hcd
    obtain ⟨u,rfl⟩ := e.surjective a
    obtain ⟨v,rfl⟩ := e.surjective b
    obtain ⟨x,rfl⟩ := e.surjective c
    obtain ⟨y,rfl⟩ := e.surjective d
    rw [hm] at ha hb hc hd
    obtain ⟨f, hf⟩ := innerOrbit ha hb hc hd (e.map_rel_iff.mp hab) (e.map_rel_iff.mp hcd)
    refine ⟨(e.symm.trans f).trans e, ?_⟩
    change (e (f (e.symm (e u))) = e x ∧ e (f (e.symm (e v))) = e y) ∨
      (e (f (e.symm (e u))) = e y ∧ e (f (e.symm (e v))) = e x)
    simpa using hf
  · intro a b c d ha hb hc hd hab hcd
    obtain ⟨u,rfl⟩ := e.surjective a
    obtain ⟨v,rfl⟩ := e.surjective b
    obtain ⟨x,rfl⟩ := e.surjective c
    obtain ⟨y,rfl⟩ := e.surjective d
    rw [hm] at ha hb hc hd
    obtain ⟨f, huv, hxy⟩ := crossOrbit ha hb hc hd (e.map_rel_iff.mp hab) (e.map_rel_iff.mp hcd)
    refine ⟨(e.symm.trans f).trans e, ?_, ?_⟩
    · change e (f (e.symm (e u))) = e x
      simp [huv]
    · change e (f (e.symm (e v))) = e y
      simp [hxy]

private theorem separates_map {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (C : Finset V) :
    BasicPotocnikSeparates H (C.map e.toEquiv.toEmbedding) ↔ BasicPotocnikSeparates G C := by
  have hm (v : V) : e v ∈ C.map e.toEquiv.toEmbedding ↔ v ∈ C := by
    rw [Finset.mem_map_equiv]
    change e.symm (e v) ∈ _ ↔ _
    rw [e.symm_apply_apply]
  have he : (Finset.univ \ C).map e.toEquiv.toEmbedding =
      (Finset.univ \ C.map e.toEquiv.toEmbedding) := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [Finset.mem_map_equiv]
    change (e.symm (e x) ∈ Finset.univ \ C) ↔ _
    rw [e.symm_apply_apply]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hm]
  let iso : G.induce {v | v ∉ C} ≃g H.induce {w | w ∉ C.map e.toEquiv.toEmbedding} :=
    ⟨e.toEquiv.subtypeEquiv (fun x => not_congr (hm x).symm), by
      intro u v
      exact e.map_rel_iff⟩
  unfold BasicPotocnikSeparates
  rw [← he, Finset.card_map, iso.preconnected_iff]

private theorem connectivity_iso {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    BasicPotocnikVertexConnectivity G = BasicPotocnikVertexConnectivity H := by
  unfold BasicPotocnikVertexConnectivity
  congr 1
  ext k
  constructor
  · rintro ⟨C,hc,hs⟩
    exact ⟨C.map e.toEquiv.toEmbedding, by simpa using hc, (separates_map e C).mpr hs⟩
  · rintro ⟨C,hc,hs⟩
    exact ⟨C.map e.symm.toEquiv.toEmbedding, by simpa using hc, (separates_map e.symm C).mpr hs⟩

theorem ShapeLTransport.mem_values {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {U : Finset V} {d : ℕ} (adjG : DecidableRel G.Adj)
    (hG : BasicPotocnikRegularShapeL d G U adjG)
    (hsize : Fintype.card V ≤ d*(d+1))
    (hk : BasicPotocnikVertexConnectivity G ≤ d) :
    BasicPotocnikVertexConnectivity G ∈ BasicPotocnikBoundedConnectivityValues d := by
  classical
  let := adjG
  obtain ⟨hconn,hreg,hshape⟩ := hG
  let n := Fintype.card V
  let f := Fintype.equivFin V
  let edges (i j : Fin n) : Bool := decide (G.Adj (f.symm i) (f.symm j))
  let H := BasicPotocnikMatrixGraph edges
  let e : G ≃g H := ⟨f, by
    intro u v
    change (f u ≠ f v ∧ (edges (f u) (f v) = true ∨ edges (f v) (f u) = true)) ↔ _
    simp only [edges, Equiv.symm_apply_apply, decide_eq_true_eq]
    exact ⟨fun h => h.2.elim id SimpleGraph.Adj.symm,
      fun h => ⟨fun he => h.ne (f.injective he), Or.inl h⟩⟩⟩
  unfold BasicPotocnikBoundedConnectivityValues
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), ⟨⟨n,Nat.lt_succ_of_le hsize⟩, edges,
    U.map f.toEmbedding, ?_, ?_⟩⟩
  · refine ⟨e.connected_iff.mp hconn, ?_, mapped_shapeL e U hshape⟩
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr (e.mapNeighborSet x),
      SimpleGraph.card_neighborSet_eq_degree, hreg]
  · exact (connectivity_iso e).symm

theorem degree_mem_boundedShapeL {d : ℕ} (hd : 3 ≤ d) :
    d ∈ BasicPotocnikBoundedConnectivityValues d := by
  classical
  have hsize : Fintype.card (ShapeLVertex d) ≤ d * (d + 1) := by
    change Fintype.card (Bool × (Fin d ⊕ Fin (d-1))) ≤ _
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    calc
      _ ≤ d * 4 := by omega
      _ ≤ _ := Nat.mul_le_mul_left d (by omega)
  have heq := matchedSides_connectivity hd
  have hmem := ShapeLTransport.mem_values (G := matchedSides d) (U := matchedVertices d)
    (d := d) inferInstance
    ⟨matchedSides_connected hd,matchedSides_degree hd,matchedSides_shapeL hd⟩
    hsize (le_of_eq heq)
  simpa only [heq] using hmem
