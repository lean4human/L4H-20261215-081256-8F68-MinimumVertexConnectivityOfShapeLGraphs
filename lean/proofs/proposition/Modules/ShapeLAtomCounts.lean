import ShapeLAtomPartition

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.VertexConnectivity
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {U : Finset V}

theorem ShapeLAtomPartition.counts (hL : ShapeL G U) (hconn : G.Connected)
    {d : ℕ} (hreg : ∀ v, G.degree v = d) (hlt : vertexConnectivity G < d)
    {A : Finset V} (hA : IsAtom G A) :
    ∃ r t k : ℕ, 0 < r ∧ 0 < t ∧ 2 ≤ k ∧ d = k * t ∧
      A.card * r = vertexConnectivity G * t ∧ A ⊆ U ∧
      (∀ w ∈ boundary G A, w ∉ U) ∧
      (∀ w ∈ boundary G A, (A.bipartiteBelow G.Adj w).card = t) ∧
      (∀ v ∈ A, ((boundary G A).bipartiteAbove G.Adj v).card = r) := by
  classical
  obtain ⟨hsub, hcover, hboundary⟩ := ShapeLAtomPartition.partition hL hconn hreg hlt hA
  obtain ⟨w, hw⟩ := ShapeLAtomPartition.boundary_nonempty hconn hA.1
  obtain ⟨_, a, ha, haw⟩ := mem_boundary.mp hw
  have hwU := hboundary A hA w hw
  let N := G.neighborFinset w
  have hnU {v : V} (hv : v ∈ N) : v ∈ U := by
    by_contra hvU
    exact hL.no_adj_outside hwU hvU ((mem_neighborFinset G w v).mp hv)
  let t := (A.bipartiteBelow G.Adj w).card
  have ht : 0 < t := card_pos.mpr ⟨a, by simp [ha, haw]⟩
  have htA (z : V) (hz : z ∈ boundary G A) : (A.bipartiteBelow G.Adj z).card = t :=
    equal_boundary_degrees hL hsub hA hA hz hw (hboundary A hA z hz) hwU
  let owner (v : V) := if hv : v ∈ U then (hcover v hv).choose else ∅
  have howner {v : V} (hv : v ∈ U) : IsAtom G (owner v) ∧ v ∈ owner v := by
    simpa only [owner, dite_eq_left hv] using (hcover v hv).choose_spec
  have howner_eq {B : Finset V} (hB : IsAtom G B) {v : V} (hv : v ∈ B) : owner v = B := by
    obtain ⟨hC, hvC⟩ := howner (hsub B hB hv)
    exact hC.eq_of_inter_nonempty hB ⟨v, mem_inter.mpr ⟨hvC,hv⟩⟩
  let blocks := N.image owner
  have hfiber (B : Finset V) (hB : B ∈ blocks) :
      (N.filter (fun v => owner v = B)).card = t := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hB
    obtain ⟨hC, hvC⟩ := howner (hnU hv)
    have hz : w ∈ boundary G (owner v) := mem_boundary.mpr
      ⟨fun hm => hwU (hsub _ hC hm), v, hvC, ((mem_neighborFinset G w v).mp hv).symm⟩
    have heq : N.filter (fun u => owner u = owner v) = (owner v).bipartiteBelow G.Adj w := by
      ext u
      constructor
      · intro hu
        obtain ⟨huN, he⟩ := mem_filter.mp hu
        have hum := (howner (hnU huN)).2
        rw [mem_bipartiteBelow]
        exact ⟨he ▸ hum, ((mem_neighborFinset G w u).mp huN).symm⟩
      · intro hu
        rw [mem_bipartiteBelow] at hu
        obtain ⟨hum, huw⟩ := hu
        exact mem_filter.mpr ⟨(mem_neighborFinset G w u).mpr huw.symm, howner_eq hC hum⟩
    rw [heq, equal_boundary_degrees hL hsub hC hA hz hw hwU hwU]
  have hd : d = blocks.card * t := by
    calc
      d = N.card := (G.card_neighborFinset_eq_degree w).trans (hreg w) |>.symm
      _ = ∑ B ∈ blocks, (N.filter (fun v => owner v = B)).card :=
        card_eq_sum_card_image owner N
      _ = blocks.card * t := sum_const_nat hfiber
  have htwo : 2 ≤ blocks.card := by
    have hz : w ∈ boundary G (opposite G A) := by rwa [hA.1.opposite_fragment.2]
    obtain ⟨_, z, hzO, hzw⟩ := mem_boundary.mp hz
    have hzN : z ∈ N := (mem_neighborFinset G w z).mpr hzw.symm
    have haN : a ∈ N := (mem_neighborFinset G w a).mpr haw.symm
    have hzA : z ∉ A := fun h => mem_opposite.mp hzO (mem_closure.mpr (Or.inl h))
    have hne : A ≠ owner z := fun he => hzA (he.symm ▸ (howner (hnU hzN)).2)
    exact one_lt_card.mpr ⟨A, mem_image.mpr ⟨a, haN, howner_eq hA ha⟩,
      owner z, mem_image_of_mem owner hzN, hne⟩
  let r := ((boundary G A).bipartiteAbove G.Adj a).card
  have hr : 0 < r := card_pos.mpr ⟨w, by simp [hw, haw]⟩
  have hrA (v : V) (hv : v ∈ A) : ((boundary G A).bipartiteAbove G.Adj v).card = r := by
    obtain ⟨f, hf⟩ := hL.vertex_trans (u := v) (v := a)
      (by simp [hsub A hA hv, hsub A hA ha])
    have hmap : A.map f.toEquiv.toEmbedding = A := (hA.map f).eq_of_inter_nonempty hA
      ⟨a, mem_inter.mpr ⟨mem_map.mpr ⟨v, hv, hf⟩, ha⟩⟩
    have hm (u : V) : f u ∈ A ↔ u ∈ A := by
      constructor
      · intro hu
        have hfu : f u ∈ A.map f.toEquiv.toEmbedding := hmap.symm ▸ hu
        obtain ⟨b, hb, hb'⟩ := mem_map.mp hfu
        exact f.injective (show f b = f u from hb') ▸ hb
      · intro hu
        rw [← hmap]
        exact mem_map_of_mem _ hu
    apply Finset.card_equiv f.toEquiv
    intro z
    simp only [mem_bipartiteAbove]
    change (z ∈ boundary G A ∧ G.Adj v z) ↔ f z ∈ boundary G A ∧ G.Adj a (f z)
    rw [← hf, f.map_adj_iff]
    constructor
    · rintro ⟨hz, hvz⟩
      exact ⟨mem_boundary.mpr ⟨fun h => (mem_boundary.mp hz).1 ((hm z).mp h),
        f v, (hm v).mpr hv, f.map_adj_iff.mpr hvz⟩, hvz⟩
    · rintro ⟨hz, hvz⟩
      exact ⟨mem_boundary.mpr ⟨fun h => (mem_boundary.mp hz).1 ((hm z).mpr h), v, hv, hvz⟩, hvz⟩
  have hsum : A.card * r = vertexConnectivity G * t := by
    rw [← hA.1.2.2]
    exact card_mul_eq_card_mul G.Adj hrA htA
  exact ⟨r, t, blocks.card, hr, ht, htwo, hd, hsum, hsub A hA, hboundary A hA, htA, hrA⟩
