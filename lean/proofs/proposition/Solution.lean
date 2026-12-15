-- trureturing-ref: 9a43e99856292508f74ca9e248011ff5b096192b
import Target
import ShapeLTransport
import ShapeLGlueShape

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.VertexConnectivity
open D5.S3.Combinatorics.Graph.MutualVisibility
  (vertexConnectivity connectivity_le_minDegree)

theorem ShapeLGlue.card_le {V : Type} {A B : Finset V} {d r k t c : ℕ}
    (hr : 0 < r) (hkt : d = k*t) (hAr : A.card*r = c*t) (hB : B.card = c) (hc : c ≤ d) :
    Fintype.card (ShapeLGlue.Vertex A B k) ≤ d*(d+1) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe, hB]
  have hmul : (k*A.card)*r = c*d := by
    calc
      _ = k*(A.card*r) := Nat.mul_assoc _ _ _
      _ = c*(k*t) := by rw [hAr, Nat.mul_left_comm]
      _ = _ := by rw [← hkt]
  have hx : k*A.card ≤ c*d := hmul ▸ Nat.le_mul_of_pos_right _ hr
  calc
    _ ≤ c*d+c := Nat.add_le_add_right hx _
    _ = c*(d+1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

theorem ShapeLTransport.every_connectivity {d n : ℕ} (hd : 3 ≤ d)
    {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} (adj : DecidableRel G.Adj)
    (hShape : BasicPotocnikRegularShapeL d G U adj) :
    BasicPotocnikVertexConnectivity G ∈ BasicPotocnikBoundedConnectivityValues d := by
  classical
  let := adj
  obtain ⟨hconn,hreg,hL'⟩ := hShape
  have hL := (ShapeLAtomPartition.standard_shapeL_iff U).mp hL'
  let : Nonempty (Fin n) := hconn.nonempty
  obtain ⟨v,hv⟩ := G.exists_minimal_degree_vertex
  have hmin : G.minDegree = d := hv.trans (hreg v)
  have hle : vertexConnectivity G ≤ d := (connectivity_le_minDegree G).trans_eq hmin
  rcases lt_or_eq_of_le hle with hlt | heq
  swap
  · change vertexConnectivity G ∈ BasicPotocnikBoundedConnectivityValues d
    rw [heq]
    exact degree_mem_boundedShapeL hd
  obtain ⟨A,hA⟩ := exists_atom_of_vertexConnectivity_lt_degree hreg hconn.nonempty hlt
  obtain ⟨r,t,k,hr,ht,hk,hkt,hcount,hsub,hB,htA,_⟩ :=
    ShapeLAtomPartition.counts hL hconn hreg hlt hA
  let H := ShapeLGlue.graph G A (boundary G A) k
  have hHreg : ∀ v, H.degree v = d := ShapeLGlue.regular_of_counts hreg htA hkt
  have ht_le : t ≤ A.card := by
    obtain ⟨w,hw⟩ := ShapeLAtomPartition.boundary_nonempty hconn hA.1
    rw [← htA w hw]
    exact card_le_card fun a ha => by
      rw [mem_bipartiteBelow] at ha
      exact ha.1
  have hHconn := ShapeLGlue.connected hA hconn (by omega : 0 < k)
  have hHk := ShapeLGlue.connectivity hA hk ht_le hkt hlt hHreg
  have hHshape := ShapeLGlue.shape hA hL hconn hreg hlt hsub hB hk hHk hHreg
  have hcard := ShapeLGlue.card_le hr hkt hcount hA.1.2.2 hle
  have hm := ShapeLTransport.mem_values (G := H)
    (U := ShapeLGlue.copy_vertices A (boundary G A) k) (d := d) inferInstance
    ⟨hHconn,hHreg,hHshape⟩ hcard (hHk.trans_le hle)
  change vertexConnectivity H ∈ BasicPotocnikBoundedConnectivityValues d at hm
  rw [hHk] at hm
  exact hm

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd
  have hnon : (BasicPotocnikBoundedConnectivityValues d).Nonempty :=
    ⟨d,degree_mem_boundedShapeL hd⟩
  let m := (BasicPotocnikBoundedConnectivityValues d).min' hnon
  refine ⟨m,Finset.min'_mem _ _,?_⟩
  intro n G U adj hG
  have hm := ShapeLTransport.every_connectivity hd adj hG
  exact ⟨hm,Finset.min'_le _ _ hm⟩
