import ShapeLAtomConnected
import ShapeLAtomCounts

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.VertexConnectivity
open D5.S3.Combinatorics.Graph.MutualVisibility
  (vertexConnectivity connectivity_le_cut)

abbrev ShapeLGlue.Vertex {V : Type*} (A B : Finset V) (k : ℕ) :=
  (Fin k × A) ⊕ B

def ShapeLGlue.adj {V : Type*} (G : SimpleGraph V) {A B : Finset V} {k : ℕ} :
    ShapeLGlue.Vertex A B k → ShapeLGlue.Vertex A B k → Prop
  | .inl (i,a), .inl (j,b) => i = j ∧ G.Adj a.val b.val
  | .inl (_,a), .inr w => G.Adj a.val w.val
  | .inr w, .inl (_,a) => G.Adj w.val a.val
  | .inr _, .inr _ => False

def ShapeLGlue.graph {V : Type*} (G : SimpleGraph V) (A B : Finset V) (k : ℕ) :
    SimpleGraph (ShapeLGlue.Vertex A B k) where
  Adj := ShapeLGlue.adj G
  symm.symm := by
    rintro (⟨i,a⟩ | w) (⟨j,b⟩ | z) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact SimpleGraph.Adj.symm h
    · exact SimpleGraph.Adj.symm h
    · exact h
  loopless.irrefl := by
    rintro (⟨i,a⟩ | w)
    · exact fun h => G.loopless.irrefl _ h.2
    · exact id

noncomputable instance ShapeLGlue.decAdj {V : Type*} (G : SimpleGraph V) (A B : Finset V) (k : ℕ) :
    DecidableRel (ShapeLGlue.graph G A B k).Adj :=
  fun _ _ => Classical.propDecidable _

def ShapeLGlue.copy {V : Type*} (G : SimpleGraph V) {A B : Finset V} {k : ℕ}
    (i : Fin k) : G.induce (A : Set V) →g ShapeLGlue.graph G A B k where
  toFun a := .inl (i,a)
  map_rel' := fun hab => ⟨rfl, hab⟩

def ShapeLGlue.boundary_vertices {V : Type*} (A B : Finset V) (k : ℕ) :
    Finset (ShapeLGlue.Vertex A B k) :=
  univ.map ⟨Sum.inr, Sum.inr_injective⟩

def ShapeLGlue.copy_vertices {V : Type*} (A B : Finset V) (k : ℕ) :
    Finset (ShapeLGlue.Vertex A B k) :=
  univ.map ⟨Sum.inl, Sum.inl_injective⟩

theorem ShapeLGlue.connected {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset V} (hA : IsAtom G A)
    (hconn : G.Connected) {k : ℕ} (hk : 0 < k) :
    (ShapeLGlue.graph G A (boundary G A) k).Connected := by
  let B := boundary G A
  let H := ShapeLGlue.graph G A B k
  obtain ⟨w, hw⟩ := ShapeLAtomPartition.boundary_nonempty hconn hA.1
  let hub : B := ⟨w,hw⟩
  let root : ShapeLGlue.Vertex A B k := .inr hub
  let : Nonempty (ShapeLGlue.Vertex A B k) := ⟨root⟩
  have hbase := ShapeLAtomPartition.induce_connected hA
  have hleft (i : Fin k) (a : A) : H.Reachable root (.inl (i,a)) := by
    obtain ⟨_, b, hb, hbw⟩ := mem_boundary.mp hw
    have hb' : H.Adj root (.inl (i,⟨b,hb⟩)) := hbw.symm
    have hpath := (hbase.preconnected ⟨b,hb⟩ a).map (ShapeLGlue.copy (B := B) G i)
    exact hb'.reachable.trans hpath
  have hall (v : ShapeLGlue.Vertex A B k) : H.Reachable root v := by
    rcases v with ⟨i,a⟩ | b
    · exact hleft i a
    · obtain ⟨_, a, ha, hab⟩ := mem_boundary.mp b.prop
      let i : Fin k := ⟨0,hk⟩
      have hlast : H.Adj (.inl (i,⟨a,ha⟩)) (.inr b) := hab
      exact (hleft i ⟨a,ha⟩).trans hlast.reachable
  exact ⟨fun v z => (hall v).symm.trans (hall z)⟩
