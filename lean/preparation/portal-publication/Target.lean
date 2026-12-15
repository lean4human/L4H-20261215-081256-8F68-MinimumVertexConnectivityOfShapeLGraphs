import Mathlib

open SimpleGraph

/-- Shape (L) from Lemma 7, with the two vertex orbits given by U and its complement. -/
def BasicPotocnikShapeL {V : Type*} (G : SimpleGraph V) (U : Finset V) : Prop :=
  (∀ (f : G ≃g G) (v : V), f v ∈ U ↔ v ∈ U) ∧
  (∀ {u v : V}, (u ∈ U ↔ v ∈ U) → ∃ f : G ≃g G, f u = v) ∧
  (∀ {u v : V}, u ∉ U → v ∉ U → ¬ G.Adj u v) ∧
  (∃ u ∈ U, ∃ v ∈ U, G.Adj u v) ∧
  (∃ u ∈ U, ∃ w ∉ U, G.Adj u w) ∧
  (∀ {u v x y : V}, u ∈ U → v ∈ U → x ∈ U → y ∈ U →
    G.Adj u v → G.Adj x y → ∃ f : G ≃g G,
      (f u = x ∧ f v = y) ∨ (f u = y ∧ f v = x)) ∧
  (∀ {u w x z : V}, u ∈ U → w ∉ U → x ∈ U → z ∉ U →
    G.Adj u w → G.Adj x z → ∃ f : G ≃g G, f u = x ∧ f w = z)

def BasicPotocnikSeparates {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V) : Prop :=
  (Finset.univ \ C).card ≤ 1 ∨ ¬ (G.induce {v | v ∉ C}).Preconnected

/-- The minimum size of a vertex cut, with the usual complete-graph convention. -/
noncomputable def BasicPotocnikVertexConnectivity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ C : Finset V, C.card = k ∧ BasicPotocnikSeparates G C}

def BasicPotocnikRegularShapeL {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (G : SimpleGraph V) (U : Finset V) (adj : DecidableRel G.Adj) : Prop :=
  letI := adj
  G.Connected ∧ (∀ v, G.degree v = d) ∧ BasicPotocnikShapeL G U

/-- Interpret a Boolean matrix as an undirected graph, ignoring its diagonal. -/
def BasicPotocnikMatrixGraph {n : ℕ} (edges : Fin n → Fin n → Bool) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (edges u v = true ∨ edges v u = true)
  symm.symm := by
    intro u v h
    exact ⟨Ne.symm h.1, h.2.symm⟩
  loopless.irrefl := by
    intro v h
    exact h.1 rfl

/-- Connectivity values found by the bounded search over labelled graphs. -/
noncomputable def BasicPotocnikBoundedConnectivityValues (d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (d + 1)).filter fun q =>
    ∃ (n : Fin (d * (d + 1) + 1)) (edges : Fin n.val → Fin n.val → Bool)
      (U : Finset (Fin n.val)),
      let G := BasicPotocnikMatrixGraph edges
      BasicPotocnikRegularShapeL d G U (fun u v => Classical.propDecidable (G.Adj u v)) ∧
        BasicPotocnikVertexConnectivity G = q

/-- Bašić and Potočnik, arXiv:2612.18646v1, §6, page 15, paragraph 2. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    ∃ m ∈ BasicPotocnikBoundedConnectivityValues d,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
        (adj : DecidableRel G.Adj),
        BasicPotocnikRegularShapeL d G U adj →
          BasicPotocnikVertexConnectivity G ∈ BasicPotocnikBoundedConnectivityValues d ∧
            m ≤ BasicPotocnikVertexConnectivity G
