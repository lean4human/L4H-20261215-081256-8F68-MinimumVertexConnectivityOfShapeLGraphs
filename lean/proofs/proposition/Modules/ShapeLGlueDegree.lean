import ShapeLGlue

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.VertexConnectivity
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A : Finset V} {k : ℕ}

theorem ShapeLGlue.left_degree (i : Fin k) (a : A) :
    (ShapeLGlue.graph G A (boundary G A) k).degree (.inl (i,a)) = G.degree a.val := by
  classical
  let B := boundary G A
  let H := ShapeLGlue.graph G A B k
  let proj : ShapeLGlue.Vertex A B k → V := Sum.elim (fun p => p.2.val) Subtype.val
  change H.degree (.inl (i,a)) = _
  rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  apply card_nbij proj
  · intro v hv
    have hadj := (H.mem_neighborFinset _ _).mp hv
    rcases v with ⟨j,b⟩ | w
    · exact (G.mem_neighborFinset _ _).mpr hadj.2
    · exact (G.mem_neighborFinset _ _).mpr hadj
  · intro u hu v hv e
    have hau := (H.mem_neighborFinset _ _).mp hu
    have hav := (H.mem_neighborFinset _ _).mp hv
    rcases u with ⟨j,b⟩ | w <;> rcases v with ⟨j',b'⟩ | w'
    · have hj : i=j := hau.1
      have hj' : i=j' := hav.1
      subst j
      subst j'
      have hbb : b = b' := Subtype.ext e
      exact congrArg (fun x : A => Sum.inl (i,x)) hbb
    · change b.val = w'.val at e
      exact ((mem_boundary.mp w'.prop).1 (e ▸ b.prop)).elim
    · change w.val = b'.val at e
      exact ((mem_boundary.mp w.prop).1 (e.symm ▸ b'.prop)).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  · intro b hb
    have hab := (G.mem_neighborFinset _ _).mp hb
    by_cases hbA : b ∈ A
    · exact ⟨.inl (i,⟨b,hbA⟩), (H.mem_neighborFinset _ _).mpr ⟨rfl,hab⟩, rfl⟩
    · have hbB : b ∈ B := mem_boundary.mpr ⟨hbA,a.val,a.prop,hab⟩
      exact ⟨.inr ⟨b,hbB⟩, (H.mem_neighborFinset _ _).mpr hab, rfl⟩

theorem ShapeLGlue.right_degree (w : boundary G A) :
    (ShapeLGlue.graph G A (boundary G A) k).degree (.inr w) =
      k * (A.bipartiteBelow G.Adj w.val).card := by
  classical
  let H := ShapeLGlue.graph G A (boundary G A) k
  let N := (univ : Finset A).filter (fun a => G.Adj w.val a.val)
  let left : (Fin k × A) ↪ ShapeLGlue.Vertex A (boundary G A) k := ⟨Sum.inl, Sum.inl_injective⟩
  have hN : N.map (Function.Embedding.subtype _) = A.bipartiteBelow G.Adj w.val := by
    ext a
    rw [mem_bipartiteBelow]
    simp only [N, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b.prop,hb.symm⟩
    · rintro ⟨ha,hw⟩
      exact ⟨⟨a,ha⟩,hw.symm,rfl⟩
  have hdeg : H.neighborFinset (.inr w) = (univ ×ˢ N).map left := by
    ext v
    rcases v with ⟨i,a⟩ | z
    · rw [H.mem_neighborFinset]
      change G.Adj w.val a.val ↔ _
      simp [left, N]
    · rw [H.mem_neighborFinset]
      change False ↔ _
      simp [left]
  change H.degree (.inr w) = _
  rw [← H.card_neighborFinset_eq_degree, hdeg, card_map, card_product, card_univ, Fintype.card_fin,
    ← hN, card_map]

theorem ShapeLGlue.regular_of_counts {d t : ℕ} (hreg : ∀ v, G.degree v = d)
    (ht : ∀ w ∈ boundary G A, (A.bipartiteBelow G.Adj w).card = t)
    (hkt : d = k*t) :
    ∀ v, (ShapeLGlue.graph G A (boundary G A) k).degree v = d := by
  rintro (⟨i,a⟩ | w)
  · rw [ShapeLGlue.left_degree, hreg]
  · rw [ShapeLGlue.right_degree, ht _ w.prop, ← hkt]
