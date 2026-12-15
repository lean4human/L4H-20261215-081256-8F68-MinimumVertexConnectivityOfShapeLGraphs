import ShapeLGlueCutCounting
import ShapeLGlueDegree

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.VertexConnectivity
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A : Finset V} {k : ℕ}

theorem ShapeLGlue.cut_sum_lower {k size t d x y : ℕ} (cuts : Fin k → ℕ)
    (hk : 2 ≤ k) (ht : t ≤ size) (hkt : d = k*t) (hd : x+y ≤ d)
    (hpair : ∃ i j, x ≤ cuts i ∧ y ≤ cuts j)
    (hother : ∀ i, cuts i = size ∨ x ≤ cuts i ∨ y ≤ cuts i) :
    x+y ≤ ∑ i, cuts i := by
  classical
  obtain ⟨i,j,hi,hj⟩ := hpair
  have two_le_sum {i' j' : Fin k} (hne : i' ≠ j') :
      cuts i' + cuts j' ≤ ∑ a, cuts a := by
    have hset : ({i',j'} : Finset (Fin k)) ⊆ univ := subset_univ _
    have hin : i' ∉ ({j'} : Finset (Fin k)) := by simpa only [mem_singleton] using hne
    have hh := sum_le_sum_of_subset_of_nonneg hset
      (f := cuts) (fun _ _ _ => Nat.zero_le _)
    simpa only [sum_insert hin, sum_singleton] using hh
  by_cases hij : i = j
  swap
  · exact (Nat.add_le_add hi hj).trans (two_le_sum hij)
  subst j
  by_cases hfull : ∀ j : Fin k, j ≠ i → cuts j = size
  · have hs : (∑ j ∈ (univ : Finset (Fin k)).erase i, cuts j) =
        (k-1)*size := by
      have hconst := sum_const_nat (s := (univ : Finset (Fin k)).erase i)
        (m := size) (f := cuts) (fun j hj => hfull j (mem_erase.mp hj).1)
      simpa only [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] using hconst
    have he := sum_erase_add (s := (univ : Finset (Fin k))) (f := cuts) (mem_univ i)
    rw [hs] at he
    have hk' : k ≤ 2*(k-1) := by omega
    have hdBound : d ≤ 2*((k-1)*size) := by
      rw [hkt]
      calc
        _ ≤ (2*(k-1))*t := Nat.mul_le_mul_right _ hk'
        _ ≤ (2*(k-1))*size := Nat.mul_le_mul_left _ ht
        _ = _ := Nat.mul_assoc _ _ _
    omega
  · push Not at hfull
    obtain ⟨j,hne,hj'⟩ := hfull
    rcases hother j with h | hx | hy
    · exact (hj' h).elim
    · exact (Nat.add_le_add hx hj).trans (two_le_sum hne)
    · exact (Nat.add_le_add hi hy).trans (two_le_sum hne.symm)

theorem ShapeLGlue.small_cut_one_color {d t : ℕ}
    (hA : IsAtom G A) (hk : 2 ≤ k) (ht : t ≤ A.card) (hkt : d = k*t)
    (hlt : vertexConnectivity G < d)
    (hreg : ∀ v, (ShapeLGlue.graph G A (boundary G A) k).degree v = d)
    (C : Finset (ShapeLGlue.Vertex A (boundary G A) k)) (hC : C.card < vertexConnectivity G)
    (color : ShapeLGlue.Vertex A (boundary G A) k → Bool)
    (hclosed : ∀ {u v}, u ∉ C → v ∉ C → (ShapeLGlue.graph G A (boundary G A) k).Adj u v →
      color u = color v)
    {u v : ShapeLGlue.Vertex A (boundary G A) k} (hu : u ∉ C) (hv : v ∉ C) :
    color u = color v := by
  classical
  let H := ShapeLGlue.graph G A (boundary G A) k
  let cuts (i : Fin k) := (ShapeLGlue.leftCut C i).card
  let hubs (s : Bool) := (ShapeLGlue.rightSide C color s).card
  let T := ∑ i : Fin k, cuts i
  have htotal : C.toRight.card + T = C.card := ShapeLGlue.cut_card C
  have hsplit (s : Bool) : hubs s + hubs (!s) + C.toRight.card = vertexConnectivity G :=
    (ShapeLGlue.right_card C color s).trans hA.1.2.2
  have hleft (z : ShapeLGlue.Vertex A (boundary G A) k) (hz : z ∉ C) :
      ∃ i : Fin k, ∃ a : A, Sum.inl (i,a) ∉ C ∧ color (.inl (i,a)) = color z := by
    rcases z with ⟨i,a⟩ | w
    · exact ⟨i,a,hz,rfl⟩
    · have hex : ∃ y ∈ H.neighborFinset (.inr w), y ∉ C := by
        by_contra! hn
        have hc := card_le_card (show H.neighborFinset (.inr w) ⊆ C from hn)
        rw [H.card_neighborFinset_eq_degree, hreg] at hc
        omega
      obtain ⟨y, hy, hyC⟩ := hex
      have hadj := (H.mem_neighborFinset _ _).mp hy
      rcases y with ⟨i,a⟩ | z
      · exact ⟨i,a,hyC,(hclosed hz hyC hadj).symm⟩
      · exact False.elim hadj
  by_contra hne
  obtain ⟨i,a,ha,haCol⟩ := hleft u hu
  obtain ⟨j,b,hb,hbCol⟩ := hleft v hv
  let s := color u
  have hsv : color v = !s := by
    change color v = !(color u)
    exact Bool.eq_not_of_ne (Ne.symm hne)
  have hi : hubs (!s) ≤ cuts i := by
    have h := ShapeLGlue.side_budget hA C color hclosed ha
    rw [haCol] at h
    exact h
  have hj : hubs s ≤ cuts j := by
    have h := ShapeLGlue.side_budget hA C color hclosed hb
    rw [hbCol, hsv, Bool.not_not] at h
    exact h
  have hother (l : Fin k) : cuts l = A.card ∨ hubs (!s) ≤ cuts l ∨ hubs s ≤ cuts l := by
    by_cases hsurv : ∃ a : A, Sum.inl (l,a) ∉ C
    · obtain ⟨z,hz⟩ := hsurv
      have h := ShapeLGlue.side_budget hA C color hclosed hz
      have hp (q r : Bool) : q = r ∨ q = !r := by cases q <;> cases r <;> decide
      rcases hp (color (.inl (l,z))) s with he | he
      · rw [he] at h
        exact Or.inr (Or.inl h)
      · rw [he, Bool.not_not] at h
        exact Or.inr (Or.inr h)
    · left
      push Not at hsurv
      have he : ShapeLGlue.leftCut C l = univ := by
        ext z
        simp [ShapeLGlue.leftCut,hsurv z]
      unfold cuts
      rw [he, card_univ, Fintype.card_coe]
  have hs := hsplit s
  have hsd : hubs (!s)+hubs s ≤ d := by omega
  have hsum := ShapeLGlue.cut_sum_lower cuts hk ht hkt hsd ⟨i,j,hi,hj⟩ hother
  change hubs (!s)+hubs s ≤ T at hsum
  omega
