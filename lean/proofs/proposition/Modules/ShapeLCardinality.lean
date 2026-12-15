import ShapeLFamily

open SimpleGraph

instance matchedDecidableAdj (d : ℕ) : DecidableRel (matchedSides d).Adj := by
  rintro ⟨s, i | i⟩ ⟨t, j | j⟩
  · change Decidable (s ≠ t ∧ i = j)
    infer_instance
  · change Decidable (s = t)
    infer_instance
  · change Decidable (s = t)
    infer_instance
  · change Decidable False
    infer_instance

def matchedSide {d : ℕ} (s : Bool) : Finset (ShapeLVertex d) :=
  Finset.univ.image (fun i : Fin d => (s, Sum.inl i))

def extraSide {d : ℕ} (s : Bool) : Finset (ShapeLVertex d) :=
  Finset.univ.image (fun i : Fin (d-1) => (s, Sum.inr i))

@[simp] theorem card_matchedSide {d : ℕ} (s : Bool) : (matchedSide (d := d) s).card = d := by
  unfold matchedSide
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact Sum.inl.inj (congrArg Prod.snd h)

@[simp] theorem card_extraSide {d : ℕ} (s : Bool) : (extraSide (d := d) s).card = d-1 := by
  unfold extraSide
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact Sum.inr.inj (congrArg Prod.snd h)

theorem matchedSides_degree {d : ℕ} (hd : 3 ≤ d) (v : ShapeLVertex d) :
    (matchedSides d).degree v = d := by
  rcases v with ⟨s, i | i⟩
  · have he : (matchedSides d).neighborFinset (s, Sum.inl i) =
        insert (!s, Sum.inl i) (extraSide s) := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      rcases v with ⟨t, j | j⟩
      · change (s ≠ t ∧ i = j) ↔ _
        cases s <;> cases t <;> simp [extraSide, eq_comm]
      · change (s = t) ↔ _
        simp [extraSide, eq_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, he, Finset.card_insert_of_notMem (by simp [extraSide]),
      card_extraSide]
    omega
  · have he : (matchedSides d).neighborFinset (s, Sum.inr i) = matchedSide s := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      rcases v with ⟨t, j | j⟩
      · change (s = t) ↔ _
        simp [matchedSide, eq_comm]
      · change False ↔ _
        simp [matchedSide]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, he, card_matchedSide]

theorem some_match_survives {d : ℕ} (C : Finset (ShapeLVertex d)) (hc : C.card < d) :
    ∃ i : Fin d, ∀ s : Bool, (s, Sum.inl i) ∉ C := by
  by_contra! h
  let f (i : Fin d) : ShapeLVertex d :=
    (if (false, Sum.inl i) ∈ C then false else true, Sum.inl i)
  have hinj : Function.Injective f := fun _ _ h => Sum.inl.inj (congrArg Prod.snd h)
  have hsub : Finset.univ.image f ⊆ C := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨s, hmem⟩ := h i
    cases s
    · simpa [f,hmem] using hmem
    · by_cases hh : (false, Sum.inl i) ∈ C
      · simp [f, hh]
      · simpa [f, hh] using hmem
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  omega
