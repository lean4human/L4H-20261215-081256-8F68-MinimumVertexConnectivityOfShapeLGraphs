import Target

open SimpleGraph

abbrev ShapeLVertex (d : ℕ) := Bool × (Fin d ⊕ Fin (d - 1))

def matchedAdj {d : ℕ} (u v : ShapeLVertex d) : Prop :=
  match u.2, v.2 with
  | .inl i, .inl j => u.1 ≠ v.1 ∧ i = j
  | .inl _, .inr _ => u.1 = v.1
  | .inr _, .inl _ => u.1 = v.1
  | .inr _, .inr _ => False

def matchedSides (d : ℕ) : SimpleGraph (ShapeLVertex d) where
  Adj := matchedAdj
  symm.symm := by
    rintro ⟨a, i | i⟩ ⟨b, j | j⟩ h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h.symm
    · exact h.symm
    · exact h
  loopless.irrefl := by
    rintro ⟨a, i | i⟩
    · exact fun h => h.1 rfl
    · exact id

private def isMatched {d : ℕ} (v : ShapeLVertex d) : Prop :=
  match v.2 with
  | .inl _ => True
  | .inr _ => False

instance {d : ℕ} (v : ShapeLVertex d) : Decidable (isMatched v) := by
  rcases v with ⟨_, i | i⟩
  · exact isTrue trivial
  · exact isFalse id

def matchedVertices (d : ℕ) : Finset (ShapeLVertex d) :=
  Finset.univ.filter isMatched

private theorem mem_matched {d : ℕ} (v : ShapeLVertex d) :
    v ∈ matchedVertices d ↔ isMatched v := by
  simp [matchedVertices]

private def hasTwin {d : ℕ} (v : ShapeLVertex d) : Prop :=
  ∃ w, w ≠ v ∧ ∀ u, (matchedSides d).Adj v u ↔ (matchedSides d).Adj w u

private theorem twin_iff_unmatched {d : ℕ} (hd : 3 ≤ d) (v : ShapeLVertex d) :
    hasTwin v ↔ ¬ isMatched v := by
  have h0 : 0 < d-1 := by omega
  have h1 : 1 < d-1 := by omega
  rcases v with ⟨side, i | i⟩
  · constructor
    · rintro ⟨⟨other, j | j⟩, hn, hsame⟩
      · by_cases hside : side = other
        · subst other
          have hne : j ≠ i := by
            intro h
            subst j
            exact hn rfl
          have h := hsame (!side, Sum.inl i)
          change (side ≠ !side ∧ i = i) ↔ (side ≠ !side ∧ j = i) at h
          exact fun _ => hne (h.mp ⟨by cases side <;> decide, rfl⟩).2
        · have h := hsame (side, Sum.inr ⟨0, h0⟩)
          change side = side ↔ other = side at h
          exact fun _ => hside (h.mp rfl).symm
      · have h := hsame (side, Sum.inr ⟨0, h0⟩)
        change side = side ↔ False at h
        exact fun _ => h.mp rfl
    · intro h
      exact (h trivial).elim
  · constructor
    · intro _
      exact id
    · intro _
      let j : Fin (d-1) := if i.val = 0 then ⟨1,h1⟩ else ⟨0,h0⟩
      have hj : j ≠ i := by
        intro he
        have hw := congrArg Fin.val he
        by_cases h : i.val = 0 <;> simp [j, h] at hw
        omega
      refine ⟨(side, Sum.inr j), ?_, ?_⟩
      · intro he
        have h := congrArg Prod.snd he
        exact hj (Sum.inr.inj h)
      · rintro ⟨_, a | a⟩ <;> rfl

private theorem hasTwin_invariant {d : ℕ} (f : matchedSides d ≃g matchedSides d)
    (v : ShapeLVertex d) : hasTwin (f v) ↔ hasTwin v := by
  constructor <;> rintro ⟨w, hne, hadj⟩
  · refine ⟨f.symm w, ?_, ?_⟩
    · intro he
      exact hne (f.symm_apply_eq.mp he)
    · intro x
      have hf : (matchedSides d).Adj (f (f.symm w)) (f x) ↔
          (matchedSides d).Adj (f.symm w) x := f.map_rel_iff
      rw [f.apply_symm_apply] at hf
      exact f.map_rel_iff.symm.trans ((hadj (f x)).trans hf)
  · refine ⟨f w, fun he => hne (f.injective he), ?_⟩
    intro x
    obtain ⟨y, rfl⟩ := f.surjective x
    simpa only [f.map_rel_iff] using hadj y

private def relabel {d : ℕ} (side : Equiv.Perm Bool)
    (index : Equiv.Perm (Fin d)) (extra : Equiv.Perm (Fin (d-1))) :
    matchedSides d ≃g matchedSides d :=
  ⟨side.prodCongr (Equiv.sumCongr index extra), by
    rintro ⟨s, i | i⟩ ⟨t, j | j⟩
    · change (side s ≠ side t ∧ index i = index j) ↔ s ≠ t ∧ i = j
      simp
    · change (side s = side t) ↔ s = t
      simp
    · change (side s = side t) ↔ s = t
      simp
    · rfl⟩

theorem matchedSides_shapeL {d : ℕ} (hd : 3 ≤ d) :
    BasicPotocnikShapeL (matchedSides d) (matchedVertices d) := by
  have h0 : 0 < d := by omega
  have h1 : 0 < d-1 := by omega
  let a : Fin d := ⟨0,h0⟩
  let b : Fin (d-1) := ⟨0,h1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f v
    rw [mem_matched, mem_matched]
    have h := hasTwin_invariant f v
    rw [twin_iff_unmatched hd, twin_iff_unmatched hd] at h
    simpa only [not_not] using not_congr h
  · rintro ⟨s, i | i⟩ ⟨t, j | j⟩ he
    · exact ⟨relabel (Equiv.swap s t) (Equiv.swap i j) (Equiv.refl _), by simp [relabel]⟩
    · simp [mem_matched, isMatched] at he
    · simp [mem_matched, isMatched] at he
    · exact ⟨relabel (Equiv.swap s t) (Equiv.refl _) (Equiv.swap i j), by simp [relabel]⟩
  · rintro ⟨s, i | i⟩ ⟨t, j | j⟩ hi hj
    · simp [mem_matched, isMatched] at hi
    · simp [mem_matched, isMatched] at hi
    · simp [mem_matched, isMatched] at hj
    · exact id
  · refine ⟨(false, Sum.inl a), ?_, (true, Sum.inl a), ?_, ?_⟩
    · exact (mem_matched _).2 trivial
    · exact (mem_matched _).2 trivial
    · change false ≠ true ∧ a = a
      exact ⟨Bool.noConfusion, rfl⟩
  · refine ⟨(false, Sum.inl a), ?_, (false, Sum.inr b), ?_, ?_⟩
    · exact (mem_matched _).2 trivial
    · simp [mem_matched, isMatched]
    · rfl
  · rintro ⟨s, i⟩ ⟨t, j⟩ ⟨p, k⟩ ⟨q, l⟩ hi hj hk hl hst hpq
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp_all only [mem_matched, isMatched]
    rename_i i j k l
    change s ≠ t ∧ i = j at hst
    change p ≠ q ∧ k = l at hpq
    obtain ⟨hst, rfl⟩ := hst
    obtain ⟨hpq, rfl⟩ := hpq
    refine ⟨relabel (Equiv.swap s p) (Equiv.swap i k) (Equiv.refl _), Or.inl ⟨?_, ?_⟩⟩
    · simp [relabel]
    · have hside : Equiv.swap s p t = q := by
        cases s <;> cases t <;> cases p <;> cases q <;> simp_all
      simp [relabel, hside]
  · rintro ⟨s, i⟩ ⟨t, j⟩ ⟨p, k⟩ ⟨q, l⟩ hi hj hk hl hst hpq
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp_all only [mem_matched, isMatched, not_false_eq_true]
    rename_i i j k l
    change s = t at hst
    change p = q at hpq
    subst t
    subst q
    exact ⟨relabel (Equiv.swap s p) (Equiv.swap i k) (Equiv.swap j l), by simp [relabel]⟩
