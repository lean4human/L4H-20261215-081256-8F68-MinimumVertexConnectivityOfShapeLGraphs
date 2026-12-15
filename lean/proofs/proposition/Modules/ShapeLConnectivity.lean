import ShapeLCardinality

open SimpleGraph

private theorem Bool.neq_not_self (s : Bool) : s ≠ !s := by cases s <;> decide

private theorem matchedSides_induce_preconnected {d : ℕ} (hd : 3 ≤ d)
    (C : Finset (ShapeLVertex d)) (hc : C.card < d) :
    ((matchedSides d).induce {v | v ∉ C}).Preconnected := by
  let H := (matchedSides d).induce {v | v ∉ C}
  obtain ⟨index, hindex⟩ := some_match_survives C hc
  let bridge (s : Bool) : {v : ShapeLVertex d // v ∉ C} :=
    ⟨(s, Sum.inl index), hindex s⟩
  have hbridge (s : Bool) : H.Reachable (bridge s) (bridge (!s)) :=
    SimpleGraph.Adj.reachable (show H.Adj (bridge s) (bridge (!s)) from
      ⟨Bool.neq_not_self s, rfl⟩)
  have reach_local (s : Bool) (v : {v : ShapeLVertex d // v ∉ C}) (hv : v.val.1 = s)
      (extra : Fin (d-1)) (he : (s, Sum.inr extra) ∉ C) : H.Reachable v (bridge s) := by
    let w : {v : ShapeLVertex d // v ∉ C} := ⟨(s, Sum.inr extra), he⟩
    have hw : H.Reachable w (bridge s) :=
      SimpleGraph.Adj.reachable (show H.Adj w (bridge s) from rfl)
    rcases v with ⟨⟨t, i | j⟩, hc⟩
    · change t = s at hv
      have hvw : H.Adj ⟨(t, Sum.inl i), hc⟩ w := hv
      exact hvw.reachable.trans hw
    · change t = s at hv
      exact SimpleGraph.Adj.reachable (show H.Adj ⟨(t, Sum.inr j), hc⟩ (bridge s) from hv)
  have reach_bridge (v : {v : ShapeLVertex d // v ∉ C}) : H.Reachable v (bridge v.val.1) := by
    let s := v.val.1
    change H.Reachable v (bridge s)
    by_cases he : ∃ extra : Fin (d-1), (s, Sum.inr extra) ∉ C
    · obtain ⟨extra, hextra⟩ := he
      exact reach_local s v rfl extra hextra
    · push Not at he
      have hsub : extraSide s ⊆ C := by
        intro w hw
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
        exact he j
      have hC : C = extraSide s :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [card_extraSide]; omega)).symm
      have hotherExtra : ∃ extra : Fin (d-1), (!s, Sum.inr extra) ∉ C := by
        refine ⟨⟨0, by omega⟩, ?_⟩
        rw [hC]
        simp [extraSide]
      obtain ⟨extra, hextra⟩ := hotherExtra
      cases hv : v.val.2 with
      | inr j =>
        have hv' : v.val = (s, Sum.inr j) := Prod.ext rfl hv
        exact (v.property (hv'.symm ▸ he j)).elim
      | inl j =>
        have hv' : v.val = (s, Sum.inl j) := Prod.ext rfl hv
        let w : {v : ShapeLVertex d // v ∉ C} :=
          ⟨(!s, Sum.inl j), by rw [hC]; simp [extraSide]⟩
        have hvw : H.Adj v w := by
          change matchedAdj v.val w.val
          rw [hv']
          exact ⟨Bool.neq_not_self s, rfl⟩
        have hwb := reach_local (!s) w rfl extra hextra
        exact hvw.reachable.trans (hwb.trans (hbridge s).symm)
  intro v w
  have bridge_reach : H.Reachable (bridge v.val.1) (bridge w.val.1) := by
    cases hv : v.val.1 <;> cases hw : w.val.1 <;>
      first | exact SimpleGraph.Reachable.rfl | exact hbridge false | exact hbridge true
  exact (reach_bridge v).trans (bridge_reach.trans (reach_bridge w).symm)

theorem matchedSides_connected {d : ℕ} (hd : 3 ≤ d) : (matchedSides d).Connected := by
  obtain ⟨index, hindex⟩ :=
    some_match_survives (∅ : Finset (ShapeLVertex d)) (by simp; omega)
  have heq : (matchedSides d).induce {v : ShapeLVertex d | v ∉ (∅ : Finset (ShapeLVertex d))} ≃g
      matchedSides d :=
    ⟨{ toFun := Subtype.val
       invFun := fun v => ⟨v, by simp⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl }, by intros; rfl⟩
  letI : Nonempty (ShapeLVertex d) := ⟨(false, Sum.inl index)⟩
  exact ⟨heq.preconnected_iff.mp (matchedSides_induce_preconnected hd ∅ (by simp; omega))⟩

private theorem matchedSides_small_cut_does_not_separate {d : ℕ} (hd : 3 ≤ d)
    (C : Finset (ShapeLVertex d)) (hc : C.card < d) : ¬ BasicPotocnikSeparates (matchedSides d) C := by
  obtain ⟨i, hi⟩ := some_match_survives C hc
  have hcard : 1 < (Finset.univ \ C).card :=
    Finset.one_lt_card.mpr ⟨(false, Sum.inl i), by simp [hi], (true, Sum.inl i), by simp [hi],
      fun h => Bool.noConfusion (congrArg Prod.fst h)⟩
  intro h
  exact h.elim (not_le_of_gt hcard) (fun h => h (matchedSides_induce_preconnected hd C hc))

private theorem matchedSides_explicit_cut {d : ℕ} (hd : 3 ≤ d) :
    BasicPotocnikSeparates (matchedSides d) (matchedSide false) := by
  right
  let extra : Fin (d-1) := ⟨0, by omega⟩
  let C : Finset (ShapeLVertex d) := matchedSide false
  let v : {x : ShapeLVertex d // x ∉ C} := ⟨(false, Sum.inr extra), by simp [C, matchedSide]⟩
  let w : {x : ShapeLVertex d // x ∉ C} := ⟨(true, Sum.inr extra), by simp [C, matchedSide]⟩
  intro h
  have hreach := h v w
  have hiso (y : {x : ShapeLVertex d // x ∉ C}) :
      ¬ ((matchedSides d).induce {x | x ∉ C}).Adj v y := by
    rcases y with ⟨⟨s, i | j⟩, hy⟩
    · intro hs
      change false = s at hs
      subst s
      exact hy (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact id
  have walk_eq {y : {x : ShapeLVertex d // x ∉ C}}
      (walk : ((matchedSides d).induce {x | x ∉ C}).Walk v y) : v = y := by
    cases walk with
    | nil => rfl
    | cons h _ => exact (hiso _ h).elim
  obtain ⟨walk⟩ := hreach
  have he := walk_eq walk
  exact Bool.noConfusion (congrArg (fun x => x.val.1) he)

theorem matchedSides_connectivity {d : ℕ} (hd : 3 ≤ d) :
    BasicPotocnikVertexConnectivity (matchedSides d) = d := by
  unfold BasicPotocnikVertexConnectivity
  have hm : d ∈ {k | ∃ C : Finset (ShapeLVertex d),
      C.card = k ∧ BasicPotocnikSeparates (matchedSides d) C} :=
    ⟨matchedSide false, card_matchedSide false, matchedSides_explicit_cut hd⟩
  apply le_antisymm (Nat.sInf_le hm)
  apply le_csInf ⟨d, hm⟩
  rintro k ⟨C, rfl, hC⟩
  by_contra! hlt
  exact matchedSides_small_cut_does_not_separate hd C hlt hC
