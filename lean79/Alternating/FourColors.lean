import Alternating.Designations

/-! The table associated with each four-colour restriction. -/
namespace ES79.Alternating

open ES8Geometry

theorem ColorEmbedding.selected_idx {m n : Nat} {s : List Nat}
    (valid : s ∈ choices m (List.range n)) {i : Nat} (hi : i < m) :
    s.idxOf ((ColorEmbedding.selected s valid).color i) = i := by
  have bound := List.idxOf_lt_length_iff.mpr (ColorEmbedding.selected_mem valid hi)
  have same :
      s[s.idxOf ((ColorEmbedding.selected s valid).color i)]'bound =
        s[i]'(by rwa [selected_length valid]) := by
    rw [List.getElem_idxOf, ColorEmbedding.selected_get valid hi]
  exact (selected_sorted valid).nodup.getElem_inj_iff.mp same

theorem ColorEmbedding.selected_sublist {k m n : Nat} {s t : List Nat}
    (s_valid : s ∈ choices m (List.range n)) (t_valid : t ∈ choices k (List.range m)) :
    t.map (ColorEmbedding.selected s s_valid).color ∈ choices k (List.range n) := by
  obtain ⟨t_sub, t_len⟩ := mem_choices.mp t_valid
  have mapped := t_sub.map (ColorEmbedding.selected s s_valid).color
  rw [ColorEmbedding.selected_range s_valid] at mapped
  exact mem_choices.mpr ⟨mapped.trans (mem_choices.mp s_valid).1, by simp [t_len]⟩

private theorem table_map_is_candidate (triples : List (List Nat)) (mid : List Nat → Nat)
    (valid : ∀ t ∈ triples, mid t ∈ t) :
    triples.map mid ∈ triples.foldr (fun triple tables =>
      triple.flatMap fun x => tables.map (x :: ·)) [[]] := by
  induction triples with
  | nil => simp
  | cons t ts ih =>
    apply List.mem_flatMap.mpr
    refine ⟨mid t, valid t (by simp), List.mem_map.mpr ⟨ts.map mid, ?_, rfl⟩⟩
    exact ih (fun t ht => valid t (by simp [ht]))

def restrictedMiddle {n : Nat} (s : List Nat) (hs : s ∈ choices 4 (List.range n))
    (middle : List Nat → Nat) (t : List Nat) : Nat :=
  s.idxOf (middle (t.map (ColorEmbedding.selected s hs).color))

def restrictedTable {n : Nat} (s : List Nat) (hs : s ∈ choices 4 (List.range n))
    (middle : List Nat → Nat) : List Nat :=
  fourTriples.map (restrictedMiddle s hs middle)

theorem table_middle_of_restriction {n : Nat} {s t : List Nat} {middle : List Nat → Nat}
    (hs : s ∈ choices 4 (List.range n)) (ht : t ∈ fourTriples) :
    tableMiddle (restrictedTable s hs middle) t = restrictedMiddle s hs middle t := by
  simp [tableMiddle, restrictedTable, List.getElem?_map, List.getElem?_idxOf ht]

theorem restrictedMiddle_spec {n : Nat} {s t : List Nat} {middle : List Nat → Nat}
    (valid : ValidDesignation n middle) (hs : s ∈ choices 4 (List.range n)) (ht : t ∈ fourTriples) :
    restrictedMiddle s hs middle t ∈ t ∧
      (ColorEmbedding.selected s hs).color (restrictedMiddle s hs middle t) =
        middle (t.map (ColorEmbedding.selected s hs).color) := by
  let E := ColorEmbedding.selected s hs
  have member : middle (t.map E.color) ∈ t.map E.color :=
    valid _ (ColorEmbedding.selected_sublist hs ht)
  obtain ⟨i,inT,equal⟩ := List.mem_map.mp member
  have iBound : i < 4 := selected_bound ht inT
  have reduced : restrictedMiddle s hs middle t = i := by
    change s.idxOf (middle (t.map E.color)) = i
    rw [← equal, ColorEmbedding.selected_idx hs iBound]
  exact ⟨reduced.symm ▸ inT, reduced.symm ▸ equal⟩

theorem restriction_admissible {p : Nat → Point} {n : Nat} {s : List Nat}
    {middle : List Nat → Nat} (hs : s ∈ choices 4 (List.range n))
    (general : GeneralOn p (3*n)) (valid : ValidDesignation n middle)
    (signs : MatchesSigns p n middle)
    (avoid : ¬ ES7Geometry.HasConvexHeptagon (p '' {i | i < 3*n})) :
    restrictedTable s hs middle ∈ admissibleFour := by
  let E := ColorEmbedding.selected s hs
  let table := restrictedTable s hs middle
  have candidate : table ∈ fourTables :=
    table_map_is_candidate fourTriples (restrictedMiddle s hs middle)
      (fun t ht => (restrictedMiddle_spec valid hs ht).1)
  have localSigns : MatchesSigns (p ∘ E.label) 4 (tableMiddle table) := by
    intro a b c ab bc hc
    have matched := E.negative_lift (by decide) (tableMiddle table) middle [a,b,c] (fun full => by
      have mem : colorsOf 4 [a,b,c] ∈ fourTriples := colors_selected (by decide) _ full
      rw [table_middle_of_restriction hs mem, (restrictedMiddle_spec valid hs mem).2])
    have generalSign := signs _ _ _ (E.label_increasing (by decide) ab)
      (E.label_increasing (by decide) bc) (E.label_bound (by decide) hc)
    change HasSign (negativeTurn n middle ([a,b,c].map E.label)) _ at generalSign
    rwa [matched] at generalSign
  exact admissible_of_no_even_seven table candidate (fun seven member =>
    no_even_seven _ 12 (E.general_pullback (by decide) general)
      (negativeTurn 4 (tableMiddle table)) localSigns (E.no_heptagon_pullback (by decide) avoid)
      seven member)

end ES79.Alternating
