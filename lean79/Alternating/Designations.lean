import Alternating.Restrict

/-! The relations between the local three-colour tables of a larger example. -/
namespace ES79.Alternating

open ES8Geometry

def ValidDesignation (n : Nat) (middle : List Nat → Nat) : Prop :=
  ∀ s ∈ choices 3 (List.range n), middle s ∈ s

def DesignatedContainment (p : Nat → Point) (n : Nat) (middle : List Nat → Nat) : Prop :=
  ∀ s ∈ choices 3 (List.range n), ∀ i < 3*n, i % n = middle s →
    ∃ a b c, a < 3*n ∧ b < 3*n ∧ c < 3*n ∧
      a % n ≠ i % n ∧ b % n ≠ i % n ∧ c % n ≠ i % n ∧
      p i ∈ convexHull ℝ ({p a,p b,p c} : Set Point)

theorem designations_of_avoidance {p : Nat → Point} {n : Nat} (hn : 0 < n)
    (general : GeneralOn p (3*n)) (two : TwoColorPositive p n)
    (avoid : ¬ ES7Geometry.HasConvexHeptagon (p '' {i | i < 3*n})) :
    ∃ middle, ValidDesignation n middle ∧ MatchesSigns p n middle ∧
      DesignatedContainment p n middle := by
  classical
  have localModel (s : List Nat) (hs : s ∈ choices 3 (List.range n)) :
      ∃ d : Fin 3, MatchesSigns (p ∘ (ColorEmbedding.selected s hs).label) 3 (fun _ => d.val) := by
    let E := ColorEmbedding.selected s hs
    obtain ⟨d,hd,signs⟩ := local_sign_model (p ∘ E.label) (E.general_pullback (by decide) general)
      (E.two_color_pullback (by decide) two) (E.no_heptagon_pullback (by decide) avoid)
    exact ⟨⟨d,hd⟩, signs⟩
  let middle (s : List Nat) := if hs : s ∈ choices 3 (List.range n) then
    (ColorEmbedding.selected s hs).color (localModel s hs).choose.val else 0
  have choice (s) (hs : s ∈ choices 3 (List.range n)) :
      middle s = (ColorEmbedding.selected s hs).color (localModel s hs).choose.val := by
    simp [middle, hs]
  have valid : ValidDesignation n middle := by
    intro s hs
    rw [choice s hs]
    exact ColorEmbedding.selected_mem hs (localModel s hs).choose.isLt
  refine ⟨middle, valid, ?_, ?_⟩
  · intro a b c ab bc hc
    let triple := [a,b,c]
    let s := colorsOf n triple
    by_cases all : s.length = 3
    · have hs : s ∈ choices 3 (List.range n) := colors_selected hn triple all
      let E := ColorEmbedding.selected s hs
      let d := (localModel s hs).choose
      have localSigns : MatchesSigns (p ∘ E.label) 3 (fun _ => d.val) :=
        (localModel s hs).choose_spec
      have has_color (x : Nat) (hx : x ∈ triple) : x % n ∈ s :=
        colors_mem.mpr ⟨x,hx,rfl⟩
      obtain ⟨u,hu,eu⟩ := ColorEmbedding.selected_preimage hs (by decide) hn
        (show a < 3*n by omega) (has_color a (by simp [triple]))
      obtain ⟨v,hv,ev⟩ := ColorEmbedding.selected_preimage hs (by decide) hn
        (show b < 3*n by omega) (has_color b (by simp [triple]))
      obtain ⟨w,hw,ew⟩ := ColorEmbedding.selected_preimage hs (by decide) hn hc
        (has_color c (by simp [triple]))
      change E.label u = a at eu
      change E.label v = b at ev
      change E.label w = c at ew
      have uv : u < v := (E.label_increasing (by decide)).lt_iff_lt.mp (by rwa [eu,ev])
      have vw : v < w := (E.label_increasing (by decide)).lt_iff_lt.mp (by rwa [ev,ew])
      have mapped : [u,v,w].map E.label = triple := by simp [triple, eu, ev, ew]
      have agreement (full : (colorsOf 3 [u,v,w]).length = 3) :
          middle ((colorsOf 3 [u,v,w]).map E.color) = E.color d.val := by
        rw [← E.colors_lift (by decide), mapped]
        exact choice s hs
      have same := E.negative_lift (by decide) (fun _ => d.val) middle [u,v,w] agreement
      rw [mapped] at same
      have sign := localSigns u v w uv vw hw
      change HasSign _ (orient (p (E.label u)) (p (E.label v)) (p (E.label w))) at sign
      rw [eu,ev,ew,← same] at sign
      exact sign
    · simpa [negativeTurn, triple, s, all, HasSign] using two a b c ab bc hc all
  · intro s hs i hi color
    let E := ColorEmbedding.selected s hs
    let d := (localModel s hs).choose
    have has_color : i % n ∈ s := color.symm ▸ valid s hs
    obtain ⟨u,hu,eu⟩ := ColorEmbedding.selected_preimage hs (by decide) hn hi has_color
    change E.label u = i at eu
    have col : u % 3 = d.val := by
      apply E.increasing.injective
      rw [← E.label_mod (by decide), eu, color]
      exact choice s hs
    let row : Fin 3 := ⟨u / 3, by omega⟩
    have encode : d.val + 3*row.val = u := by
      change d.val + 3*(u/3) = u
      rw [← col, Nat.mod_add_div]
    obtain ⟨a,b,c,ha,hb,hc,ma,mb,mc,inside⟩ :=
      designated_in_triangle (localModel s hs).choose_spec row
    rw [encode] at inside
    change p (E.label u) ∈ convexHull ℝ ({p (E.label a),p (E.label b),p (E.label c)} : Set Point) at inside
    rw [eu] at inside
    have other (x : Nat) (hx : x % 3 ≠ d.val) : E.label x % n ≠ i % n := by
      rw [E.label_mod (by decide), color, choice s hs]
      exact fun eq => hx (E.increasing.injective eq)
    exact ⟨E.label a, E.label b, E.label c,
      E.label_bound (by decide) ha, E.label_bound (by decide) hb, E.label_bound (by decide) hc,
      other a ma, other b mb, other c mc, inside⟩

end ES79.Alternating
