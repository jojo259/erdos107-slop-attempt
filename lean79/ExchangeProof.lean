import ExchangeFrame
import Bound

namespace ES79

open ES8Geometry ES8BalancedGeometry ES8ActualRanks ES7Geometry ES7Residual PathEncoding

theorem exchange_forbidden : ExchangeForbidden := by
  classical
  intro n c noSixCap noHept core s q r u v t count before tn noSix noFive outgoing incoming cap
  obtain ⟨a₁,a₂,a₃,a₄,a₅,inc,incInside⟩ := incoming
  obtain ⟨b₁,b₂,b₃,b₄,neg,negInside⟩ := cap
  let required := ([a₁,a₂,a₃,a₄,a₅] : List ℕ).toFinset ∪ ([b₁,b₂,b₃,b₄] : List ℕ).toFinset
  have requiredInside : required ⊆ core := by
    intro a ha
    rcases Finset.mem_union.mp ha with inc | neg
    · exact incInside a (List.mem_toFinset.mp inc)
    · exact negInside a (List.mem_toFinset.mp neg)
  have requiredSize : required.card ≤ 9 := by
    have bound₁ : ([a₁,a₂,a₃,a₄,a₅] : List ℕ).toFinset.card ≤ 5 :=
      List.toFinset_card_le _
    have bound₂ : ([b₁,b₂,b₃,b₄] : List ℕ).toFinset.card ≤ 4 :=
      List.toFinset_card_le _
    have bound := Finset.card_union_le ([a₁,a₂,a₃,a₄,a₅] : List ℕ).toFinset
      ([b₁,b₂,b₃,b₄] : List ℕ).toFinset
    change required.card ≤ _ at bound
    omega
  obtain ⟨nine, requiredNine, nineCore, nineSize⟩ :=
    Finset.exists_subsuperset_card_eq requiredInside requiredSize count
  let all := nine.sort ++ [s,q,r,u,v,t]
  have leftLen : nine.sort.length = 9 := by simpa using nineSize
  have len : all.length = 15 := by simp [all,leftLen]
  have allOrder : all.Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨nine.sortedLT_sort.pairwise, outgoing.1.pairwise, ?_⟩
    intro a ha b hb
    have as' := before a (nineCore ((Finset.mem_sort (α := ℕ) (· ≤ ·)).mp ha))
    rcases List.mem_cons.mp hb with rfl | hb
    · exact as'
    · exact as'.trans ((List.pairwise_cons.mp outgoing.1.pairwise).1 b hb)
  let label (i : ℕ) := all[i]?.getD 0
  have label_eq (i : ℕ) (hi : i < all.length) : label i = all[i]'hi := by
    simp [label,List.getElem?_eq_getElem hi]
  have order (a b : ℕ) (ab : a < b) (bn : b < 15) : label a < label b := by
    have ba : b < all.length := by omega
    rw [label_eq a (ab.trans ba),label_eq b ba]
    exact List.pairwise_iff_getElem.mp allOrder a b _ _ ab
  have labelOld (a : ℕ) (ha : a < 9) : label a ∈ nine := by
    have inside : a < nine.sort.length := by omega
    apply (Finset.mem_sort (α := ℕ) (· ≤ ·)).mp
    have h : label a = (nine.sort)[a]'inside := by
      simp [label, all, List.getElem?_append_left inside, List.getElem?_eq_getElem inside]
    rw [h]
    exact List.getElem_mem _
  have bound (a : ℕ) (ha : a < 15) : label a < n := by
    have mem : label a ∈ all := by rw [label_eq a (by omega)]; exact List.getElem_mem _
    have turns := outgoing
    simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig] at turns
    obtain ⟨sq, _, qr, _, ru, _, uv, _, vt⟩ := turns
    rcases List.mem_append.mp mem with old | new
    · exact (before _ (nineCore ((Finset.mem_sort (α := ℕ) (· ≤ ·)).mp old))).trans (by omega)
    · simp at new
      omega
  have right (a : ℕ) (ha : 9 ≤ a) :
      label a = ([s,q,r,u,v,t] : List ℕ)[a-9]?.getD 0 := by
    simp [label, all, List.getElem?_append_right (show nine.sort.length ≤ a by omega),leftLen]
  let frame : ExchangeFrame n core s q r u v t := {
    label := label
    order := order
    bounded := bound
    old := fun a ha => nineCore (labelOld a ha)
    start := by simpa using right 9 (by decide)
    second := by simpa using right 10 (by decide)
    third := by simpa using right 11 (by decide)
    fourth := by simpa using right 12 (by decide)
    fifth := by simpa using right 13 (by decide)
    last := by simpa using right 14 (by decide) }
  have preimage (a : ℕ) (ha : a ∈ nine) : ∃ i, i < 9 ∧ label i = a := by
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (α := ℕ) (· ≤ ·)).mpr ha)
    refine ⟨i,by omega,?_⟩
    simp [label, all, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, eq]
  let inverse (a : ℕ) := if ha : a ∈ nine then (preimage a ha).choose else 0
  have inverse_spec (a : ℕ) (ha : a ∈ nine) : inverse a < 9 ∧ label (inverse a) = a := by
    simpa [inverse,ha] using (preimage a ha).choose_spec
  have reflects (a b : ℕ) (an : a < 15) (bn : b < 15) (ab : label a < label b) : a < b := by
    by_contra notLt
    rcases (eq_or_lt_of_le (le_of_not_gt notLt)) with eq | lt
    · exact (lt_irrefl _) (eq ▸ ab)
    · exact (not_lt_of_gt (order b a lt an)) ab
  have liftWitness (color : Bool) (points : List ℕ) (size : points.length = witnessSize color)
      (inside : points.In nine)
      (chain : Chain c.cup color (points ++ [label (witnessEnd color)])) :
      ∃ localPoints ∈ witnessChoices color,
        signedTurns (frame.turn (c := c)) color (localPoints ++ [witnessEnd color]) := by
    let localPoints := points.map inverse
    have mapEq : localPoints.map label = points := by
      change (points.map inverse).map label = points
      rw [List.map_map]
      calc
        points.map (label ∘ inverse) = points.map id :=
          List.map_congr_left fun a ha => (inverse_spec a (inside a ha)).2
        _ = points := List.map_id points
    have localBound (a : ℕ) (ha : a ∈ localPoints) : a < 9 := by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact (inverse_spec p (inside p hp)).1
    have sorted : localPoints.Pairwise (· < ·) := by
      have inc := (List.pairwise_append.mp chain.1.pairwise).1
      apply List.pairwise_map.mpr
      apply inc.imp_of_mem
      intro a b ha hb ab
      obtain ⟨an,ae⟩ := inverse_spec a (inside a ha)
      obtain ⟨bn,be⟩ := inverse_spec b (inside b hb)
      apply reflects _ _ (by omega) (by omega)
      rwa [ae,be]
    have pick : localPoints ∈ witnessChoices color := by
      unfold witnessChoices
      rw [List.mem_reverse, List.mem_sublistsLen]
      refine ⟨List.sublist_of_subperm_of_pairwise (List.subperm_of_subset sorted.nodup ?_)
        sorted List.pairwise_lt_range, by simpa [localPoints] using size⟩
      intro a ha
      exact List.mem_range.mpr (localBound a ha)
    refine ⟨localPoints,pick,signed_of_chain ?_⟩
    apply chain_pull label (localPoints ++ [witnessEnd color])
    · have below (a : ℕ) (ha : a ∈ localPoints ++ [witnessEnd color]) : a < 15 := by
        rcases List.mem_append.mp ha with hl | hr
        · exact (localBound a hl).trans (by decide)
        · have eq : a = witnessEnd color := by simpa using hr
          subst a
          cases color <;> decide
      exact fun a ha b hb ab => reflects a b (below a ha) (below b hb) ab
    · simpa [List.map_append,mapEq] using chain
  apply PathEncoding.impossible (path_model_of_frame frame noSixCap noHept noSix noFive outgoing ?_)
  have qLabel : label 10 = q := frame.second
  have sLabel : label 9 = s := frame.start
  intro color
  cases color
  · apply liftWitness false [b₁,b₂,b₃,b₄] rfl
    · intro a ha
      exact requiredNine (Finset.mem_union_right _ (List.mem_toFinset.mpr ha))
    · change Chain c.cup false [b₁,b₂,b₃,b₄,label 10]
      rwa [qLabel]
  · apply liftWitness true [a₁,a₂,a₃,a₄,a₅] rfl
    · intro a ha
      exact requiredNine (Finset.mem_union_left _ (List.mem_toFinset.mpr ha))
    · change Chain c.cup true [a₁,a₂,a₃,a₄,a₅,label 9]
      rwa [sLabel]

/-- The local improvement isolated from the upstream numerical checks. -/
theorem es7_le_79_of_capacities (restricted : RestrictedBound 25)
    (balanced : ES7Subset.BalancedBound 49) (S : Finset Point)
    (generalPosition : ES7Final.GeneralPosition S) (size : 79 ≤ S.card) :
    HasConvexHeptagon (↑S : Set Point) :=
  es7_le_79_of_exchange exchange_forbidden restricted balanced S generalPosition size

#print axioms exchange_forbidden
#print axioms es7_le_79_of_capacities

end ES79
