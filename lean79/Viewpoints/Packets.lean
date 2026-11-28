import Alternating.Quad
import Hexagons.OrderedSigns
import ES8PlanarChains

/-! Determinant consequences of the four-sign condition in an auxiliary order. -/
namespace ES79.Viewpoints

open ES8Geometry ES79.Alternating ES79.Hexagons ES8PlanarChains

noncomputable def orientationSign (p : Nat → Point) (a b c : Nat) : Bool :=
  @decide _ (Classical.propDecidable (0 < orient (p a) (p b) (p c)))

theorem orientationSign_true {p : Nat → Point} {a b c : Nat} :
    orientationSign p a b c = true ↔ 0 < orient (p a) (p b) (p c) := by
  classical
  simp [orientationSign]

theorem orientationSign_false {p : Nat → Point} {a b c : Nat}
    (nonzero : orient (p a) (p b) (p c) ≠ 0) :
    orientationSign p a b c = false ↔ orient (p a) (p b) (p c) < 0 := by
  classical
  unfold orientationSign
  rw [decide_eq_false_iff_not]
  exact ⟨fun h => (le_of_not_gt h).lt_of_ne nonzero, fun h => not_lt_of_ge h.le⟩

structure RealizedPackets (p : Nat → Point) (S : Set Nat) : Prop where
  general : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
    orient (p a) (p b) (p c) ≠ 0
  packet : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
    coherent (orientationSign p a b c) (orientationSign p a b d)
      (orientationSign p a c d) (orientationSign p b c d) = true

theorem coherent_middle {a b c d : Bool} (h : coherent a b c d = true) (changeSign : b ≠ c) :
    a = b ∧ c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [coherent]

theorem coherent_same_endpoints {a b c d : Bool} (h : coherent a b c d = true) (same : a = d) :
    b = a ∧ c = a := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [coherent]

theorem all_signs_of_chain {p : Nat → Point} {S : Set Nat} (realized : RealizedPackets p S)
    (sign : Bool) (word : List Nat) (inside : ∀ a ∈ word, a ∈ S)
    (sorted : word.SortedLT) (chain : word.Chain3' (fun a b c => orientationSign p a b c = sign)) :
    OrderedTriples (fun a b c => orientationSign p a b c = sign) word := by
  apply chain3_all _ S _ word inside sorted.pairwise chain
  intro a ha b hb c hc d hd ab bc cd first last
  have middle := coherent_same_endpoints (realized.packet a ha b hb c hc d hd ab bc cd)
    (first.trans last.symm)
  exact ⟨middle.1.trans first,middle.2.trans first⟩

private theorem sign_middle_turns {p : Nat → Point} {S : Set Nat} (realized : RealizedPackets p S)
    {a b c d : Nat} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (ab : a < b) (bc : b < c) (cd : c < d) (sign : Bool)
    (left : orientationSign p a b d = sign) (right : orientationSign p a c d = !sign) :
    orientationSign p a b c = sign ∧ orientationSign p b c d = !sign := by
  have different : sign ≠ !sign := by cases sign <;> decide
  obtain ⟨early,late⟩ := coherent_middle (realized.packet a ha b hb c hc d hd ab bc cd)
    (fun eq => different (left.symm.trans (eq.trans right)))
  exact ⟨early.trans left,late.symm.trans right⟩

/-- A point of opposite sign between the endpoints of a homogeneous
chain has a positive turn with every increasing pair of chain vertices. -/
theorem turns_to_opposite_vertex {p : Nat → Point} {S : Set Nat} (realized : RealizedPackets p S)
    {C : Finset Nat} (within : ∀ a ∈ C, a ∈ S)
    {s t w : Nat} (hs : s ∈ C) (ht : t ∈ C) (hw : w ∈ S)
    (sw : s < w) (wt : w < t) (wOutside : w ∉ C)
    (bounds : ∀ a ∈ C, s ≤ a ∧ a ≤ t)
    (chain : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → 0 < orient (p a) (p b) (p c))
    (opposite : orient (p s) (p w) (p t) < 0) :
    ∀ a ∈ C, ∀ b ∈ C, a < b → 0 < orient (p a) (p b) (p w) := by
  have sign_pos {a b c : Nat} (pos : 0 < orient (p a) (p b) (p c)) := orientationSign_true.mpr pos
  have sign_neg {a b c : Nat} (neg : orient (p a) (p b) (p c) < 0) : orientationSign p a b c = false :=
    (orientationSign_false (ne_of_lt neg)).mpr neg
  have st := sw.trans wt
  have endpoint : 0 < orient (p s) (p t) (p w) := by
    rw [orient_swap_last]
    exact neg_pos.mpr opposite
  have anchor {v : Nat} (hv : v ∈ C) (sv : s < v) (vt : v < t) :
      0 < orient (p s) (p v) (p w) ∧ 0 < orient (p v) (p t) (p w) := by
    have original := sign_pos (chain s hs v hv t ht sv vt)
    rcases lt_or_gt_of_ne (fun eq => wOutside (eq ▸ hv) : v ≠ w) with vw | wv
    · obtain ⟨first,last⟩ := sign_middle_turns realized (within s hs) (within v hv) hw (within t ht)
        sv vw wt true original (sign_neg opposite)
      constructor
      · exact orientationSign_true.mp first
      · rw [orient_swap_last]
        exact neg_pos.mpr ((orientationSign_false (realized.general v (within v hv) w hw t (within t ht)
          (ne_of_lt vw) (ne_of_lt vt) (ne_of_lt wt))).mp last)
    · obtain ⟨first,last⟩ := sign_middle_turns realized (within s hs) hw (within v hv) (within t ht)
        sw wv vt false (sign_neg opposite) original
      constructor
      · rw [orient_swap_last]
        exact neg_pos.mpr ((orientationSign_false (realized.general s (within s hs) w hw v (within v hv)
          (ne_of_lt sw) (ne_of_lt sv) (ne_of_lt wv))).mp first)
      · rw [← orient_rotate (p w) (p v) (p t)]
        exact orientationSign_true.mp last
  intro a ha b hb ab
  rcases (bounds a ha).1.eq_or_lt with rfl | sa
  · rcases (bounds b hb).2.eq_or_lt with rfl | bt
    · exact endpoint
    exact (anchor hb ab bt).1
  rcases (bounds b hb).2.eq_or_lt with rfl | bt
  · exact (anchor ha sa ab).2
  have at' := ab.trans bt
  have aAnchor := anchor ha sa at'
  have bAnchor := anchor hb (sa.trans ab) bt
  rcases lt_or_gt_of_ne (fun eq => wOutside (eq ▸ hb) : b ≠ w) with bw | wb
  · have neg : orient (p a) (p w) (p t) < 0 := by rw [orient_swap_last]; exact neg_lt_zero.mpr aAnchor.2
    exact orientationSign_true.mp (sign_middle_turns realized (within a ha) (within b hb) hw
      (within t ht) ab bw wt true (sign_pos (chain a ha b hb t ht ab bt)) (sign_neg neg)).1
  rcases lt_or_gt_of_ne (fun eq => wOutside (eq ▸ ha) : a ≠ w) with aw | wa
  · have neg : orient (p s) (p w) (p b) < 0 := by rw [orient_swap_last]; exact neg_lt_zero.mpr bAnchor.1
    have last := (sign_middle_turns realized (within s hs) (within a ha) hw (within b hb)
      sa aw wb true (sign_pos (chain s hs a ha b hb sa ab)) (sign_neg neg)).2
    rw [orient_swap_last]
    exact neg_pos.mpr ((orientationSign_false (realized.general a (within a ha) w hw b (within b hb)
      (ne_of_lt aw) (ne_of_lt ab) (ne_of_lt wb))).mp last)
  · have neg : orient (p s) (p w) (p b) < 0 := by rw [orient_swap_last]; exact neg_lt_zero.mpr bAnchor.1
    have last := (sign_middle_turns realized (within s hs) hw (within a ha) (within b hb)
      sw wa ab false (sign_neg neg) (sign_pos (chain s hs a ha b hb sa ab))).2
    rw [← orient_rotate (p w) (p a) (p b)]
    exact orientationSign_true.mp last

end ES79.Viewpoints
