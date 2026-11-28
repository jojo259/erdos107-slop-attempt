import Viewpoints.BaekTransfer
import Viewpoints.ChartRules

/-! The two-viewpoint argument once the old points have radial labels. -/
namespace ES79.Viewpoints

open ES8Geometry ES79.Hexagons

theorem chart_no_flanking_pairs {p : Nat → Point} {A : Finset Nat} {tip : Nat}
    (oldPositive : ∀ a ∈ A, 0 < (p a).1) (tipNegative : (p tip).1 < 0)
    (radial : ∀ a ∈ A, ∀ b ∈ A, a < b → (viewProject (p a)).1 < (viewProject (p b)).1)
    (noFour : ¬ HasPositiveFour p A) :
    ¬ ((∃ a ∈ A, ∃ b ∈ A, a < b ∧ (viewProject (p b)).1 < (viewProject (p tip)).1 ∧
        0 < orient (viewProject (p a)) (viewProject (p b)) (viewProject (p tip))) ∧
      (∃ c ∈ A, ∃ d ∈ A, c < d ∧ (viewProject (p tip)).1 < (viewProject (p c)).1 ∧
        0 < orient (viewProject (p c)) (viewProject (p d)) (viewProject (p tip)))) := by
  rintro ⟨⟨a,ha,b,hb,ab,before,leftBelow⟩,⟨c,hc,d,hd,cd,after,rightBelow⟩⟩
  have bc : b < c := by
    by_contra! h
    rcases h.eq_or_lt with rfl | cb
    · exact lt_asymm before after
    exact (not_lt_of_ge (radial c hc b hb cb).le) (before.trans after)
  have below (a : Nat) (ha : a ∈ A) : (viewProject (p tip)).2 < (viewProject (p a)).2 := by
    exact (one_div_neg.mpr tipNegative).trans (one_div_pos.mpr (oldPositive a ha))
  obtain ⟨abc,abd,acd,bcd⟩ := four_of_flanking_pairs (radial a ha b hb ab) before after (radial c hc d hd cd)
    (below b hb) (below c hc) leftBelow rightBelow
  have transfer {i j k : Nat} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
      (turn : 0 < orient (viewProject (p i)) (viewProject (p j)) (viewProject (p k))) :
      0 < orient (p i) (p j) (p k) := by
    apply pos_of_turnSign
    rw [← chart_sign_same (oldPositive i hi) (oldPositive j hj) (oldPositive k hk)]
    exact turnSign_pos turn
  exact noFour ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,cd,transfer ha hb hc abc,transfer ha hb hd abd,
    transfer ha hc hd acd,transfer hb hc hd bcd⟩

theorem all_bad_pairs_on_one_side {p : Nat → Point} {A : Finset Nat} {tip : Nat}
    (oldPositive : ∀ a ∈ A, 0 < (p a).1) (tipNegative : (p tip).1 < 0)
    (radial : ∀ a ∈ A, ∀ b ∈ A, a < b → (viewProject (p a)).1 < (viewProject (p b)).1)
    (distinct : ∀ a ∈ A, (viewProject (p tip)).1 ≠ (viewProject (p a)).1)
    (noFour : ¬ HasPositiveFour p A) :
    (∀ a ∈ A, ∀ b ∈ A, a < b → 0 < orient (viewProject (p a)) (viewProject (p b)) (viewProject (p tip)) →
      (viewProject (p tip)).1 < (viewProject (p a)).1) ∨
    (∀ a ∈ A, ∀ b ∈ A, a < b → 0 < orient (viewProject (p a)) (viewProject (p b)) (viewProject (p tip)) →
      (viewProject (p b)).1 < (viewProject (p tip)).1) := by
  have below (a : Nat) (ha : a ∈ A) : (viewProject (p tip)).2 < (viewProject (p a)).2 := by
    exact (one_div_neg.mpr tipNegative).trans (one_div_pos.mpr (oldPositive a ha))
  have each {a b : Nat} (ha : a ∈ A) (hb : b ∈ A) (_ : a < b)
      (bad : 0 < orient (viewProject (p a)) (viewProject (p b)) (viewProject (p tip))) :
      (viewProject (p tip)).1 < (viewProject (p a)).1 ∨ (viewProject (p b)).1 < (viewProject (p tip)).1 := by
    rcases lt_or_gt_of_ne (distinct a ha) with right | aq
    · exact Or.inl right
    rcases lt_or_gt_of_ne (distinct b hb) with qb | left
    · exact False.elim ((not_lt_of_ge bad.le) (turn_below_between aq qb (below a ha) (below b hb)))
    exact Or.inr left
  by_cases left : ∃ a ∈ A, ∃ b ∈ A, a < b ∧ (viewProject (p b)).1 < (viewProject (p tip)).1 ∧
    0 < orient (viewProject (p a)) (viewProject (p b)) (viewProject (p tip))
  · right
    intro a ha b hb ab bad
    rcases each ha hb ab bad with right | leftRank
    · exact False.elim (chart_no_flanking_pairs oldPositive tipNegative radial noFour
        ⟨left,⟨a,ha,b,hb,ab,right,bad⟩⟩)
    · exact leftRank
  · left
    intro a ha b hb ab bad
    exact (each ha hb ab bad).resolve_right (fun rank => left ⟨a,ha,b,hb,ab,rank,bad⟩)

theorem two_viewpoints_chart_right (n : Nat) (ng : 4 ≤ n) (p : Nat → Point)
    (A : Finset Nat) (tip : Nat) (size : Nat.choose (n-1) 2 + 1 ≤ A.card)
    (tipLast : ∀ a ∈ A, a < tip) (oldPositive : ∀ a ∈ A, 0 < (p a).1) (tipNegative : (p tip).1 < 0)
    (radial : ∀ a ∈ A, ∀ b ∈ A, a < b → (viewProject (p a)).1 < (viewProject (p b)).1)
    (distinct : ∀ a ∈ A, (viewProject (p tip)).1 ≠ (viewProject (p a)).1)
    (general : ∀ a ∈ insert tip A, ∀ b ∈ insert tip A, ∀ c ∈ insert tip A,
      a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    (inj : Set.InjOn p (↑(insert tip A) : Set Nat))
    (noFour : ¬ HasPositiveFour p A) (noPolygon : ¬ HasConvexPolygon n (p '' (↑(insert tip A) : Set Nat)))
    (badRight : ∀ a ∈ A, ∀ b ∈ A, a < b → 0 < orient (viewProject (p a)) (viewProject (p b)) (viewProject (p tip)) →
      (viewProject (p tip)).1 < (viewProject (p a)).1) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a < b ∧ b < c ∧ 0 < orient (p a) (p b) (p c) ∧
      0 < orient (p a) (p b) (p tip) ∧ 0 < orient (p a) (p c) (p tip) ∧ 0 < orient (p b) (p c) (p tip) := by
  let T := insert tip A
  have existsTip : tip ∈ T := Finset.mem_insert_self _ _
  have oldMem (i : Nat) (hi : i ∈ A) : i ∈ T := Finset.mem_insert_of_mem hi
  have tipNew : tip ∉ A := fun m => (lt_irrefl _) (tipLast tip m)
  have old_of_lt {a : Nat} (ha : a ∈ T) (atLeft : a < tip) : a ∈ A :=
    (Finset.mem_insert.mp ha).resolve_left (ne_of_lt atLeft)
  have max_bound {a : Nat} (ha : a ∈ T) : a ≤ tip :=
    (Finset.mem_insert.mp ha).elim (fun eq => eq ▸ le_rfl) (fun mem => (tipLast _ mem).le)
  have nonzero {a : Nat} (ha : a ∈ T) : (p a).1 ≠ 0 := by
    rcases Finset.mem_insert.mp ha with rfl | old
    · exact ne_of_lt tipNegative
    exact ne_of_gt (oldPositive a old)
  let q := viewProject ∘ p
  have qGP {a b c : Nat} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : orient (q a) (q b) (q c) ≠ 0 :=
    chart_general (nonzero ha) (nonzero hb) (nonzero hc) (general a ha b hb c hc ab ac bc)
  have same {a b c : Nat} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
      turnSign (q a) (q b) (q c) = orientationSign p a b c :=
    chart_sign_same (oldPositive a ha) (oldPositive b hb) (oldPositive c hc)
  have realized : RealizedPackets p (↑T : Set Nat) := by
    refine ⟨general,?_⟩
    intro a ha b hb c hc d hd ab bc cd
    have aOld := old_of_lt ha ((ab.trans (bc.trans cd)).trans_le (max_bound hd))
    have bOld := old_of_lt hb ((bc.trans cd).trans_le (max_bound hd))
    have cOld := old_of_lt hc (cd.trans_le (max_bound hd))
    by_cases dTip : d = tip
    · subst d
      have opposite {i j : Nat} (hi : i ∈ A) (hj : j ∈ A) (ij : i < j) :
          orientationSign p i j tip = !turnSign (q tip) (q i) (q j) := by
        rw [turnSign_cyclic (q tip) (q i) (q j)]
        exact original_sign_opposite (oldPositive i hi) (oldPositive j hj) tipNegative
          (general i (oldMem i hi) j (oldMem j hj) tip existsTip (ne_of_lt ij)
            (ne_of_lt (tipLast i hi)) (ne_of_lt (tipLast j hj)))
      have after {i j : Nat} (hi : i ∈ A) (hj : j ∈ A) (ij : i < j) (pos : 0 < orient (q tip) (q i) (q j)) :
          (q tip).1 < (q i).1 := badRight i hi j hj ij (by
        change 0 < orient (q i) (q j) (q tip)
        rwa [← orient_rotate (q tip) (q i) (q j)])
      rw [← same aOld bOld cOld,opposite aOld bOld ab,opposite aOld cOld (ab.trans bc),opposite bOld cOld bc]
      apply rotate_negate_packet
      exact opposite_image_first (radial a aOld b bOld ab) (radial b bOld c cOld bc)
        (qGP existsTip ha hb (ne_of_gt (tipLast a aOld)) (ne_of_gt (tipLast b bOld)) (ne_of_lt ab))
        (qGP existsTip ha hc (ne_of_gt (tipLast a aOld)) (ne_of_gt cd) (ne_of_lt (ab.trans bc)))
        (qGP existsTip hb hc (ne_of_gt (tipLast b bOld)) (ne_of_gt cd) (ne_of_lt bc))
        (qGP ha hb hc (ne_of_lt ab) (ne_of_lt (ab.trans bc)) (ne_of_lt bc)) (distinct a aOld)
        (after aOld bOld ab) (after aOld cOld (ab.trans bc)) (after bOld cOld bc)
    · have dOld := (Finset.mem_insert.mp hd).resolve_left dTip
      rw [← same aOld bOld cOld,← same aOld bOld dOld,← same aOld cOld dOld,← same bOld cOld dOld]
      exact ordered_turnSigns (q a) (q b) (q c) (q d) (radial a aOld b bOld ab) (radial b bOld c cOld bc)
        (radial c cOld d dOld cd) (qGP ha hb hc (ne_of_lt ab) (ne_of_lt (ab.trans bc)) (ne_of_lt bc))
        (qGP ha hb hd (ne_of_lt ab) (ne_of_lt (ab.trans (bc.trans cd))) (ne_of_lt (bc.trans cd)))
        (qGP ha hc hd (ne_of_lt (ab.trans bc)) (ne_of_lt (ab.trans (bc.trans cd))) (ne_of_lt cd))
        (qGP hb hc hd (ne_of_lt bc) (ne_of_lt (bc.trans cd)) (ne_of_lt cd))
  have enough : Nat.choose (n-1) 2 + 2 ≤ T.card := by
    rw [Finset.card_insert_of_notMem tipNew]
    omega
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,cd,abc,abd,acd,bcd⟩ :=
    (baek_four_or_polygon n ng T enough realized inj).resolve_right noPolygon
  have aOld := old_of_lt ha ((ab.trans (bc.trans cd)).trans_le (max_bound hd))
  have bOld := old_of_lt hb ((bc.trans cd).trans_le (max_bound hd))
  have cOld := old_of_lt hc (cd.trans_le (max_bound hd))
  have dTip : d = tip := by
    by_contra other
    exact noFour ⟨a,aOld,b,bOld,c,cOld,d,(Finset.mem_insert.mp hd).resolve_left other,ab,bc,cd,abc,abd,acd,bcd⟩
  subst d
  exact ⟨a,aOld,b,bOld,c,cOld,ab,bc,abc,abd,acd,bcd⟩

end ES79.Viewpoints
