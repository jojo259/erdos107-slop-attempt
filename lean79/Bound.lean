import Endpoints

namespace ES79

open ES8Geometry ES8BalancedGeometry ES8ActualRanks ES8Subset
open ES7Geometry ES7Residual ES7ThreeChain ES7ProjectiveTransfer

private theorem finish_exchange {n : ℕ} {c : Configuration n} {selected core : Finset ℕ}
    (finite : ExchangeForbidden) (restricted : RestrictedBound 25) (scan : CupScan c selected)
    (noSixCap : ¬(colorConfig c.cup true).HasNCap 6 (Finset.range n))
    (noHept : ¬HasConvexHeptagon (Set.range c.point)) {x y : ℕ}
    (inSelected : core ⊆ selected) (before : ∀ a ∈ core, a < x) (size : core.card = 24)
    (noSix : ¬ChainOn c.cup true 6 core) (xSelected : x ∈ selected) (ySelected : y ∈ selected)
    (xy : x < y) (cap : ∀ t, y < t → t < n → c.cup x y t = false) : False := by
  have xAbsent : x ∉ core := fun h => (lt_irrefl x) (before x h)
  have insertSize : (insert x core).card = 25 := by simp [Finset.card_insert_of_notMem xAbsent, size]
  have noFive : ¬ChainOn c.cup false 5 core :=
    fun h => no_five_caps_selected scan noSixCap noHept (chainOn_mono inSelected h)
  have noFiveInsert : ¬ChainOn c.cup false 5 (insert x core) :=
    fun h => no_five_caps_selected scan noSixCap noHept
      (chainOn_mono (Finset.insert_subset_iff.mpr ⟨xSelected,inSelected⟩) h)
  have beforeY (a : ℕ) (ha : a ∈ insert x core) : a < y := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact xy
    · exact (before a ha).trans xy
  obtain ⟨points, cup, len, inside⟩ :=
    prefix25_has_sixCup finite scan restricted noSixCap noHept noFiveInsert insertSize ySelected beforeY
  obtain ⟨a,b,d,e,f,last,rfl⟩ := six_list cup len
  have uses := new_chain_uses_insert cup rfl inside noSix
  have eq : last = x := last_of_new_chain (points := [a,b,d,e,f]) before cup inside uses
  subst last
  obtain ⟨p,q,r,u,t,witness,tailIn⟩ := scan.starts x xSelected
  have tn := Finset.mem_range.mp (Finset.mem_sdiff.mp (tailIn t (by simp))).1
  have pAbsent : p ∉ core := fun h => (Finset.mem_sdiff.mp (tailIn p (by simp))).2 (inSelected h)
  have p_ne_y : p ≠ y := fun h => (Finset.mem_sdiff.mp (tailIn p (by simp))).2 (h.symm ▸ ySelected)
  have exchange := exchange_at finite scan noSixCap noHept xSelected tn (by omega) before noFive noSix
    witness ⟨a,b,d,e,f,cup,prefix_of_new_chain (points := [a,b,d,e,f]) cup inside⟩
  have excSize : (insert p core).card = 25 := by simp [Finset.card_insert_of_notMem pAbsent,size]
  have yp : y < p := by
    by_contra not_lt
    have py : p < y := by omega
    have beforeY' (z : ℕ) (hz : z ∈ insert p core) : z < y := by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact py
      · exact (before z hz).trans xy
    exact exchange.2
      (prefix25_has_sixCup finite scan restricted noSixCap noHept exchange.1 excSize ySelected beforeY')
  have pt : p < t := by
    have inc := witness.1.pairwise
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp inc).2).1 t (by simp)
  exact noHept (cup6_cap3 c x p q r u t y witness xy (yp.trans pt) (cap t (yp.trans pt) tn) tn)

private theorem list_four (points : List ℕ) (len : points.length = 4) :
    ∃ a b d e, points = [a,b,d,e] := by
  obtain ⟨_,a,b,d,e,heq⟩ := list_five (0 :: points) (by simp [len])
  exact ⟨a,b,d,e,(List.cons.inj heq).2⟩

theorem selected_card {n : ℕ} {c : Configuration n} {selected : Finset ℕ}
    (finite : ExchangeForbidden) (restricted : RestrictedBound 25) (scan : CupScan c selected)
    (noSixCap : ¬(colorConfig c.cup true).HasNCap 6 (Finset.range n))
    (noHept : ¬HasConvexHeptagon (Set.range c.point)) : selected.card ≤ 28 := by
  classical
  by_contra large
  obtain ⟨last29, inSelected, size29⟩ := Finset.exists_subset_card_eq (by omega : 29 ≤ selected.card)
  have nonempty : last29.Nonempty := Finset.card_pos.mp (by omega)
  let y := last29.max' nonempty
  have yIn : y ∈ last29 := Finset.max'_mem _ _
  have ySelected := inSelected yIn
  let P := last29.erase y
  have sizeP : P.card = 28 := by simp [P, Finset.card_erase_of_mem yIn, size29]
  have subsetP : P ⊆ selected := (Finset.erase_subset _ _).trans inSelected
  have beforeY (a : ℕ) (ha : a ∈ P) : a < y := Finset.lt_max'_of_mem_erase_max' last29 nonempty ha
  let E := cupEndpoints c P
  have subsetE : E ⊆ P := fun _ h => (mem_cupEndpoints.mp h).1
  have root (a : ℕ) (ha : a ∈ E) : RightRoot c.cup selected a := by
    obtain ⟨p,q,r,s,t,cup,inside⟩ := (mem_cupEndpoints.mp ha).2
    exact right_root_selected scan noSixCap noHept ⟨p,q,r,s,t,cup,fun v hv => subsetP (inside v hv)⟩
  have atMost24 (A : Finset ℕ) (sub : A ⊆ P)
      (avoid : ¬ChainOn c.cup true 6 A) : A.card ≤ 24 := by
    by_contra many
    obtain ⟨D, subD, sizeD⟩ := Finset.exists_subset_card_eq (by omega : 25 ≤ A.card)
    have noFive : ¬ChainOn c.cup false 5 D :=
      fun h => no_five_caps_selected scan noSixCap noHept (chainOn_mono (subD.trans (sub.trans subsetP)) h)
    exact avoid (chainOn_mono subD
      (prefix25_has_sixCup finite scan restricted noSixCap noHept noFive sizeD ySelected
        (fun a ha => beforeY a (sub (subD ha)))))
  have eLower : 4 ≤ E.card := by
    have h := atMost24 (P \ E) Finset.sdiff_subset (no_cup_off_endpoints c P)
    rw [Finset.card_sdiff_of_subset subsetE, sizeP] at h
    omega
  have eUpper : E.card ≤ 5 := by
    by_contra many
    let chosen := E.sort.take 6
    have len : chosen.length = 6 := by simp [chosen, Finset.length_sort, Nat.min_eq_left (by omega : 6 ≤ E.card)]
    have fromE (a : ℕ) (ha : a ∈ chosen) : a ∈ E :=
      (Finset.mem_sort (α := ℕ) (· ≤ ·)).mp (List.mem_of_mem_take ha)
    have orderChosen : chosen.Pairwise (· < ·) :=
      E.sortedLT_sort.pairwise.sublist (List.take_sublist _ _)
    have orderAll : (chosen ++ [y]).Pairwise (· < ·) := by
      apply List.pairwise_append.mpr
      refine ⟨orderChosen, by simp, ?_⟩
      intro a ha b hb
      have eq : b = y := by simpa using hb
      subst b
      exact beforeY _ (subsetE (fromE _ ha))
    have allSel : (chosen ++ [y]).In selected := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact subsetP (subsetE (fromE _ ha))
      · have eq : a = y := by simpa using ha
        exact eq.symm ▸ ySelected
    have chain : Chain c.cup true (chosen ++ [y]) := by
      apply chain_of_triples _ orderAll
      intro a ha b hb d hd ab bd
      have aChosen : a ∈ chosen := by
        rcases List.mem_append.mp ha with ha | ha
        · exact ha
        · have eq : a = y := by simpa using ha
          subst a
          rcases List.mem_append.mp hb with hb | hb
          · exact False.elim ((not_lt_of_gt (beforeY b (subsetE (fromE b hb)))) ab)
          · have eq : b = y := by simpa using hb
            exact False.elim ((lt_irrefl y) (eq ▸ ab))
      exact root a (fromE a aChosen) b (allSel b hb) d (allSel d hd) ab bd
    apply noHept
    apply hasNCup_heptagon c
    apply chainOn_cup.mp
    exact ⟨chosen ++ [y], chain, by simp [len], fun v hv => scan.bounded (allSel v hv)⟩
  have eCases : E.card = 4 ∨ E.card = 5 := by omega
  rcases eCases with four | five
  · obtain ⟨a,b,d,x,sorted⟩ := list_four E.sort (by simpa using four)
    have order := E.sortedLT_sort.pairwise
    rw [sorted] at order
    have ab : a < b := (List.pairwise_cons.mp order).1 b (by simp)
    have bd : b < d := (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 d (by simp)
    have dx : d < x := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).2).1 x (by simp)
    have emem (p : ℕ) (hp : p ∈ [a,b,d,x]) : p ∈ E := (Finset.mem_sort (α := ℕ) (· ≤ ·)).mp (sorted.symm ▸ hp)
    have ae := emem a (by simp)
    have be := emem b (by simp)
    have de := emem d (by simp)
    have xe := emem x (by simp)
    have sel (p : ℕ) (hp : p ∈ E) : p ∈ selected := subsetP (subsetE hp)
    have xy := beforeY x (subsetE xe)
    have forbiddenStart (p q r t : ℕ) (tn : t < n)
        (chain : Chain c.cup true [a,b,p,q,r,t]) : False := by
      have small := atMost24 (P \ E.erase b) Finset.sdiff_subset
        (no_cup_off_anchored_endpoints scan noHept subsetP (ne_of_lt ab) ae (root a ae) chain tn)
      rw [Finset.card_sdiff_of_subset ((Finset.erase_subset _ _).trans subsetE),
        Finset.card_erase_of_mem be, four, sizeP] at small
      omega
    let D := P \ E
    have dsize : D.card = 24 := by simp [D, Finset.card_sdiff_of_subset subsetE, sizeP, four]
    have dbefore (v : ℕ) (hv : v ∈ D) : v < x := by
      have vin := Finset.mem_sdiff.mp hv
      have extra : v ≠ x := fun eq => vin.2 (eq.symm ▸ xe)
      by_contra not_lt
      have xv : x < v := by omega
      exact forbiddenStart d x v y (Finset.mem_range.mp (scan.bounded ySelected))
        (six_of_roots ab bd dx xv (beforeY v vin.1) (sel b be) (sel d de) (sel x xe)
          (subsetP vin.1) ySelected (root a ae) (root b be) (root d de) (root x xe))
    apply finish_exchange finite restricted scan noSixCap noHept (Finset.sdiff_subset.trans subsetP)
      dbefore dsize (no_cup_off_endpoints c P) (sel x xe) ySelected xy
    intro t yt tn
    cases xt : c.cup x y t with
    | false => rfl
    | true =>
      exfalso
      apply forbiddenStart d x y t tn
      simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig]
      exact ⟨ab, root a ae b (sel b be) d (sel d de) ab bd, bd,
        root b be d (sel d de) x (sel x xe) bd dx, dx,
        root d de x (sel x xe) y ySelected dx xy, xy, xt, yt⟩
  · obtain ⟨a,b,d,e,x,sorted⟩ := list_five E.sort (by simpa using five)
    have order := E.sortedLT_sort.pairwise
    rw [sorted] at order
    have ab : a < b := (List.pairwise_cons.mp order).1 b (by simp)
    have bd : b < d := (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 d (by simp)
    have de : d < e := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).2).1 e (by simp)
    have ex : e < x := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).2).2).1 x (by simp)
    have emem (p : ℕ) (hp : p ∈ [a,b,d,e,x]) : p ∈ E := (Finset.mem_sort (α := ℕ) (· ≤ ·)).mp (sorted.symm ▸ hp)
    have ae := emem a (by simp)
    have be := emem b (by simp)
    have dEnd := emem d (by simp)
    have eEnd := emem e (by simp)
    have xEnd := emem x (by simp)
    have sel (p : ℕ) (hp : p ∈ E) : p ∈ selected := subsetP (subsetE hp)
    have xy := beforeY x (subsetE xEnd)
    have ambientCup := six_of_roots ab bd de ex xy (sel b be) (sel d dEnd) (sel e eEnd)
      (sel x xEnd) ySelected (root a ae) (root b be) (root d dEnd) (root e eEnd)
    let D := P \ E.erase b
    have dsize : D.card = 24 := by
      simp [D, Finset.card_sdiff_of_subset ((Finset.erase_subset _ _).trans subsetE),
        Finset.card_erase_of_mem be, sizeP, five]
    have dbefore (v : ℕ) (hv : v ∈ D) : v < x := by
      have vin := Finset.mem_sdiff.mp hv
      have extra : v ≠ x := fun eq => vin.2 (Finset.mem_erase.mpr ⟨by omega,eq.symm ▸ xEnd⟩)
      by_contra not_lt
      have xv : x < v := by omega
      have vy := beforeY v vin.1
      apply noHept
      apply hasNCup_heptagon c
      apply chainOn_cup.mp
      refine ⟨[a,b,d,e,x,v,y], ?_, rfl, ?_⟩
      · simp only [Chain,Config.Cup.cons3,Config.Cup.pair,colorConfig]
        exact ⟨ab, root a ae b (sel b be) d (sel d dEnd) ab bd, bd,
          root b be d (sel d dEnd) e (sel e eEnd) bd de, de,
          root d dEnd e (sel e eEnd) x (sel x xEnd) de ex, ex,
          root e eEnd x (sel x xEnd) v (subsetP vin.1) ex xv, xv,
          root x xEnd v (subsetP vin.1) y ySelected xv vy, vy⟩
      · intro p hp
        apply scan.bounded
        simp at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact ySelected | exact subsetP vin.1 | exact sel _ (emem _ (by simp))
    have yn := Finset.mem_range.mp (scan.bounded ySelected)
    apply finish_exchange finite restricted scan noSixCap noHept (Finset.sdiff_subset.trans subsetP)
      dbefore dsize (no_cup_off_anchored_endpoints scan noHept subsetP (ne_of_lt ab) ae (root a ae) ambientCup yn)
      (sel x xEnd) ySelected xy
    intro t yt tn
    cases xt : c.cup x y t with
    | false => rfl
    | true =>
      exfalso
      apply noHept
      apply hasNCup_heptagon c
      apply chainOn_cup.mp
      refine ⟨[a,b,d,e,x,y,t], ?_, rfl, ?_⟩
      · simp only [Chain, Config.Cup.cons3, Config.Cup.pair, colorConfig] at ambientCup ⊢
        obtain ⟨_, abd, _, bde, _, dex, _, exy, _⟩ := ambientCup
        exact ⟨ab, abd, bd, bde, de, dex, ex, exy, xy, xt, yt⟩
      · intro p hp
        simp at hp
        exact Finset.mem_range.mpr (by omega)

theorem asymmetric77 (finite : ExchangeForbidden) (restricted : RestrictedBound 25)
    (balanced : ES7Subset.BalancedBound 49) : AsymmetricBound 77 := by
  intro n c noSixCap noHept
  obtain ⟨selected,scan⟩ := exists_cupScan c
  have countSelected := selected_card finite restricted scan noSixCap noHept
  let remainder := Finset.range n \ selected
  have bounded : remainder ⊆ Finset.range n := Finset.sdiff_subset
  let labels : Finset (Fin n) := labelsAsFin remainder
  have labels_eq : natSet labels = remainder := natSet_labelsAsFin bounded
  have noCap : ¬(colorConfig c.cup true).HasNCap 6 (natSet labels) := by
    rw [labels_eq]
    exact fun h => noSixCap (chainOn_cap.mp (chainOn_mono bounded (chainOn_cap.mpr h)))
  have noCup : ¬(colorConfig c.cup true).HasNCup 6 (natSet labels) := by
    rw [labels_eq]
    exact fun h => scan.complement (chainOn_cup.mpr h)
  have left := ES7Subset.balanced_subset_bound balanced c labels noCap noCup noHept
  change (labelsAsFin (n := n) remainder).card ≤ 49 at left
  rw [card_labelsAsFin bounded] at left
  have total := Finset.card_sdiff_add_card_eq_card scan.bounded
  change remainder.card + selected.card = (Finset.range n).card at total
  rw [Finset.card_range] at total
  omega

theorem es7_le_79_of_exchange (finite : ExchangeForbidden)
    (restricted : RestrictedBound 25) (balanced : ES7Subset.BalancedBound 49)
    (S : Finset Point) (generalPosition : ES7Final.GeneralPosition S) (size : 79 ≤ S.card) :
    HasConvexHeptagon (↑S : Set Point) :=
  es7_of_asymmetric_bound (asymmetric77 finite restricted balanced) S generalPosition size

#print axioms es7_le_79_of_exchange

end ES79
