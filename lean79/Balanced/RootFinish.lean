import Balanced.TwoRemovals
import Balanced.HullExtension
import ES6Seventeen

/-! Use the two removable corners on the side of a median hull ray. -/
namespace ES79.Balanced

open ES8Geometry ES8Projective ES79.Hexagons

set_option maxRecDepth 4096

private theorem labelled_hexagon_on_seventeen (p : Fin 33 → Point) (inj : Function.Injective p)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    (S : Finset (Fin 33)) (card : S.card = 17) : HasConvexHexagon (p '' (↑S : Set (Fin 33))) := by
  classical
  have gp : ES8Final.GeneralPosition (S.image p) := by
    intro a ha b hb c hc ab bc ac
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
    exact general i j k (fun eq => ab (congrArg p eq)) (fun eq => ac (congrArg p eq))
      (fun eq => bc (congrArg p eq))
  have equal : (↑(S.image p) : Set Point) = p '' (↑S : Set (Fin 33)) := by ext q; exact Finset.mem_image
  rw [← equal]
  exact hexagon_on_seventeen _ ((Finset.card_image_of_injective _ inj).trans card) gp

theorem complementary_hexagon {p : Fin 33 → Point} (inj : Function.Injective p)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    (S : SmallSide) : HasConvexHexagon (p '' (↑S.valᶜ : Set (Fin 33))) :=
  labelled_hexagon_on_seventeen p inj general _ (by simp [Finset.card_compl,S.property])

private theorem heptagon_from_sorted_inner {p : Fin 33 → Point} (root : p 0 = (0,0))
    (positive : ∀ i, 0 < i → 0 < (p i).1)
    (ordered : ∀ i j, 0 < i → i < j → (project (p i)).1 < (project (p j)).1)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    {B b : Fin 33} (Bb : B < b) (BPos : 0 < B)
    (I : Finset (Fin 33)) (four : I.card = 4) (between : ∀ i ∈ I, 0 < i ∧ i < B)
    (old : ConvexPosition (p '' (↑(insert 0 (insert B I)) : Set (Fin 33))))
    (turn : ∀ i ∈ I, 0 < orient (p i) (p B) (p b)) : ES7Geometry.HasConvexHeptagon (Set.range p) := by
  classical
  let order := I.orderEmbOfFin four
  let pick (i : Fin 6) : Fin 33 := if h : i.val < 4 then order ⟨i.val,h⟩ else if i = 4 then B else b
  have pickSmall {i : Fin 6} (hi : i.val < 4) : pick i = order ⟨i.val,hi⟩ := dif_pos hi
  have pickB : pick 4 = B := by simp [pick]
  have pickLast : pick 5 = b := by simp [pick]
  have nonroot (i : Fin 6) : 0 < pick i := by
    by_cases hi : i.val < 4
    · rw [pickSmall hi]
      exact (between _ (I.orderEmbOfFin_mem four _)).1
    have eq : i = 4 ∨ i = 5 := by
      have val := i.isLt
      rcases (show i.val = 4 ∨ i.val = 5 by omega) with atFour | atFive
      · exact Or.inl (Fin.ext atFour)
      · exact Or.inr (Fin.ext atFive)
    rcases eq with rfl | rfl
    · rw [pickB]; exact BPos
    · rw [pickLast]; exact BPos.trans Bb
  have pickMono : StrictMono pick := by
    intro i j ij
    have val : i.val < j.val := ij
    have bound := j.isLt
    by_cases hj : j.val < 4
    · rw [pickSmall (val.trans hj),pickSmall hj]
      exact order.strictMono val
    by_cases hi : i.val < 4
    · rw [pickSmall hi]
      have before := (between _ (I.orderEmbOfFin_mem four ⟨i.val,hi⟩)).2
      rcases (show j.val = 4 ∨ j.val = 5 by omega) with jFour | jFive
      · rw [show j = 4 from Fin.ext jFour,pickB]; exact before
      · rw [show j = 5 from Fin.ext jFive,pickLast]; exact before.trans Bb
    have iBound := i.isLt
    rw [show i = 4 from Fin.ext (by omega), show j = 5 from Fin.ext (by omega),pickB,pickLast]
    exact Bb
  have sides : ({(0,0)} ∪ {q | ∃ i : Fin 6, i.val < 5 ∧ p (pick i) = q} : Set Point) =
      p '' (↑(insert 0 (insert B I)) : Set (Fin 33)) := by
    ext q
    constructor
    · rintro (atRoot | ⟨i,hi,rfl⟩)
      · have eq : q = (0,0) := atRoot
        exact ⟨0,by simp,root.trans eq.symm⟩
      · refine ⟨_,?_,rfl⟩
        by_cases small : i.val < 4
        · rw [pickSmall small]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (I.orderEmbOfFin_mem four _))
        rw [show i = 4 from Fin.ext (by omega),pickB]
        simp
    · rintro ⟨i,hi,rfl⟩
      rcases Finset.mem_insert.mp hi with rfl | rest
      · exact Or.inl root
      rcases Finset.mem_insert.mp rest with rfl | inI
      · exact Or.inr ⟨4,by decide,congrArg p pickB⟩
      have inRange : i ∈ Set.range order := by
        change i ∈ Set.range (I.orderEmbOfFin four)
        rwa [Finset.range_orderEmbOfFin]
      obtain ⟨j,rfl⟩ := inRange
      exact Or.inr ⟨⟨j.val,j.isLt.trans (by decide)⟩,j.isLt.trans (by decide),congrArg p (pickSmall j.isLt)⟩
  refine extend_rooted_hexagon (p ∘ pick) (fun i => positive _ (nonroot i))
    (fun i j ij => ordered _ _ (nonroot i) (pickMono ij))
    (fun i j k ij jk => general _ _ _ (ne_of_lt (pickMono ij))
      (ne_of_lt (pickMono (ij.trans jk))) (ne_of_lt (pickMono jk))) ?_ ?_ _ ⟨0,root⟩ (fun i => ⟨pick i,rfl⟩)
  · rw [← sides] at old
    exact old
  · change 0 < orient (p (pick 3)) (p (pick 4)) (p (pick 5))
    rw [pickSmall (by decide : (3 : Fin 6).val < 4),pickB,pickLast]
    exact turn _ (I.orderEmbOfFin_mem four _)

theorem heptagon_in_rooted_branch (p : Fin 33 → Point) (root : p 0 = (0,0))
    (positive : ∀ i, 0 < i → 0 < (p i).1)
    (ordered : ∀ i j, 0 < i → i < j → (project (p i)).1 < (project (p j)).1)
    (xInj : Function.Injective (fun i => (p i).1))
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    (noSmall : ∀ (U : SmallSide) u, StrictSide p u U.val →
      ¬ HasConvexHexagon (p '' (↑U.val : Set (Fin 33)))) : ES7Geometry.HasConvexHeptagon (Set.range p) := by
  classical
  have inj : Function.Injective p := fun i j eq => xInj (congrArg Prod.fst eq)
  let B : Fin 33 := 16
  have rootB : (0 : Fin 33) < B := by decide
  let W := Finset.Iio B
  have wCard : W.card = 16 := Fin.card_Iio _
  have rootIn : (0 : Fin 33) ∈ W := Finset.mem_Iio.mpr rootB
  have BnotW : B ∉ W := fun mem => lt_irrefl _ (Finset.mem_Iio.mp mem)
  let T := insert B W
  have tCard : T.card = 17 := by rw [Finset.card_insert_of_notMem BnotW,wCard]
  let V := Tᶜ
  have vCard : V.card = 16 := by simp [V,Finset.card_compl,tCard]
  have vLater (i : Fin 33) : i ∈ V ↔ B < i := by
    change i ∈ (insert B (Finset.Iio B))ᶜ ↔ B < i
    rw [Finset.mem_compl,Finset.mem_insert,Finset.mem_Iio,← le_iff_eq_or_lt,not_le]
  let u : Point := (-(project (p B)).1,1)
  have atRoot : projection u (p 0) = 0 := by simp [root,projection]
  have slope (i : Fin 33) (hi : 0 < i) : projection u (p i) =
      (p i).1 * ((project (p i)).1 - (project (p B)).1) := by
    unfold u projection project
    dsimp
    field_simp [ne_of_gt (positive i hi),ne_of_gt (positive B rootB)]
    ring
  have atB : projection u (p B) = 0 := by rw [slope B rootB,sub_self,mul_zero]
  have before (i : Fin 33) (hi : i ∈ W) (notRoot : i ≠ 0) : projection u (p i) < 0 := by
    have iPos := Fin.pos_iff_ne_zero.mpr notRoot
    rw [slope i iPos]
    exact mul_neg_of_pos_of_neg (positive i iPos) (sub_neg.mpr (ordered _ _ iPos (Finset.mem_Iio.mp hi)))
  have after (i : Fin 33) (hi : i ∈ V) : 0 < projection u (p i) := by
    have later := (vLater i).mp hi
    have iPos := rootB.trans later
    rw [slope i iPos]
    exact mul_pos (positive i iPos) (sub_pos.mpr (ordered _ _ rootB later))
  have scoreW (i : Fin 33) (hi : i ∈ W) : projection u (p i) ≤ 0 := by
    by_cases ir : i = 0
    · simp [ir,atRoot]
    exact (before i hi ir).le
  have orderV : StrictSide p (-u) V := by
    intro i hi j hj
    have v : projection u (p j) ≤ 0 := by
      have mem : j ∈ T := Classical.byContradiction (fun no => hj (Finset.mem_compl.mpr no))
      rcases Finset.mem_insert.mp mem with rfl | tj
      · rw [atB]
      exact scoreW j tj
    have neg (a : Fin 33) : projection (-u) (p a) = -projection u (p a) := by
      simp only [projection,Prod.fst_neg,Prod.snd_neg]; ring
    rw [neg,neg]
    exact neg_lt_neg (v.trans_lt (after i hi))
  have orderW : ∃ w, StrictSide p w W := by
    refine strictSide_of_tie_break p W u (1,0) ?_ ?_
    · intro i hi j hj
      by_cases jb : j = B
      · rw [jb,atB]; exact scoreW i hi
      exact (scoreW i hi).trans (after j (Finset.mem_compl.mpr (by simp [T,jb,hj]))).le
    · intro i hi j hj tie
      have jb : j = B := by
        by_contra notB
        have above := after j (Finset.mem_compl.mpr (by simp [T,notB,hj]))
        linarith only [above,scoreW i hi,tie]
      have ir : i = 0 := by
        by_contra notRoot
        simp only [jb,atB] at tie
        exact (ne_of_lt (before i hi notRoot)) tie
      rw [ir,jb]
      simpa [projection,root] using positive B rootB
  let W' := insert B (W.erase 0)
  have w'Card : W'.card = 16 := by
    rw [Finset.card_insert_of_notMem (fun h => BnotW (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem rootIn,wCard]
  have orderW' : ∃ w, StrictSide p w W' := by
    have inside (i : Fin 33) (hi : i ∈ W') : projection u (p i) ≤ 0 := by
      rcases Finset.mem_insert.mp hi with rfl | wi
      · rw [atB]
      exact (before i (Finset.mem_of_mem_erase wi) (Finset.ne_of_mem_erase wi)).le
    have outside (j : Fin 33) (hj : j ∉ W') (jr : j ≠ 0) : j ∈ V := by
      apply Finset.mem_compl.mpr
      intro atT
      rcases Finset.mem_insert.mp atT with rfl | jw
      · exact hj (Finset.mem_insert_self _ _)
      exact hj (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨jr,jw⟩))
    refine strictSide_of_tie_break p W' u (-1,0) ?_ ?_
    · intro i hi j hj
      by_cases jr : j = 0
      · rw [jr,atRoot]; exact inside i hi
      exact (inside i hi).trans (after j (outside j hj jr)).le
    · intro i hi j hj tie
      have jr : j = 0 := by
        by_contra neq
        linarith only [after j (outside j hj neq),inside i hi,tie]
      have ib : i = B := by
        by_contra neq
        have wi := (Finset.mem_insert.mp hi).resolve_left neq
        simp only [jr,atRoot] at tie
        exact (ne_of_lt (before i (Finset.mem_of_mem_erase wi) (Finset.ne_of_mem_erase wi))) tie
      rw [ib,jr]
      simpa [projection,root] using positive B rootB
  obtain ⟨w,wSide⟩ := orderW
  obtain ⟨w',w'Side⟩ := orderW'
  have BnotV : B ∉ V := fun h => (lt_irrefl _) ((vLater _).mp h)
  let large : LargeSide := ⟨insert B V,by rw [Finset.card_insert_of_notMem BnotV, vCard]⟩
  have complementW : Wᶜ = large.val := by
    ext i
    change i ∈ (Finset.Iio B)ᶜ ↔ i ∈ insert B V
    rw [Finset.mem_compl,Finset.mem_Iio,Finset.mem_insert,vLater]
    exact not_lt.trans (le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl))
  have largeSide : StrictSide p (-w) large.val := complementW ▸ strictSide_compl wSide
  obtain ⟨pairDir,vAt,lAt⟩ := common_direction_of_insert BnotV orderV largeSide
  have BRem : Removable p large B := by
    refine ⟨pairDir,lAt,Finset.mem_insert_self _ _,fun i hi ib => ?_⟩
    exact vAt i ((Finset.mem_insert.mp hi).resolve_left ib) B BnotV
  have two := exactly_two_removable xInj general noSmall (V := large) (mem_largeSides.mpr ⟨_,largeSide⟩)
  have more : (removables p large).erase B |>.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (mem_removables.mpr BRem),two]
    decide
  obtain ⟨b,hb⟩ := more
  have bB := Finset.ne_of_mem_erase hb
  have bRem := mem_removables.mp (Finset.mem_of_mem_erase hb)
  obtain ⟨dir,sep,tie,_⟩ := tie_of_two_removable large inj general noSmall (Ne.symm bB) BRem bRem
  have bIn : b ∈ V := by
    obtain ⟨_,_,h,_⟩ := bRem
    exact (Finset.mem_insert.mp h).resolve_left bB
  have Bb := (vLater b).mp bIn
  have dirNonzero : dir ≠ (0,0) := by
    intro zero
    have separated := sep B (Finset.mem_insert_self _ _) 0 (by rw [← complementW]; simp [rootIn])
    simp [zero,projection] at separated
  have radial : 0 < orient (p 0) (p B) (p b) := by
    rw [root, ES7ProjectiveTransfer.radial_identity _ _ (ne_of_gt (positive B rootB))
      (ne_of_gt (positive b (rootB.trans Bb)))]
    exact mul_pos (mul_pos (positive B rootB) (positive b (rootB.trans Bb))) (sub_pos.mpr (ordered _ _ rootB Bb))
  have turns (i : Fin 33) (hi : i ∈ W) : 0 < orient (p i) (p B) (p b) := by
    have cyclic (a b c : Point) : orient b c a = orient a b c := by unfold orient; ring
    rw [← cyclic (p i) (p B) (p b)]
    apply turn_on_same_side dirNonzero tie
      (sep B (Finset.mem_insert_self _ _) 0 (by rw [← complementW]; simp [rootIn]))
      (sep B (Finset.mem_insert_self _ _) i (by rw [← complementW]; simp [hi]))
    rw [cyclic (p 0) (p B) (p b)]
    exact radial
  obtain ⟨X,six,within,convex⟩ := labelled_hexagon_on_seventeen p inj general T tCard
  let labels := T.filter (fun i => p i ∈ X)
  have imageX : labels.image p = X := by
    ext q
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
    · intro hx
      obtain ⟨i,hi,rfl⟩ := within hx
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,hx⟩)
  have labelsSix : labels.card = 6 := by rw [← Finset.card_image_of_injective _ inj,imageX,six]
  have witness (Y : Finset (Fin 33)) (sub : labels ⊆ Y) : HasConvexHexagon (p '' (↑Y : Set (Fin 33))) := by
    refine ⟨X,six,?_,convex⟩
    intro z hz
    rw [← imageX] at hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨i,sub hi,rfl⟩
  have Bin : B ∈ labels := by
    by_contra missing
    apply noSmall ⟨W,wCard⟩ w wSide
    exact witness W (fun i hi => (Finset.mem_insert.mp (Finset.mem_filter.mp hi).1).resolve_left
      (fun eq => missing (eq ▸ hi)))
  have Ain : (0 : Fin 33) ∈ labels := by
    by_contra missing
    apply noSmall ⟨W',w'Card⟩ w' w'Side
    apply witness W'
    intro i hi
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp hi).1 with rfl | hw
    · exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun eq => missing (eq ▸ hi),hw⟩)
  let I := (labels.erase B).erase 0
  have ipos (i : Fin 33) (hi : i ∈ I) : 0 < i ∧ i < B := by
    obtain ⟨ir,rest⟩ := Finset.mem_erase.mp hi
    obtain ⟨ib,mem⟩ := Finset.mem_erase.mp rest
    exact ⟨Fin.pos_iff_ne_zero.mpr ir, Finset.mem_Iio.mp
      ((Finset.mem_insert.mp (Finset.mem_filter.mp mem).1).resolve_left ib)⟩
  have iCard : I.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne_of_lt rootB,Ain⟩),
      Finset.card_erase_of_mem Bin,labelsSix]
  have Ieq : insert 0 (insert B I) = labels := by
    dsimp only [I]
    rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨ne_of_gt rootB,Bin⟩),
      Finset.insert_erase Ain]
  apply heptagon_from_sorted_inner root positive ordered general Bb rootB I iCard ipos _
    (fun i hi => turns i (Finset.mem_Iio.mpr (ipos i hi).2))
  rw [Ieq, ← Finset.coe_image, imageX]
  exact convex

end ES79.Balanced
