import Alternating.EvenSeven
import Alternating.Signs
import Hexagons.RootChart
import Viewpoints.ChartRules

/-! The geometric child of the seventeen-point reduction on Left to Solve. -/
namespace ES79.LeftToSolve

open ES8Geometry ES8BalancedGeometry ES8CoordinateMaps ES8Projective
open ES79.Alternating ES79.Hexagons ES79.Viewpoints

abbrev Table (n : Nat) := Fin n → Fin n → Fin n → Bool

def Packet {n : Nat} (g : Table n) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

def Even {n : Nat} (g : Table n) (a b c d : Fin n) : Prop :=
  (((g a b c).xor (g a b d)).xor (g a c d)).xor (g b c d) = false

def AllEven {n : Nat} (g : Table n) (S : Finset (Fin n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d → Even g a b c d

def IntegerRealized {n : Nat} (o : Table n) : Prop :=
  ∃ x y : Fin n → ℤ, StrictMono x ∧
    ∀ a b c, a < b → b < c →
      let D := (x b-x a)*(y c-y a)-(y b-y a)*(x c-x a)
      D ≠ 0 ∧ o a b c = decide (0 < D)

private theorem turn_hasSign {a b c : Point} (gp : orient a b c ≠ 0) :
    HasSign (!turnSign a b c) (orient a b c) := by
  rcases lt_or_gt_of_ne gp with neg | pos
  · simp [turnSign_neg neg,HasSign,neg]
  · simp [turnSign_pos pos,HasSign,pos]

private theorem even_iff_quad {n : Nat} (p : Fin n → Point) (a b c d : Fin n)
    (abc : orient (p a) (p b) (p c) ≠ 0) (abd : orient (p a) (p b) (p d) ≠ 0)
    (acd : orient (p a) (p c) (p d) ≠ 0) (bcd : orient (p b) (p c) (p d) ≠ 0) :
    Even (fun i j k => turnSign (p i) (p j) (p k)) a b c d ↔
      0 < quadProduct (p a) (p b) (p c) (p d) := by
  have product := (((turn_hasSign abc).mul (turn_hasSign abd)).mul
    (turn_hasSign acd)).mul (turn_hasSign bcd)
  have cancels (u v w z : Bool) :
      (((!u).xor (!v)).xor (!w)).xor (!z) = ((u.xor v).xor w).xor z := by
    cases u <;> cases v <;> cases w <;> cases z <;> decide
  rw [cancels] at product
  unfold Even quadProduct
  generalize (((turnSign (p a) (p b) (p c) ^^ turnSign (p a) (p b) (p d)) ^^
    turnSign (p a) (p c) (p d)) ^^ turnSign (p b) (p c) (p d)) = e at product ⊢
  cases e <;> simp [HasSign] at product ⊢
  · exact product
  · exact product.le

private theorem transfer_even {n : Nat} {p : Fin n → Point}
    (gp : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (new : AllEven (fun i j k => turnSign (p (π i)) (p (π j)) (p (π k))) S) :
    AllEven (fun i j k => turnSign (p i) (p j) (p k)) (S.map π.toEmbedding) := by
  intro a ha b hb c hc d hd ab bc cd
  have ac := ab.trans bc
  have bd := bc.trans cd
  have ad := ab.trans bd
  apply (even_iff_quad p a b c d (gp a b c ab.ne ac.ne bc.ne) (gp a b d ab.ne ad.ne bd.ne)
    (gp a c d ac.ne ad.ne cd.ne) (gp b c d bc.ne bd.ne cd.ne)).mpr
  let raw := [π.symm a,π.symm b,π.symm c,π.symm d]
  let ranked := raw.mergeSort (· ≤ ·)
  have perm : ranked.Perm raw := List.mergeSort_perm _ _
  have rawDistinct : raw.Nodup := by simp [raw,ab.ne,ac.ne,ad.ne,bc.ne,bd.ne,cd.ne]
  have sorted : ranked.SortedLT := List.sortedLE_mergeSort.sortedLT_of_nodup (perm.nodup_iff.mpr rawDistinct)
  have len : ranked.length = 4 := perm.length_eq
  obtain ⟨i,j,k,l,closed⟩ : ∃ i j k l, ranked = [i,j,k,l] := by
    rcases ranked with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨l, tail⟩⟩⟩⟩ <;> simp at len
    exact ⟨i,j,k,l,by simp [len]⟩
  have within (x : Fin n) (hx : x ∈ [i,j,k,l]) : x ∈ S := by
    have fromOld (u : Fin n) (hu : u ∈ S.map π.toEmbedding) : π.symm u ∈ S := by
      obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp hu
      change π v = u at eq
      rw [← eq,Equiv.symm_apply_apply]
      exact hv
    have belongs := perm.mem_iff.mp (closed.symm ▸ hx)
    simp only [raw,List.mem_cons,List.not_mem_nil,or_false] at belongs
    rcases belongs with rfl | rfl | rfl | rfl <;> exact fromOld _ (by assumption)
  rw [closed] at sorted perm
  have first := List.pairwise_cons.mp sorted.pairwise
  have second := List.pairwise_cons.mp first.2
  have third := List.pairwise_cons.mp second.2
  have ij : i < j := first.1 _ (by simp)
  have jk : j < k := second.1 _ (by simp)
  have kl : k < l := third.1 _ (by simp)
  have ik := ij.trans jk
  have jl := jk.trans kl
  have il := ij.trans jl
  have gp' {u v w : Fin n} (uv : u < v) (uw : u < w) (vw : v < w) :
      orient (p (π u)) (p (π v)) (p (π w)) ≠ 0 :=
    gp _ _ _ (fun h => uv.ne (π.injective h)) (fun h => uw.ne (π.injective h)) (fun h => vw.ne (π.injective h))
  have positive := (even_iff_quad (fun x => p (π x)) i j k l
    (gp' ij ik jk) (gp' ij il jl) (gp' ik il kl) (gp' jk jl kl)).mp
    (new i (within _ (by simp)) j (within _ (by simp)) k (within _ (by simp)) l (within _ (by simp)) ij jk kl)
  have product := quadProduct_of_perm (by simpa [raw] using perm.map (fun x => p (π x)))
  exact product ▸ positive

/-- Normalize every realized integer orientation table to a positive first vertex. -/
theorem normalize {n : Nat} (o : Table (n+1)) (realized : IntegerRealized o) :
    ∃ g : Table (n+1), ∃ π : Equiv.Perm (Fin (n+1)), Packet g ∧
      (∀ b c, 0 < b → b < c → g 0 b c = true) ∧
      ∀ S : Finset (Fin (n+1)), AllEven g S → AllEven o (S.map π.toEmbedding) := by
  classical
  obtain ⟨x,y,order,signs⟩ := realized
  let p (i : Fin (n+1)) : Point := (x i,y i)
  let D (a b c : Fin (n+1)) : ℤ := (x b-x a)*(y c-y a)-(y b-y a)*(x c-x a)
  have det (a b c : Fin (n+1)) : orient (p a) (p b) (p c) = (D a b c : ℝ) := by
    simp [p,D,orient]
  let input : Configuration (n+1) := ⟨p,fun a b ab => by
    change (x a : ℝ) < (x b : ℝ)
    exact_mod_cast order ab,
    fun a b c ab bc => by rw [det]; exact_mod_cast (signs a b c ab bc).1⟩
  have gp (a b c : Fin (n+1)) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      orient (p a) (p b) (p c) ≠ 0 := generalPosition_any input a b c ab bc ac
  let q (i : Fin (n+1)) : Point := shift (p 0) (p i)
  have root : q 0 = (0,0) := by apply Prod.ext <;> simp [q,shift]
  have pos (i : Fin (n+1)) (hi : 0 < i) : 0 < (q i).1 := by
    change 0 < (p i).1 - (p 0).1
    exact sub_pos.mpr (input.xOrder hi)
  have radial (i j : Fin n) (ij : i ≠ j) : orient (0,0) (q i.succ) (q j.succ) ≠ 0 := by
    rw [← root]
    change orient (shift (p 0) (p 0)) (shift (p 0) (p i.succ)) (shift (p 0) (p j.succ)) ≠ 0
    rw [shift_orient]
    exact gp 0 _ _ (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
      (fun h => ij (Fin.succ_inj.mp h))
  have gpTail (i j k : Fin n) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
      orient (q i.succ) (q j.succ) (q k.succ) ≠ 0 := by
    simp only [q,shift_orient]
    exact gp _ _ _ (fun h => ij (Fin.succ_inj.mp h)) (fun h => ik (Fin.succ_inj.mp h))
      (fun h => jk (Fin.succ_inj.mp h))
  obtain ⟨chart,e,coordinates⟩ := ordered_projective_chart (fun i => q i.succ)
    (fun i => pos _ (Fin.succ_pos i)) radial gpTail
  let π : Equiv.Perm (Fin (n+1)) :=
    (finSuccEquiv n).trans ((Equiv.optionCongr e).trans (finSuccEquiv n).symm)
  have zero : π 0 = 0 := by simp [π]
  have successor (i : Fin n) : π i.succ = (e i).succ := by simp [π]
  have qPos (i : Fin (n+1)) (hi : 0 < i) : 0 < (q (π i)).1 := by
    revert hi
    refine Fin.cases (by simp) (fun j _ => ?_) i
    rw [successor]
    exact pos _ (Fin.succ_pos _)
  have chartRank {i j : Fin (n+1)} (i0 : 0 < i) (ij : i < j) :
      (viewProject (q (π i))).1 < (viewProject (q (π j))).1 := by
    revert i0 ij
    refine Fin.cases (by simp) (fun a => ?_) i
    refine Fin.cases (by simp) (fun b _ order => ?_) j
    rw [successor,successor]
    change (project (q (e a).succ)).1 < (project (q (e b).succ)).1
    exact by simpa only [coordinates] using chart.xOrder (Fin.succ_lt_succ_iff.mp order)
  let g : Table (n+1) := fun a b c => turnSign (p (π a)) (p (π b)) (p (π c))
  have apex (b c : Fin (n+1)) (b0 : 0 < b) (bc : b < c) : g 0 b c = true := by
    apply turnSign_pos
    rw [zero,← shift_orient (p 0)]
    change 0 < orient (q 0) (q (π b)) (q (π c))
    rw [root,orient_rotate]
    exact root_turn_of_radial_order (qPos b b0) (qPos c (b0.trans bc)) (chartRank b0 bc)
  refine ⟨g,π,?_,apex,?_⟩
  · intro a b c d ab bc cd
    rcases (Fin.zero_le a).eq_or_lt with rfl | a0
    · exact Or.inl ⟨(apex b c ab bc).trans (apex b d ab (bc.trans cd)).symm,
        (apex b d ab (bc.trans cd)).trans (apex c d (ab.trans bc) cd).symm⟩
    have b0 := a0.trans ab
    have c0 := b0.trans bc
    have d0 := c0.trans cd
    let Q := fun i => viewProject (q (π i))
    have gAt {i j k : Fin (n+1)} (i0 : 0 < i) (j0 : 0 < j) (k0 : 0 < k) :
        turnSign (Q i) (Q j) (Q k) = g i j k := by
      rw [chart_sign_same (qPos _ i0) (qPos _ j0) (qPos _ k0)]
      simp only [q,g,turnSign,shift_orient]
    have general {i j k : Fin (n+1)} (i0 : 0 < i) (j0 : 0 < j) (k0 : 0 < k)
        (ij : i < j) (jk : j < k) : orient (Q i) (Q j) (Q k) ≠ 0 := by
      apply chart_general (qPos _ i0).ne' (qPos _ j0).ne' (qPos _ k0).ne'
      simp only [q,shift_orient]
      exact gp _ _ _ (fun h => ij.ne (π.injective h)) (fun h => (ij.trans jk).ne (π.injective h))
        (fun h => jk.ne (π.injective h))
    have coherentQ := ordered_turnSigns (Q a) (Q b) (Q c) (Q d)
      (chartRank a0 ab) (chartRank b0 bc) (chartRank c0 cd)
      (general a0 b0 c0 ab bc) (general a0 b0 d0 ab (bc.trans cd))
      (general a0 c0 d0 (ab.trans bc) cd) (general b0 c0 d0 bc cd)
    rw [gAt a0 b0 c0,gAt a0 b0 d0,gAt a0 c0 d0,gAt b0 c0 d0] at coherentQ
    simpa [coherent,or_assoc] using coherentQ
  · intro S even a ha b hb c hc d hd ab bc cd
    have original {i j k : Fin (n+1)} (ij : i < j) (jk : j < k) :
        o i j k = turnSign (p i) (p j) (p k) := by
      rw [(signs i j k ij jk).2]
      apply Bool.eq_iff_iff.mpr
      simp only [turnSign,decide_eq_true_eq,det]
      exact_mod_cast (Iff.rfl : 0 < D i j k ↔ 0 < D i j k)
    have transferred := transfer_even gp π S even a ha b hb c hc d hd ab bc cd
    simpa only [Even,original ab bc,original ab (bc.trans cd),original (ab.trans bc) cd,
      original bc cd] using transferred

/-- The exact geometric child statement of open-math-agents PR 9100. -/
def SiteH1 : Prop :=
  let C := Fin 17 → Fin 17 → Fin 17 → Bool
  let packet (o : C) : Prop := ∀ a b c d, a<b → b<c → c<d →
    (o a b c=o a b d ∧ o a b d=o a c d) ∨
    (o a b c=o a b d ∧ o a c d=o b c d) ∨
    (o a b d=o a c d ∧ o a c d=o b c d)
  let even (o : C) (a b c d : Fin 17) : Prop :=
    (((o a b c).xor (o a b d)).xor (o a c d)).xor (o b c d) = false
  let allEven (o : C) (T : Finset (Fin 17)) : Prop :=
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a<b → b<c → c<d → even o a b c d
  ∀ o : C,
    (∃ x y : Fin 17 → ℤ, StrictMono x ∧
      ∀ a b c, a<b → b<c →
        let D := (x b-x a)*(y c-y a)-(y b-y a)*(x c-x a)
        D≠0 ∧ o a b c=decide (0<D)) →
    ∃ g : C, ∃ π : Equiv.Perm (Fin 17), packet g ∧
      (∀ b c, 0<b → b<c → g 0 b c=true) ∧
      ∀ S : Finset (Fin 17), allEven g S → allEven o (S.map π.toEmbedding)

theorem left_to_solve_H1 : SiteH1 :=
  normalize (n := 16)

#print axioms left_to_solve_H1

end ES79.LeftToSolve
