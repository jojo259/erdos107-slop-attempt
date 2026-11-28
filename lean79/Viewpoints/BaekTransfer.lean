import Viewpoints.Polygons
import ErdosTuzaValtr.Main.Main

/-! The real-plane consequence of the reflected four-cap theorem in
an order that satisfies the four-sign condition. -/
namespace ES79.Viewpoints

open ES8Geometry ES8PlanarChains

def HasPositiveFour (p : Nat → Point) (S : Finset Nat) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    a < b ∧ b < c ∧ c < d ∧
      0 < orient (p a) (p b) (p c) ∧ 0 < orient (p a) (p b) (p d) ∧
      0 < orient (p a) (p c) (p d) ∧ 0 < orient (p b) (p c) (p d)

private noncomputable def reverseSignConfig (p : Nat → Point) : Config Nat where
  Cup3 a b c := orientationSign p a b c = false
  DecidableCup3 := fun _ _ _ => inferInstance

private theorem sign_cap3 (p : Nat → Point) (a b c : Nat) :
    (reverseSignConfig p).Cap3 a b c ↔ orientationSign p a b c = true := by
  change ¬orientationSign p a b c = false ↔ orientationSign p a b c = true
  cases (orientationSign p a b c) <;> decide

private theorem all_signs_of_cap {p : Nat → Point} {S : Finset Nat} (realized : RealizedPackets p (↑S : Set Nat))
    {word : List Nat} (inside : word.In S) (cap : (reverseSignConfig p).Cap word) :
    OrderedTriples (fun a b c => orientationSign p a b c = true) word := by
  apply all_signs_of_chain realized true word inside cap.1.pairwise.sortedLT
  have relation : (reverseSignConfig p).Cap3 = fun a b c => orientationSign p a b c = true :=
    funext fun a => funext fun b => funext fun c => propext (sign_cap3 p a b c)
  rw [← relation]
  exact cap.2

private theorem four_of_leading_cap {p : Nat → Point} {S : Finset Nat} (realized : RealizedPackets p (↑S : Set Nat))
    {word : List Nat} (inside : word.In S) (cap : (reverseSignConfig p).Cap word) (len : 4 ≤ word.length) :
    HasPositiveFour p S := by
  let a := word[0]'(by omega)
  let b := word[1]'(by omega)
  let c := word[2]'(by omega)
  let d := word[3]'(by omega)
  have aMem : a ∈ word := List.getElem_mem _
  have bMem : b ∈ word := List.getElem_mem _
  have cMem : c ∈ word := List.getElem_mem _
  have dMem : d ∈ word := List.getElem_mem _
  have ab : a < b := cap.1.pairwise.rel_get_of_lt (by decide : 0 < 1)
  have bc : b < c := cap.1.pairwise.rel_get_of_lt (by decide : 1 < 2)
  have cd : c < d := cap.1.pairwise.rel_get_of_lt (by decide : 2 < 3)
  have all := all_signs_of_cap realized inside cap
  exact ⟨a,inside a aMem,b,inside b bMem,c,inside c cMem,d,inside d dMem,ab,bc,cd,
    orientationSign_true.mp (all a aMem b bMem c cMem ab bc),
    orientationSign_true.mp (all a aMem b bMem d dMem ab (bc.trans cd)),
    orientationSign_true.mp (all a aMem c cMem d dMem (ab.trans bc) cd),
    orientationSign_true.mp (all b bMem c cMem d dMem bc cd)⟩

/-- When the positive chain has at most three vertices, Baek's boundary
is a homogeneous negative chain with at most one extra vertex. -/
theorem baek_four_or_polygon (n : ℕ) (ng : 4 ≤ n) {p : Nat → Point} (S : Finset Nat)
    (size : Nat.choose (n-1) 2 + 2 ≤ S.card)
    (realized : RealizedPackets p (↑S : Set Nat)) (inj : Set.InjOn p (↑S : Set Nat)) :
    HasPositiveFour p S ∨ HasConvexPolygon n (p '' (↑S : Set Nat)) := by
  classical
  by_cases any : HasPositiveFour p S
  · exact Or.inl any
  right
  have choose_eq : n-3+2 = n-1 := by omega
  have total : n-3+3 = n := by omega
  rcases main (n-3) (reverseSignConfig p) S (by rwa [choose_eq]) with cap | gon
  · obtain ⟨word,⟨chain,len⟩,inside⟩ := cap
    exact False.elim (any (four_of_leading_cap realized inside chain (by rw [len])))
  rw [total] at gon
  obtain ⟨front,back,⟨⟨frontSize,frontCap,backSize,backCup,frontEq,backEq⟩,len⟩,frontIn,backIn⟩ := gon
  have small : front.length < 4 := lt_of_not_ge fun large => any (four_of_leading_cap realized frontIn frontCap large)
  let C := back.toFinset
  have inC (a : Nat) (ha : a ∈ C) : a ∈ (↑S : Set Nat) := backIn a (List.mem_toFinset.mp ha)
  have all := all_signs_of_chain realized false back backIn backCup.1.pairwise.sortedLT backCup.2
  have card : C.card = back.length := List.toFinset_card_of_nodup backCup.1.pairwise.nodup
  by_cases two : front.length = 2
  · have exactSize : C.card = n := by omega
    rw [← exactSize]
    apply polygon_of_homogeneous_chain realized inj C inC (by omega) false
    intro a ha b hb c hc ab bc
    exact all a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) c (List.mem_toFinset.mp hc) ab bc
  have three : front.length = 3 := by omega
  obtain ⟨s,w,t,rfl⟩ := List.length_eq_three.mp three
  have frontData := Config.Cap.cons3.mp frontCap
  have sw : s < w := frontData.1
  have wt : w < t := Config.Cap.pair.mp frontData.2.2
  have opposite : 0 < orient (p s) (p w) (p t) := orientationSign_true.mp ((sign_cap3 _ _ _ _).mp frontData.2.1)
  have start : back.head? = some s := by simpa using frontEq.symm
  have finish : back.getLast? = some t := by simpa using backEq.symm
  have hs : s ∈ C := List.mem_toFinset.mpr (List.mem_of_mem_head? (by rw [start]; simp))
  have ht : t ∈ C := List.mem_toFinset.mpr (List.mem_of_mem_getLast? (by rw [finish]; simp))
  have bounds (a : Nat) (ha : a ∈ C) : s ≤ a ∧ a ≤ t := by
    have nz : back ≠ [] := List.ne_nil_of_mem (List.mem_toFinset.mp ha)
    have front' : back.head nz = s := Option.some.inj ((List.head?_eq_some_head nz).symm.trans start)
    have last' : back.getLast nz = t := Option.some.inj ((List.getLast?_eq_some_getLast nz).symm.trans finish)
    have ordered : back.Pairwise (· ≤ ·) := backCup.1.pairwise.imp le_of_lt
    rw [← front',← last']
    exact ⟨ordered.rel_head (List.mem_toFinset.mp ha),ordered.rel_getLast (List.mem_toFinset.mp ha)⟩
  have hw : w ∈ (↑S : Set Nat) := frontIn w (by simp)
  have realChain (a : Nat) (ha : a ∈ C) (b : Nat) (hb : b ∈ C) (c : Nat) (hc : c ∈ C)
      (ab : a < b) (bc : b < c) : orient (p a) (p b) (p c) < 0 :=
    (orientationSign_false (realized.general a (inC a ha) b (inC b hb) c (inC c hc)
      (ne_of_lt ab) (ne_of_lt (ab.trans bc)) (ne_of_lt bc))).mp
      (all a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) c (List.mem_toFinset.mp hc) ab bc)
  have new : w ∉ C := fun mem => (not_lt_of_ge opposite.le) (realChain s hs w mem t ht sw wt)
  have exactSize : C.card+1 = n := by simp at len; omega
  rw [← exactSize]
  exact polygon_of_negative_boundary realized inj inC (by omega) hs ht hw sw wt new bounds realChain opposite

end ES79.Viewpoints
