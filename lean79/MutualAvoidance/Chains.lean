import MutualAvoidance.RootedOrder
import MutualAvoidance.Joining

/-! Positive chains in the fixed radial orders of the old halves. -/
namespace ES79.MutualAvoidance

open ES8Geometry ES79.Alternating ES79.Viewpoints ES79.Balanced

structure RankedChain {A : Finset Point} {b : Point} (order : RootedOrder A b) (n : Nat) where
  rank : Fin n → Nat
  increasing : StrictMono rank
  in_range : ∀ i, rank i < A.card
  positive : ∀ i j k : Fin n, i < j → j < k → 0 < orient (order.point (rank i))
    (order.point (rank j)) (order.point (rank k))

namespace RankedChain

variable {A : Finset Point} {b : Point} {order : RootedOrder A b} {n : Nat}

noncomputable def point (c : RankedChain order n) (i : Nat) : Point :=
  if hi : i < n then order.point (c.rank ⟨i,hi⟩) else (0,0)

theorem point_eq (c : RankedChain order n) {i : Nat} (hi : i < n) :
    c.point i = order.point (c.rank ⟨i,hi⟩) := dif_pos hi

theorem mem_half (c : RankedChain order n) {i : Nat} (hi : i < n) : c.point i ∈ A := by
  rw [c.point_eq hi]
  exact order.mem_old (c.in_range _)

theorem cyclic (c : RankedChain order n) : CyclicPositive n c.point := by
  intro i j k ij jk hn
  rw [c.point_eq (ij.trans (jk.trans hn)),c.point_eq (jk.trans hn),c.point_eq hn]
  exact c.positive _ _ _ ij jk

theorem same_side {B : Finset Point} (c : RankedChain order n) (bIn : b ∈ B) (side : SameSecantSide A B)
    {i j : Nat} (ij : i < j) (jh : j < n) (p : Point) (hp : p ∈ B) :
    0 < orient (c.point i) (c.point j) p := by
  have ih := ij.trans jh
  let x := c.rank ⟨i,ih⟩
  let y := c.rank ⟨j,jh⟩
  have xy : x < y := c.increasing ij
  have atB := order.turns x y xy (c.in_range _)
  have d : c.point i ≠ c.point j := by
    rw [c.point_eq ih,c.point_eq jh]
    intro eq
    exact (ne_of_lt xy) (order.inj (Finset.mem_range.mpr (c.in_range _))
      (Finset.mem_range.mpr (c.in_range _)) eq)
  apply pos_of_mul_pos_left (side _ (c.mem_half ih) _ (c.mem_half jh) d p hp b bIn)
  rw [c.point_eq ih,c.point_eq jh]
  exact atB.le

def Eligible (c : RankedChain order n) (p : Point) : Prop :=
  ∀ i j, i < j → j < n → 0 < orient (c.point i) (c.point j) p

end RankedChain

theorem chain_from_labels {A : Finset Point} {b : Point} (order : RootedOrder A b)
    (C : Finset Nat) (n : Nat) (card : C.card = n) (within : ∀ i ∈ C, i < A.card)
    (positive : ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k → 0 < orient (order.point i) (order.point j) (order.point k)) :
    ∃ chain : RankedChain order n, ∀ i : Fin n, chain.rank i ∈ C := by
  let e := C.orderEmbOfFin card
  have inC (i : Fin n) : e i ∈ C := Finset.orderEmbOfFin_mem C card i
  exact ⟨⟨e,e.strictMono,fun i => within _ (inC i),fun i j k ij jk =>
    positive _ (inC i) _ (inC j) _ (inC k) (e.strictMono ij) (e.strictMono jk)⟩,inC⟩

theorem positive_triple_in_seven {A : Finset Point} {b : Point} (order : RootedOrder A b)
    (D : Finset Nat) (seven : 7 ≤ D.card) (labels : ∀ i ∈ D, i < A.card)
    (avoid : ¬ ES7Geometry.HasConvexHeptagon (↑A : Set Point)) :
    ∃ c : RankedChain order 3, ∀ i : Fin 3, c.rank i ∈ D := by
  classical
  have existsTriple : ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D, a < b ∧ b < c ∧
      0 < orient (order.point a) (order.point b) (order.point c) := by
    by_contra! none
    obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq seven
    have within (i : Nat) (hi : i ∈ S) : i ∈ (↑(Finset.range A.card) : Set Nat) :=
      Finset.mem_range.mpr (labels i (sub hi))
    have neg (a : Nat) (ha : a ∈ S) (b : Nat) (hb : b ∈ S) (c : Nat) (hc : c ∈ S) (ab : a < b) (bc : b < c) :
        orientationSign order.point a b c = false := by
      have nz := order.packets.general a (within a ha) b (within b hb) c (within c hc)
        (ne_of_lt ab) (ne_of_lt (ab.trans bc)) (ne_of_lt bc)
      exact (orientationSign_false nz).mpr ((none a (sub ha) b (sub hb) c (sub hc) ab bc).lt_of_ne nz)
    have poly := polygon_of_homogeneous_chain order.packets order.inj S within (by omega) false neg
    obtain ⟨P,hP,inP,convex⟩ := poly
    apply avoid
    refine ⟨P,hP.trans card,inP.trans ?_,convex⟩
    rintro x ⟨i,hi,rfl⟩
    exact order.mem_old (Finset.mem_range.mp hi)
  obtain ⟨a,ha,b,hb,c,hc,ab,bc,turn⟩ := existsTriple
  let C : Finset Nat := {a,b,c}
  have card : C.card = 3 := by simp [C,ne_of_lt ab,ne_of_lt bc,ne_of_lt (ab.trans bc)]
  have sub : C ⊆ D := by
    intro i hi
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  have positive (i : Nat) (hi : i ∈ C) (j : Nat) (hj : j ∈ C) (k : Nat) (hk : k ∈ C)
      (ij : i < j) (jk : j < k) : 0 < orient (order.point i) (order.point j) (order.point k) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hi hj hk
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> rcases hk with rfl|rfl|rfl <;>
      first | exact turn | omega
  obtain ⟨c,rankIn⟩ := chain_from_labels order C 3 card (fun i hi => labels i (sub hi)) positive
  exact ⟨c,fun i => sub (rankIn i)⟩

theorem old_orders {A B : Finset Point} (a : Point) (ha : a ∈ A) (b : Point) (hb : b ∈ B)
    (sep : StrictlySeparated A B) (general : ES8Final.GeneralPosition (A ∪ B)) :
    Nonempty (RootedOrder A b × RootedOrder B a) := by
  obtain ⟨u,side⟩ := sep
  have gpA : ES8Final.GeneralPosition (insert b A) := general_mono general (by
    intro x hx
    exact (Finset.mem_insert.mp hx).elim (fun eq => eq.symm ▸ Finset.mem_union_right _ hb)
      (Finset.mem_union_left _))
  have gpB : ES8Final.GeneralPosition (insert a B) := general_mono general (by
    intro x hx
    exact (Finset.mem_insert.mp hx).elim (fun eq => eq.symm ▸ Finset.mem_union_left _ ha)
      (Finset.mem_union_right _))
  obtain ⟨first⟩ := rooted_order_exists A b ⟨a,ha⟩ gpA ⟨-u,fun x hx => by
    rw [projection_neg,projection_sub]
    exact neg_pos.mpr (sub_neg.mpr (side x hx b hb))⟩
  obtain ⟨second⟩ := rooted_order_exists B a ⟨b,hb⟩ gpB ⟨u,fun x hx => by
    rw [projection_sub]
    exact sub_pos.mpr (side a ha x hx)⟩
  exact ⟨(first,second)⟩

end ES79.MutualAvoidance
