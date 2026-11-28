import Viewpoints.Packets
import Alternating.EvenSeven
import Alternating.Signs
import ES8CoordinateMaps

/-! Convex polygons obtained from the signs in an auxiliary order. -/
namespace ES79.Viewpoints

open ES8Geometry ES8Projective ES8CoordinateMaps ES8BoundaryGeometry
open ES79.Alternating ES79.Hexagons

def HasConvexPolygon (n : ℕ) (S : Set Point) : Prop :=
  ∃ T : Finset Point, T.card = n ∧ (↑T : Set Point) ⊆ S ∧ ConvexPosition (↑T : Set Point)

theorem polygon_of_ordered_quads {p : Nat → Point} {S : Set Nat}
    (realized : RealizedPackets p S) (inj : Set.InjOn p S) (C : Finset Nat)
    (within : ∀ a ∈ C, a ∈ S) (size : 4 ≤ C.card)
    (quads : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C, a < b → b < c → c < d →
      0 < quadProduct (p a) (p b) (p c) (p d)) : HasConvexPolygon C.card (p '' S) := by
  obtain ⟨P,hP,inside,convex⟩ := convex_image_of_positive_increasing_quads p C.sort C.sortedLT_sort
    (by simpa using size)
    (by simpa only [Finset.mem_sort] using fun a ha b hb => inj (within a ha) (within b hb))
    (by simpa only [Finset.mem_sort] using fun a ha b hb c hc => realized.general a (within a ha) b (within b hb) c (within c hc))
    (by simpa only [Finset.mem_sort] using quads)
  exact ⟨P,by simpa using hP,inside.trans (Set.image_mono (fun a ha => within a ((Finset.mem_sort _).mp ha))),convex⟩

theorem polygon_of_homogeneous_chain {p : Nat → Point} {S : Set Nat}
    (realized : RealizedPackets p S) (inj : Set.InjOn p S) (C : Finset Nat)
    (within : ∀ a ∈ C, a ∈ S) (size : 4 ≤ C.card) (sign : Bool)
    (chain : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c →
      orientationSign p a b c = sign) : HasConvexPolygon C.card (p '' S) := by
  apply polygon_of_ordered_quads realized inj C within size
  intro a ha b hb c hc d hd ab bc cd
  have det {i j k : Nat} (hi : i ∈ C) (hj : j ∈ C) (hk : k ∈ C) (ij : i < j) (jk : j < k) :
      HasSign (!sign) (orient (p i) (p j) (p k)) := by
    have h := chain i hi j hj k hk ij jk
    cases sign
    · exact (orientationSign_false (realized.general i (within i hi) j (within j hj) k (within k hk)
        (ne_of_lt ij) (ne_of_lt (ij.trans jk)) (ne_of_lt jk))).mp h
    · exact orientationSign_true.mp h
  have positive := (((det ha hb hc ab bc).mul (det ha hb hd ab (bc.trans cd))).mul
    (det ha hc hd (ab.trans bc) cd)).mul (det hb hc hd bc cd)
  cases sign <;> exact positive

theorem ordered_quads_of_chain_with_root {p : Nat → Point} {C : Finset Nat} {w : Nat}
    (chain : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → 0 < orient (p a) (p b) (p c))
    (pairs : ∀ a ∈ C, ∀ b ∈ C, a < b → 0 < orient (p a) (p b) (p w)) :
    ∀ a ∈ insert w C, ∀ b ∈ insert w C, ∀ c ∈ insert w C, ∀ d ∈ insert w C,
      a < b → b < c → c < d → 0 < quadProduct (p a) (p b) (p c) (p d) := by
  have last {a b c : Nat} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
      (ab : a < b) (bc : b < c) : 0 < quadProduct (p a) (p b) (p c) (p w) :=
    mul_pos (mul_pos (mul_pos (chain a ha b hb c hc ab bc) (pairs a ha b hb ab))
      (pairs a ha c hc (ab.trans bc))) (pairs b hb c hc bc)
  intro a ha b hb c hc d hd ab bc cd
  rcases Finset.mem_insert.mp ha with rfl | inA
  · rw [quad_swap_first (p b),quad_swap_middle (p b) (p c),quad_swap_last (p b) (p c) (p d)]
    exact last ((Finset.mem_insert.mp hb).resolve_left (ne_of_gt ab))
      ((Finset.mem_insert.mp hc).resolve_left (ne_of_gt (ab.trans bc)))
      ((Finset.mem_insert.mp hd).resolve_left (ne_of_gt (ab.trans (bc.trans cd)))) bc cd
  rcases Finset.mem_insert.mp hb with rfl | inB
  · rw [quad_swap_middle (p a) (p c),quad_swap_last (p a) (p c) (p d)]
    exact last inA ((Finset.mem_insert.mp hc).resolve_left (ne_of_gt bc))
      ((Finset.mem_insert.mp hd).resolve_left (ne_of_gt (bc.trans cd))) (ab.trans bc) cd
  rcases Finset.mem_insert.mp hc with rfl | inC
  · rw [quad_swap_last (p a) (p b) (p d)]
    exact last inA inB ((Finset.mem_insert.mp hd).resolve_left (ne_of_gt cd)) ab (bc.trans cd)
  rcases Finset.mem_insert.mp hd with rfl | inD
  · exact last inA inB inC ab bc
  exact mul_pos (mul_pos (mul_pos (chain a inA b inB c inC ab bc)
    (chain a inA b inB d inD ab (bc.trans cd))) (chain a inA c inC d inD (ab.trans bc) cd))
    (chain b inB c inC d inD bc cd)

theorem polygon_of_chain_with_positive_turns {p : Nat → Point} {S : Set Nat}
    (realized : RealizedPackets p S) (inj : Set.InjOn p S) {C : Finset Nat}
    (within : ∀ a ∈ C, a ∈ S) (size : 3 ≤ C.card) {w : Nat} (hw : w ∈ S) (new : w ∉ C)
    (chain : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → 0 < orient (p a) (p b) (p c))
    (pairs : ∀ a ∈ C, ∀ b ∈ C, a < b → 0 < orient (p a) (p b) (p w)) :
    HasConvexPolygon (C.card+1) (p '' S) := by
  have card := Finset.card_insert_of_notMem new
  rw [← card]
  exact polygon_of_ordered_quads realized inj (insert w C)
    (fun a ha => (Finset.mem_insert.mp ha).elim (fun eq => eq.symm ▸ hw) (within a)) (by omega)
    (ordered_quads_of_chain_with_root chain pairs)

theorem polygon_of_positive_boundary {p : Nat → Point} {S : Set Nat}
    (realized : RealizedPackets p S) (inj : Set.InjOn p S) {C : Finset Nat}
    (within : ∀ a ∈ C, a ∈ S) (size : 3 ≤ C.card)
    {s t w : Nat} (hs : s ∈ C) (ht : t ∈ C) (hw : w ∈ S)
    (sw : s < w) (wt : w < t) (new : w ∉ C)
    (bounds : ∀ a ∈ C, s ≤ a ∧ a ≤ t)
    (chain : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → 0 < orient (p a) (p b) (p c))
    (opposite : orient (p s) (p w) (p t) < 0) : HasConvexPolygon (C.card+1) (p '' S) :=
  polygon_of_chain_with_positive_turns realized inj within size hw new chain
    (turns_to_opposite_vertex realized within hs ht hw sw wt new bounds chain opposite)

private theorem reflect_injective : Function.Injective reflect :=
  Function.LeftInverse.injective reflect_reflect

private theorem sign_reflected {p : Nat → Point} {a b c : Nat}
    (nonzero : orient (p a) (p b) (p c) ≠ 0) :
    orientationSign (reflect ∘ p) a b c = !orientationSign p a b c := by
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · rw [(orientationSign_false nonzero).mpr negative]
    apply orientationSign_true.mpr
    simpa using neg_pos.mpr negative
  · rw [orientationSign_true.mpr positive]
    apply (orientationSign_false (by simp [nonzero])).mpr
    simpa using neg_lt_zero.mpr positive

private theorem coherent_not {a b c d : Bool} (h : coherent a b c d = true) :
    coherent (!a) (!b) (!c) (!d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [coherent]

private theorem packets_reflected {p : Nat → Point} {S : Set Nat} (h : RealizedPackets p S) :
    RealizedPackets (reflect ∘ p) S := by
  constructor
  · intro a ha b hb c hc ab ac bc
    simpa using h.general a ha b hb c hc ab ac bc
  · intro a ha b hb c hc d hd ab bc cd
    rw [sign_reflected (h.general a ha b hb c hc (ne_of_lt ab) (ne_of_lt (ab.trans bc)) (ne_of_lt bc)),
      sign_reflected (h.general a ha b hb d hd (ne_of_lt ab) (ne_of_lt (ab.trans (bc.trans cd))) (ne_of_lt (bc.trans cd))),
      sign_reflected (h.general a ha c hc d hd (ne_of_lt (ab.trans bc)) (ne_of_lt (ab.trans (bc.trans cd))) (ne_of_lt cd)),
      sign_reflected (h.general b hb c hc d hd (ne_of_lt bc) (ne_of_lt (bc.trans cd)) (ne_of_lt cd))]
    exact coherent_not (h.packet a ha b hb c hc d hd ab bc cd)

private theorem polygon_of_reflection {S : Set Point} {n : Nat}
    (found : HasConvexPolygon n (reflect '' S)) : HasConvexPolygon n S := by
  classical
  obtain ⟨P,size,within,convex⟩ := found
  let Q := P.image reflect
  have double : reflect '' (↑Q : Set Point) = ↑P := by
    rw [Finset.coe_image,Set.image_image]
    simp
  refine ⟨Q,(Finset.card_image_of_injective _ reflect_injective).trans size,?_,?_⟩
  · intro q hq
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨p,hp,rfl⟩ := within hv
    simpa using hp
  · apply convex_pullback reflect (↑Q : Set Point) reflect_injective.injOn
    · apply affine_mapsHull
      intro a b u v _
      ext
      · simp [reflect,Prod.smul_fst,Prod.fst_add]
      · simp [reflect,Prod.smul_snd,Prod.snd_add]
        ring
    · rwa [double]

theorem polygon_of_negative_boundary {p : Nat → Point} {S : Set Nat}
    (realized : RealizedPackets p S) (inj : Set.InjOn p S) {C : Finset Nat}
    (within : ∀ a ∈ C, a ∈ S) (size : 3 ≤ C.card)
    {s t w : Nat} (hs : s ∈ C) (ht : t ∈ C) (hw : w ∈ S)
    (sw : s < w) (wt : w < t) (new : w ∉ C)
    (bounds : ∀ a ∈ C, s ≤ a ∧ a ≤ t)
    (chain : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → orient (p a) (p b) (p c) < 0)
    (opposite : 0 < orient (p s) (p w) (p t)) : HasConvexPolygon (C.card+1) (p '' S) := by
  apply polygon_of_reflection
  rw [← Set.image_comp]
  exact polygon_of_positive_boundary (packets_reflected realized) (fun _ ha _ hb eq => inj ha hb (reflect_injective eq))
    within size hs ht hw sw wt new bounds
    (fun a ha b hb c hc ab bc => by simpa using neg_pos.mpr (chain a ha b hb c hc ab bc))
    (by simpa using neg_lt_zero.mpr opposite)

end ES79.Viewpoints
