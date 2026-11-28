import Alternating.Signs
import Alternating.Choices
import ES7Geometry

/-! Interpreting the finite witnesses for containment and for a convex heptagon. -/
namespace ES79.Alternating

open ES8Geometry

def MatchesSigns (p : Nat → Point) (m : Nat) (middle : List Nat → Nat) : Prop :=
  ∀ a b c, a < b → b < c → c < 3*m →
    HasSign (negativeTurn m middle [a,b,c]) (orient (p a) (p b) (p c))

theorem positive_turn_sound {p : Nat → Point} {m : Nat} {middle : List Nat → Nat}
    (model : MatchesSigns p m middle) {a b c : Nat} (ha : a < 3*m) (hb : b < 3*m) (hc : c < 3*m)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (positive : positiveTurn m middle a b c = true) :
    0 < orient (p a) (p b) (p c) := by
  let raw := [a,b,c]
  let sorted := sortLabels raw
  have perm : sorted.Perm raw := List.mergeSort_perm _ _
  have size : sorted.length = 3 := perm.length_eq
  have within : ∀ x ∈ sorted, x < 3*m := by
    intro x hx
    have which := perm.mem_iff.mp hx
    simp only [raw, List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl <;> assumption
  have distinct : raw.Nodup := by simp [raw,ab,ac,bc]
  have nondecreasing : sorted.SortedLE := List.sortedLE_mergeSort
  have sortedOrder := (nondecreasing.sortedLT_of_nodup (perm.nodup_iff.mpr distinct)).pairwise
  obtain ⟨i,j,k, description⟩ := List.length_eq_three.mp size
  rw [description] at within sortedOrder
  simp [List.pairwise_cons] at sortedOrder
  have basic : HasSign (negativeTurn m middle sorted) (detOf p sorted) := by
    rw [description]
    exact model i j k sortedOrder.1.1 sortedOrder.2 (within k (by simp))
  have route := det_sorted p ab ac bc
  change orient (p a) (p b) (p c) =
    (if inversionParity a b c then -detOf p sorted else detOf p sorted) at route
  change (!(negativeTurn m middle sorted ^^ inversionParity a b c)) = true at positive
  have flag : (negativeTurn m middle sorted ^^ inversionParity a b c) = false := by simpa using positive
  rw [route]
  cases s : negativeTurn m middle sorted <;> cases r : inversionParity a b c <;>
    simp [s, r] at flag
  · simpa [s, r, HasSign] using basic
  · change 0 < -detOf p sorted
    exact neg_pos.mpr (by simpa [s, HasSign] using basic)

def interiorTriangle (middle row : Fin 3) : Nat × Nat × Nat :=
  (![![(1,2,8),(1,2,4),(1,5,7)],
     ![(0,2,3),(0,3,5),(0,6,8)],
     ![(0,1,3),(0,4,6),(0,1,7)]] : Fin 3 → Fin 3 → Nat × Nat × Nat) middle row

private theorem interior_triangles_checked : ∀ middle row : Fin 3,
    let x := middle.val + 3*row.val
    let (a,b,c) := interiorTriangle middle row
    a < b ∧ b < c ∧ c < 9 ∧
    a % 3 ≠ middle.val ∧ b % 3 ≠ middle.val ∧ c % 3 ≠ middle.val ∧
    positiveTurn 3 (fun _ => middle.val) a b c = true ∧
    positiveTurn 3 (fun _ => middle.val) a b x = true ∧
    positiveTurn 3 (fun _ => middle.val) b c x = true ∧
    positiveTurn 3 (fun _ => middle.val) c a x = true := by native_decide

theorem designated_in_triangle {p : Nat → Point} {middle : Fin 3}
    (signs : MatchesSigns p 3 (fun _ => middle.val)) (row : Fin 3) :
    ∃ a b c, a < 9 ∧ b < 9 ∧ c < 9 ∧
      a % 3 ≠ middle.val ∧ b % 3 ≠ middle.val ∧ c % 3 ≠ middle.val ∧
      p (middle.val + 3*row.val) ∈ convexHull ℝ ({p a, p b, p c} : Set Point) := by
  let x := middle.val + 3*row.val
  have bounds : x < 9 ∧ x % 3 = middle.val := by
    have hm := middle.isLt
    have hr := row.isLt
    dsimp [x]
    omega
  have checked := interior_triangles_checked middle row
  generalize fixed : interiorTriangle middle row = triple at checked
  rcases triple with ⟨a,b,c⟩
  obtain ⟨ab,bc,hc,ma,mb,mc,ccw,abx,bcx,cax⟩ := checked
  have ha : a < 9 := by omega
  have hb : b < 9 := by omega
  have ax : a ≠ x := by rintro rfl; exact ma bounds.2
  have bx : b ≠ x := by rintro rfl; exact mb bounds.2
  have cx : c ≠ x := by rintro rfl; exact mc bounds.2
  let positive := @positive_turn_sound p 3 (fun _ => middle.val) signs
  refine ⟨a,b,c,ha,hb,hc,ma,mb,mc,mem_triangle_of_edge_signs _ _ _ _ ?_ ?_ ?_ ?_⟩
  · exact positive ha hb hc (ne_of_lt ab) (ne_of_lt (lt_trans ab bc)) (ne_of_lt bc) ccw
  · exact (positive ha hb bounds.1 (ne_of_lt ab) ax bx abx).le
  · exact (positive hb hc bounds.1 (ne_of_lt bc) bx cx bcx).le
  · exact (positive hc ha bounds.1 (ne_of_gt (lt_trans ab bc)) cx ax cax).le

theorem heptagon_of_verified_order {p : Nat → Point} {tail : List Nat}
    (signs : MatchesSigns p 9 (medianIn (0 :: tail)))
    (perm : tail.Perm (List.range' 1 8)) (compatible : fourCompatible (0 :: tail) = true) :
    ES7Geometry.HasConvexHeptagon (p '' {i | i < 27}) := by
  obtain ⟨vertices, _, verified⟩ := witness_of_order perm compatible
  have bundle : vertices.length = 7 ∧ vertices.dedup = vertices ∧
      (∀ i ∈ vertices, i < 27) ∧ cyclicWord 9 (medianIn (0 :: tail)) vertices = true := by
    simpa [validWitness, Bool.and_eq_true, and_assoc, List.all_eq_true] using verified
  obtain ⟨size, unique, inside, cyclic⟩ := bundle
  have noRepeat : vertices.Nodup := List.dedup_eq_self.mp unique
  have member {i : Nat} (bound : i < vertices.length) : vertices[i]?.getD 0 ∈ vertices := by
    rw [List.getElem?_eq_getElem bound]
    exact List.getElem_mem _
  let q (i : Nat) := p (vertices[i]?.getD 0)
  refine ES7Geometry.heptagon_of_cyclic q ?_ _ ?_
  · intro i j k ij jk hk
    have hi : i < vertices.length := by omega
    have hj : j < vertices.length := by omega
    have hk' : k < vertices.length := by omega
    have triple := triple_of_positions vertices ij jk hk'
    have turn := List.all_eq_true.mp cyclic _ triple
    have distinct {a b : Nat} (ha : a < vertices.length) (hb : b < vertices.length) (lt : a < b) :
        vertices[a]?.getD 0 ≠ vertices[b]?.getD 0 := by
      rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
      exact fun eq => (ne_of_lt lt) (noRepeat.getElem_inj_iff.mp eq)
    exact positive_turn_sound signs (inside _ (member hi)) (inside _ (member hj)) (inside _ (member hk'))
      (distinct hi hj ij) (distinct hi hk' (lt_trans ij jk)) (distinct hj hk' jk) turn
  · intro i hi
    have bound : i < vertices.length := by omega
    exact ⟨vertices[i]?.getD 0, inside _ (member bound), rfl⟩

end ES79.Alternating
