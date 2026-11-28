import Alternating.LocalCensus
import Alternating.Determinants

/-! Interpreting the flags in the finite searches as real determinant signs. -/
namespace ES79.Alternating

open ES8Geometry

def HasSign (negative : Bool) (x : ℝ) : Prop := if negative then x < 0 else 0 < x

theorem HasSign.nonzero {negative : Bool} {x : ℝ} (h : HasSign negative x) : x ≠ 0 := by
  cases negative
  · exact ne_of_gt h
  · exact ne_of_lt h

theorem HasSign.neg {negative : Bool} {x : ℝ} (h : HasSign negative x) :
    HasSign (!negative) (-x) := by
  cases negative
  · exact neg_lt_zero.mpr h
  · exact neg_pos.mpr h

theorem HasSign.mul {u v : Bool} {x y : ℝ} (hx : HasSign u x) (hy : HasSign v y) :
    HasSign (u ^^ v) (x*y) := by
  cases u <;> cases v
  · exact mul_pos hx hy
  · exact mul_neg_of_pos_of_neg hx hy
  · exact mul_neg_of_neg_of_pos hx hy
  · exact mul_pos_of_neg_of_neg hx hy

theorem HasSign.same {u v : Bool} {x : ℝ} (hu : HasSign u x) (hv : HasSign v x) : u = v := by
  cases u <;> cases v <;> try rfl
  · exact False.elim ((not_lt_of_ge (show 0 < x from hu).le) hv)
  · exact False.elim ((not_lt_of_ge (show 0 < x from hv).le) hu)

def detOf (p : Nat → Point) : List Nat → ℝ
  | [a,b,c] => orient (p a) (p b) (p c)
  | _ => 0

private theorem sort_three {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) (p : List Nat)
    (perm : p.Perm [a,b,c]) : sortLabels p = [a,b,c] := by
  apply List.Perm.eq_of_sortedLE
  · exact List.sortedLE_mergeSort
  · exact (show ([a,b,c] : List Nat).Pairwise (· ≤ ·) from by
      simp [List.pairwise_cons, ab, bc, le_trans ab bc]).sortedLE
  · exact (List.mergeSort_perm _ _).trans perm

theorem det_sorted (p : Nat → Point) {a b c : Nat} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    orient (p a) (p b) (p c) =
      if inversionParity a b c then -detOf p (sortLabels [a,b,c])
      else detOf p (sortLabels [a,b,c]) := by
  rcases lt_or_gt_of_ne ab with ab | ba
  · rcases lt_or_gt_of_ne bc with bc | cb
    · have ac := lt_trans ab bc
      rw [sort_three ab.le bc.le _ (List.Perm.refl _)]
      simp [inversionParity, detOf, asymm ab, asymm bc, asymm ac]
    · rcases lt_or_gt_of_ne ac with ac | ca
      · have perm : [a,b,c].Perm [a,c,b] := .cons _ (.swap _ _ _)
        rw [sort_three ac.le cb.le _ perm]
        simpa [inversionParity, detOf, ab, cb, ac, asymm ab, asymm cb, asymm ac] using
          orient_swap_last (p a) (p c) (p b)
      · have perm : [a,b,c].Perm [c,a,b] :=
          (List.Perm.cons a (.swap c b [])).trans (.swap c a [b])
        rw [sort_three ca.le ab.le _ perm]
        simp [inversionParity, detOf, ca, cb, asymm ab]
        exact (orient_rotate (p c) (p a) (p b)).symm
  · rcases lt_or_gt_of_ne ac with ac | ca
    · have bc := lt_trans ba ac
      have perm : [a,b,c].Perm [b,a,c] := .swap _ _ _
      rw [sort_three ba.le ac.le _ perm]
      simpa [inversionParity, detOf, ba, ac, bc, asymm ba, asymm ac, asymm bc] using
        orient_swap_first (p b) (p a) (p c)
    · rcases lt_or_gt_of_ne bc with bc | cb
      · have perm : [a,b,c].Perm [b,c,a] :=
          (List.Perm.swap b a [c]).trans (.cons b (.swap c a []))
        rw [sort_three bc.le ca.le _ perm]
        simp [inversionParity, detOf, ca, ba, asymm bc]
        exact orient_rotate (p a) (p b) (p c)
      · have perm : [a,b,c].Perm [c,b,a] :=
          (List.Perm.swap b a [c]).trans
            ((List.Perm.cons b (.swap c a [])).trans (.swap c b [a]))
        rw [sort_three cb.le ba.le _ perm]
        simp [inversionParity, detOf, ba, ca, cb]
        unfold orient
        ring

end ES79.Alternating
