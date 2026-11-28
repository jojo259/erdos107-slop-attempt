import Chains
import PathEncoding

namespace ES79

open ES8ActualRanks PathEncoding

theorem signed_of_chain {turn : Turn} {color : Bool} {points : List ℕ}
    (chain : Chain turn color points) : signedTurns turn color points := by
  induction points with
  | nil => simp [signedTurns,windows]
  | cons a points ih =>
    cases points with
    | nil => simp [signedTurns,windows]
    | cons b points =>
      cases points with
      | nil => simp [signedTurns,windows]
      | cons d points =>
        have split := Config.Cup.cons3.mp chain
        intro triple mem
        simp only [windows, List.mem_cons] at mem
        rcases mem with rfl | mem
        · exact split.2.1
        · exact ih split.2.2 triple mem

theorem chain_append_turn {turn : Turn} {color : Bool} {stem : List ℕ} {a b d : ℕ}
    (chain : Chain turn color (stem ++ [a,b])) (bd : b < d) (col : turn a b d = color) :
    Chain turn color (stem ++ [a,b,d]) :=
  Config.Cup.append_cons3.mpr ⟨chain, col, Config.Cup.pair.mpr bd⟩

theorem realize_path {turn : Turn} {color : Bool} {a i j len : ℕ}
    (path : Path turn color a i j len) :
    ∃ middle, let points := a :: middle ++ [i,j]
      Chain turn color points ∧ points.length = len ∧ ∀ b ∈ points, b ≤ j := by
  induction path with
  | @base i j ai ij col =>
    refine ⟨[], ?_, rfl, ?_⟩
    · change Chain turn color [a,i,j]
      exact Config.Cup.cons3.mpr ⟨ai,col,Config.Cup.pair.mpr ij⟩
    · intro b hb
      simp at hb
      omega
  | @step i j b len prev jb col ih =>
    obtain ⟨middle,chain,lengthEq,below⟩ := ih
    change Chain turn color ((a :: middle) ++ [i,j]) at chain
    refine ⟨middle ++ [i], ?_, ?_, ?_⟩
    · have ext := chain_append_turn chain jb col
      simpa [List.append_assoc] using ext
    · simp at lengthEq ⊢
      omega
    · intro p hp
      simp at hp
      have old : p = a ∨ p ∈ middle ∨ p = i ∨ p = j ∨ p = b := by tauto
      rcases old with h | h | h | h | h
      · exact (below p (by simp [h])).trans jb.le
      · exact (below p (by simp [h])).trans jb.le
      · exact (below p (by simp [h])).trans jb.le
      · exact (below p (by simp [h])).trans jb.le
      · omega

theorem chain_pull {turn : Turn} {color : Bool} (f : ℕ → ℕ) (points : List ℕ)
    (reflects : ∀ a ∈ points, ∀ b ∈ points, f a < f b → a < b)
    (chain : Chain turn color (points.map f)) :
    Chain (fun a b d => turn (f a) (f b) (f d)) color points := by
  induction points with
  | nil => exact Config.Cup.nil
  | cons a tail ih =>
    cases tail with
    | nil => exact Config.Cup.singleton a
    | cons b rest =>
      have reflectsTail : ∀ x ∈ b :: rest, ∀ y ∈ b :: rest, f x < f y → x < y := by
        intro x hx y hy h
        exact reflects x (by simp [hx]) y (by simp [hy]) h
      cases rest with
      | nil =>
        apply Config.Cup.pair.mpr
        exact reflects a (by simp) b (by simp) (Config.Cup.pair.mp chain)
      | cons d rest =>
        apply Config.Cup.cons3.mpr
        have h := Config.Cup.cons3.mp chain
        exact ⟨reflects a (by simp) b (by simp) h.1, h.2.1, ih reflectsTail h.2.2⟩

end ES79
