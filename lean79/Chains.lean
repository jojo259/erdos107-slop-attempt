import ES8ActualRanks

namespace ES79

open ES8ActualRanks

abbrev Chain (turn : ℕ → ℕ → ℕ → Bool) (color : Bool) (points : List ℕ) : Prop :=
  (colorConfig turn color).Cup points

theorem chain_of_triples {turn : ℕ → ℕ → ℕ → Bool} {color : Bool} (points : List ℕ)
    (ordered : points.Pairwise (· < ·))
    (turns : ∀ a ∈ points, ∀ b ∈ points, ∀ d ∈ points, a < b → b < d →
      turn a b d = color) : Chain turn color points := by
  induction points with
  | nil => exact Config.Cup.nil
  | cons a tail ih =>
    have order := List.pairwise_cons.mp ordered
    have subchain := ih order.2 (fun x hx y hy z hz =>
      turns x (by simp [hx]) y (by simp [hy]) z (by simp [hz]))
    cases tail with
    | nil => exact Config.Cup.singleton a
    | cons b rest =>
      have ab := order.1 b (by simp)
      cases rest with
      | nil => exact Config.Cup.pair.mpr ab
      | cons d rest =>
        apply Config.Cup.cons3.mpr
        exact ⟨ab, turns a (by simp) b (by simp) d (by simp) ab
          ((List.pairwise_cons.mp order.2).1 d (by simp)), subchain⟩

def ChainOn (turn : ℕ → ℕ → ℕ → Bool) (color : Bool) (size : ℕ) (vertices : Finset ℕ) : Prop :=
  ∃ points : List ℕ, Chain turn color points ∧ points.length = size ∧ points.In vertices

theorem chainOn_mono {turn : ℕ → ℕ → ℕ → Bool} {color size} {source target : Finset ℕ}
    (h : source ⊆ target) : ChainOn turn color size source → ChainOn turn color size target := by
  rintro ⟨points, chain, len, inside⟩
  exact ⟨points, chain, len, fun p hp => h (inside p hp)⟩

theorem chainOn_cup {turn : ℕ → ℕ → ℕ → Bool} {size vertices} :
    ChainOn turn true size vertices ↔ (colorConfig turn true).HasNCup size vertices := by
  constructor
  · rintro ⟨points, chain, len, inside⟩
    exact ⟨points, ⟨chain, len⟩, inside⟩
  · rintro ⟨points, ⟨chain, len⟩, inside⟩
    exact ⟨points, chain, len, inside⟩

theorem chainOn_cap {turn : ℕ → ℕ → ℕ → Bool} {size vertices} :
    ChainOn turn false size vertices ↔ (colorConfig turn true).HasNCap size vertices := by
  constructor
  · rintro ⟨points, chain, len, inside⟩
    exact ⟨points, ⟨(false_cup_iff_cap _ _).mp chain, len⟩, inside⟩
  · rintro ⟨points, ⟨chain, len⟩, inside⟩
    exact ⟨points, (false_cup_iff_cap _ _).mpr chain, len, inside⟩

theorem list_five (points : List ℕ) (len : points.length = 5) :
    ∃ a b d e f, points = [a, b, d, e, f] := by
  obtain ⟨a, points, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < points.length)
  simp only [List.length_cons] at len
  obtain ⟨b, points, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < points.length)
  simp only [List.length_cons] at len
  obtain ⟨d, points, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < points.length)
  simp only [List.length_cons] at len
  obtain ⟨e, points, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < points.length)
  simp only [List.length_cons] at len
  obtain ⟨f, points, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < points.length)
  simp only [List.length_cons] at len
  have empty : points = [] := List.length_eq_zero_iff.mp (by omega)
  subst points
  exact ⟨a, b, d, e, f, rfl⟩

end ES79
