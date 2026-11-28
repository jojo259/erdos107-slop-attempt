import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SDiff

/-! The right-to-left greedy scan, stated for a family of nonempty sets. -/

namespace ES79

structure GreedySelection (edge : Finset ℕ → Prop) (ambient selected : Finset ℕ) : Prop where
  subset : selected ⊆ ambient
  avoids : ∀ {vertices}, vertices ⊆ ambient \ selected → ¬edge vertices
  witnesses : ∀ a ∈ selected, ∃ vertices, edge vertices ∧ a ∈ vertices ∧
    vertices.erase a ⊆ ambient \ selected ∧ ∀ b ∈ vertices.erase a, a < b

theorem exists_greedySelection (edge : Finset ℕ → Prop) (nonempty : ¬edge ∅)
    (ambient : Finset ℕ) : ∃ selected, GreedySelection edge ambient selected := by
  classical
  induction ambient using Finset.induction_on_min with
  | empty =>
    refine ⟨∅, Finset.Subset.rfl, ?_, by simp⟩
    intro vertices inside
    have : vertices = ∅ := by simpa using inside
    simpa [this] using nonempty
  | insert a rest first ih =>
    obtain ⟨selected, selection⟩ := ih
    have aOutside : a ∉ rest := fun ha => (lt_irrefl a) (first a ha)
    have aUnselected : a ∉ selected := fun ha => aOutside (selection.subset ha)
    by_cases found : ∃ vertices, vertices ⊆ insert a rest \ selected ∧ edge vertices
    · obtain ⟨vertices, inside, isEdge⟩ := found
      have aIn : a ∈ vertices := by
        by_contra absent
        apply selection.avoids _ isEdge
        intro b hb
        obtain ⟨inRest, outside⟩ := Finset.mem_sdiff.mp (inside hb)
        exact Finset.mem_sdiff.mpr
          ⟨(Finset.mem_insert.mp inRest).resolve_left (fun e => absent (e ▸ hb)), outside⟩
      have remaining : insert a rest \ insert a selected = rest \ selected := by
        ext b
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases h : b = a
        · subst b
          simp [aOutside]
        · simp [h]
      refine ⟨insert a selected, ?_, ?_, ?_⟩
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (selection.subset hb)
      · rw [remaining]
        exact selection.avoids
      · intro b hb
        rw [remaining]
        rcases Finset.mem_insert.mp hb with rfl | hb
        · refine ⟨vertices, isEdge, aIn, ?_, ?_⟩
          · intro b hb
            obtain ⟨ba, bv⟩ := Finset.mem_erase.mp hb
            obtain ⟨inRest, outside⟩ := Finset.mem_sdiff.mp (inside bv)
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_insert.mp inRest).resolve_left ba, outside⟩
          · intro b hb
            obtain ⟨ba, bv⟩ := Finset.mem_erase.mp hb
            exact first b ((Finset.mem_insert.mp (Finset.mem_sdiff.mp (inside bv)).1).resolve_left ba)
        · exact selection.witnesses b hb
    · refine ⟨selected, ?_, ?_, ?_⟩
      · intro b hb
        exact Finset.mem_insert_of_mem (selection.subset hb)
      · exact fun inside isEdge => found ⟨_, inside, isEdge⟩
      · intro b hb
        obtain ⟨vertices, isEdge, mem, inside, order⟩ := selection.witnesses b hb
        refine ⟨vertices, isEdge, mem, ?_, order⟩
        intro v hv
        obtain ⟨memRest, outside⟩ := Finset.mem_sdiff.mp (inside hv)
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem memRest, outside⟩

end ES79
