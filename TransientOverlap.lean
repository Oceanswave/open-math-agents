import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Tactic

namespace MinkowskiSeparation.ContactLanguage
open Finset

variable {W : Type*} [DecidableEq W]

/-- One round deletes the vertices with no remaining incoming edge. -/
def trim (edge : W → W → Bool) (allowed : Finset W) : Finset W :=
  allowed.filter fun v => ∃ u ∈ allowed, edge u v = true

def trimmed (edge : W → W → Bool) (allowed : Finset W) : ℕ → Finset W
  | 0 => allowed
  | h+1 => trim edge (trimmed edge allowed h)

theorem late_mem_trimmed {edge : W → W → Bool} {allowed : Finset W}
    {s : ℕ → W} (mem : ∀ j, s j ∈ allowed) (step : ∀ j, edge (s j) (s (j+1)) = true)
    (h j : ℕ) : s (j+h) ∈ trimmed edge allowed h := by
  induction h generalizing j with
  | zero => simpa [trimmed] using mem j
  | succ h ih =>
    simp only [trimmed,trim,mem_filter]
    constructor
    · rw [show j + (h+1) = (j+1)+h by omega]
      exact ih (j+1)
    · exact ⟨s (j+h),ih j,by simpa [Nat.add_assoc] using step (j+h)⟩

theorem cover_after (s : ℕ → W) (allowed : Finset W) (h : ℕ)
    (late : ∀ j, s (j+h) ∈ allowed) :
    ∃ A : Finset W, (∀ i, s i ∈ A) ∧ A.card ≤ h+allowed.card := by
  let first := (Finset.range h).image s
  refine ⟨first ∪ allowed, ?_, ?_⟩
  · intro i
    by_cases hi : i < h
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
    · apply mem_union_right
      simpa [Nat.sub_add_cancel (Nat.le_of_not_gt hi)] using late (i-h)
  · exact (Finset.card_union_le first allowed).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) _)

theorem trimmed_cover {edge : W → W → Bool} {allowed : Finset W}
    {s : ℕ → W} (mem : ∀ j, s j ∈ allowed) (step : ∀ j, edge (s j) (s (j+1)) = true)
    (h : ℕ) : ∃ A : Finset W, (∀ i, s i ∈ A) ∧ A.card ≤ h+(trimmed edge allowed h).card :=
  cover_after s _ h (fun j => late_mem_trimmed mem step h j)

#print axioms late_mem_trimmed
#print axioms cover_after
#print axioms trimmed_cover
end MinkowskiSeparation.ContactLanguage

