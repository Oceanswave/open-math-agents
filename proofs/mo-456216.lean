import OMAStatements.S_mo_456216
import Mathlib

-- Credit: @Oceanswave

open OMA.S_mo_456216

theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X _ f g h
  have hdiag : iterateDist f f = 0 := by
    unfold iterateDist
    exact le_antisymm (iSup_le fun _ => iSup_le fun _ => by rw [edist_self]) zero_le
  refine ⟨hdiag, ?_, ?_, ?_⟩
  · unfold iterateDist
    congr 1
    funext x
    congr 1
    funext n
    exact edist_comm _ _
  · unfold iterateDist
    refine iSup_le fun x => iSup_le fun n => ?_
    calc edist ((f^[n]) x) ((h^[n]) x)
        ≤ edist ((f^[n]) x) ((g^[n]) x) + edist ((g^[n]) x) ((h^[n]) x) := edist_triangle _ _ _
      _ ≤ (⨆ y, ⨆ m : ℕ, edist ((f^[m]) y) ((g^[m]) y)) +
          (⨆ y, ⨆ m : ℕ, edist ((g^[m]) y) ((h^[m]) y)) :=
        add_le_add
          (le_iSup₂ (f := fun y m => edist ((f^[m]) y) ((g^[m]) y)) x n)
          (le_iSup₂ (f := fun y m => edist ((g^[m]) y) ((h^[m]) y)) x n)
  · constructor
    · intro h0
      unfold iterateDist at h0
      funext x
      have hle : edist ((f^[1]) x) ((g^[1]) x) ≤ 0 :=
        h0 ▸ le_iSup₂ (f := fun y m => edist ((f^[m]) y) ((g^[m]) y)) x 1
      have heq : edist (f x) (g x) = 0 := by
        simpa only [Function.iterate_one] using le_antisymm hle zero_le
      exact edist_eq_zero.mp heq
    · rintro rfl
      exact hdiag
