import OMAStatements.S_mo_441379
import Mathlib

-- Credit: @Oceanswave

/-!
# Monochromatic Squares in Finite Colorings of `ℕ²`

Applying the multidimensional Van der Waerden / Gallai theorem
(`Combinatorics.exists_mono_homothetic_copy`) to the unit square
`{(0, 0), (1, 0), (0, 1), (1, 1)} ⊆ ℕ × ℕ` yields `d > 0` and `(x, y)` such that all four
corners `(x, y), (x + d, y), (x, y + d), (x + d, y + d)` receive the same color.
-/

theorem OMA.solution : type_of% @OMA.S_mo_441379.main := by
  intro r C
  let S : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1), (1, 1)}
  obtain ⟨d, hd, ⟨x, y⟩, c, h⟩ := Combinatorics.exists_mono_homothetic_copy S C
  have h00 : C (x, y) = c := by
    have heq : d • ((0 : ℕ), (0 : ℕ)) + (x, y) = (x, y) := by
      ext <;> (simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; omega)
    rw [← heq]
    exact h (0, 0) (by simp [S])
  have h10 : C (x + d, y) = c := by
    have heq : d • ((1 : ℕ), (0 : ℕ)) + (x, y) = (x + d, y) := by
      ext <;> (simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; omega)
    rw [← heq]
    exact h (1, 0) (by simp [S])
  have h01 : C (x, y + d) = c := by
    have heq : d • ((0 : ℕ), (1 : ℕ)) + (x, y) = (x, y + d) := by
      ext <;> (simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; omega)
    rw [← heq]
    exact h (0, 1) (by simp [S])
  have h11 : C (x + d, y + d) = c := by
    have heq : d • ((1 : ℕ), (1 : ℕ)) + (x, y) = (x + d, y + d) := by
      ext <;> (simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; omega)
    rw [← heq]
    exact h (1, 1) (by simp [S])
  exact ⟨x, y, d, hd, h00.trans h10.symm, h00.trans h01.symm, h00.trans h11.symm⟩
