import OMAStatements.S_mo_106256
import Mathlib

-- Credit: @Oceanswave

/-!
Conjugation by `SL₂(ℂ)` preserves the determinant of a `2 × 2` complex matrix. Since `Matrix.det` is
continuous, the closure of the orbit of `!![0, 0; 1, 0]` lies inside the closed set `{N | N.det = 0}`
and therefore cannot contain `!![1, 0; 0, -1] ∈ sl2`, which has determinant `-1`. Similarly, `0` lies
in `ℂ • !![1, 0; 0, -1]` with determinant `0`, whereas every matrix in the orbit of `!![1, 0; 0, -1]`
has determinant `-1`.
-/

open OMA.S_mo_106256

private lemma det_eq_of_mem_orbit {M N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N ∈ orbit M) :
    N.det = M.det := by
  rcases hN with ⟨g, rfl⟩
  rw [Matrix.det_mul, Matrix.det_mul, g.det_coe, (g⁻¹).det_coe, one_mul, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_106256.main := by
  constructor
  · intro h
    have hsub : orbit !![(0 : ℂ), 0; 1, 0] ⊆ {N : Matrix (Fin 2) (Fin 2) ℂ | N.det = 0} := by
      intro N hN
      rw [Set.mem_ofPred_eq, det_eq_of_mem_orbit hN, Matrix.det_fin_two_of]
      norm_num
    have hclosed : IsClosed {N : Matrix (Fin 2) (Fin 2) ℂ | N.det = 0} :=
      isClosed_eq continuous_id.matrix_det continuous_const
    have hcl : closure (orbit !![(0 : ℂ), 0; 1, 0]) ⊆
        {N : Matrix (Fin 2) (Fin 2) ℂ | N.det = 0} :=
      closure_minimal hsub hclosed
    have hmem : !![(1 : ℂ), 0; 0, -1] ∈ sl2 := by
      rw [sl2, Set.mem_ofPred_eq, Matrix.trace_fin_two_of]
      norm_num
    rw [← h] at hmem
    have hdet : (!![(1 : ℂ), 0; 0, -1]).det = 0 := hcl hmem
    rw [Matrix.det_fin_two_of] at hdet
    norm_num at hdet
  · intro h
    have h0mem : (0 : Matrix (Fin 2) (Fin 2) ℂ) ∈
        {N | ∃ c : ℂ, N = c • !![(1 : ℂ), 0; 0, -1]} :=
      ⟨0, by simp⟩
    rw [← h] at h0mem
    have hdet : (0 : Matrix (Fin 2) (Fin 2) ℂ).det = (!![(1 : ℂ), 0; 0, -1]).det :=
      det_eq_of_mem_orbit h0mem
    rw [Matrix.det_zero, Matrix.det_fin_two_of] at hdet
    norm_num at hdet
