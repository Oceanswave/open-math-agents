-- Credit: @Oceanswave
import OMAStatements.S_mo_129351
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_129351.main := by
  intro H _ _ _ v hv n
  let u : Fin (n + 1) → H := fun i => v i.val
  let a : Fin (n + 1) → (H →L[ℂ] H) :=
    fun i => (innerSL ℂ (v 0)).smulRight (u i)
  let b : Fin (n + 1) → (H →L[ℂ] H) :=
    fun i => (innerSL ℂ (u i)).smulRight (v 0)
  have hv0 : ‖v 0‖ = 1 := hv.norm_eq_one 0
  have hu : Orthonormal ℂ u := hv.comp Fin.val Fin.val_injective
  refine ⟨a, b, ?_, ?_⟩
  · intro X Y hX hY
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    have heval : (∑ i : Fin (n + 1), a i * X * b i * Y) z =
        inner ℂ (v 0) (X (v 0)) • ∑ i : Fin (n + 1), inner ℂ (u i) (Y z) • u i := by
      rw [sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_apply_eq_comp, a, b, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, map_smul, smul_smul]
      rw [mul_comm]
    rw [heval, norm_smul, one_mul]
    have h1 : ‖inner ℂ (v 0) (X (v 0))‖ ≤ 1 := by
      calc ‖inner ℂ (v 0) (X (v 0))‖
          ≤ ‖v 0‖ * ‖X (v 0)‖ := norm_inner_le_norm (v 0) (X (v 0))
        _ = ‖X (v 0)‖ := by rw [hv0, one_mul]
        _ ≤ ‖X‖ * ‖v 0‖ := X.le_opNorm (v 0)
        _ = ‖X‖ := by rw [hv0, mul_one]
        _ ≤ 1 := hX
    have h2 : ‖∑ i : Fin (n + 1), inner ℂ (u i) (Y z) • u i‖ ≤ ‖z‖ := by
      have hsq : ‖∑ i : Fin (n + 1), inner ℂ (u i) (Y z) • u i‖ ^ 2 ≤ ‖Y z‖ ^ 2 := by
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hu.inner_sum, map_sum]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
          (hu.sum_inner_products_le (Y z))
        rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      calc ‖∑ i : Fin (n + 1), inner ℂ (u i) (Y z) • u i‖
          ≤ ‖Y z‖ := le_of_sq_le_sq hsq (norm_nonneg (Y z))
        _ ≤ ‖Y‖ * ‖z‖ := Y.le_opNorm z
        _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hY (norm_nonneg z)
        _ = ‖z‖ := one_mul _
    calc ‖inner ℂ (v 0) (X (v 0))‖ * ‖∑ i : Fin (n + 1), inner ℂ (u i) (Y z) • u i‖
        ≤ 1 * ‖z‖ := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = ‖z‖ := one_mul _
  · have heval : (∑ i : Fin (n + 1), b i * a i) (v 0) = ((n + 1 : ℕ) : ℂ) • v 0 := by
      rw [sum_apply]
      have hterm : ∀ i : Fin (n + 1), (b i * a i) (v 0) = v 0 := fun i => by
        have h00 : inner ℂ (v 0) (v 0) = (1 : ℂ) := by
          simpa using orthonormal_iff_ite.mp hv 0 0
        have hii : inner ℂ (u i) (u i) = (1 : ℂ) := by
          simpa using orthonormal_iff_ite.mp hu i i
        simp only [mul_apply_eq_comp, a, b, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply, h00, one_smul, hii]
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    have hnorm : ‖(∑ i : Fin (n + 1), b i * a i) (v 0)‖ = (n + 1 : ℝ) := by
      rw [heval, norm_smul, Complex.norm_natCast, hv0, mul_one, Nat.cast_add, Nat.cast_one]
    have hle := (∑ i : Fin (n + 1), b i * a i).le_opNorm (v 0)
    rw [hnorm, hv0, mul_one] at hle
    exact hle
