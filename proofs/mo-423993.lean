import OMAStatements.S_mo_423993

-- Credit: @Oceanswave

/-!
For `0 < r < R`, the radial interpolant `a + ((b - a) / (log R - log r)) * (log ‖z‖ - log r)`
is an affine combination of the harmonic function `z ↦ log ‖z‖` (valid for `z ≠ 0`) and constants,
and attains `a` on `‖z‖ = r` and `b` on `‖z‖ = R`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_423993.main := by
  intro r R a b hr hR
  have hlog : Real.log R - Real.log r ≠ 0 :=
    sub_ne_zero.mpr (Real.log_lt_log hr hR).ne'
  refine ⟨?_, ?_, ?_⟩
  · intro z hz _
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz
      linarith
    have hlognorm : InnerProductSpace.HarmonicAt (fun w : ℂ => Real.log ‖w‖) z :=
      (analyticAt_id (𝕜 := ℂ) (E := ℂ) (z := z)).harmonicAt_log_norm hz0
    have heq : OMA.S_mo_423993.solution r R a b =
        (fun _ : ℂ => a) +
          ((b - a) / (Real.log R - Real.log r)) •
            ((fun w : ℂ => Real.log ‖w‖) - (fun _ : ℂ => Real.log r)) := by
      funext w
      simp only [OMA.S_mo_423993.solution, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [heq]
    exact (InnerProductSpace.harmonicAt_const a).add
      ((hlognorm.sub (InnerProductSpace.harmonicAt_const (Real.log r))).const_smul)
  · intro z hz
    simp only [OMA.S_mo_423993.solution, hz, sub_self, mul_zero, add_zero]
  · intro z hz
    simp only [OMA.S_mo_423993.solution, hz]
    rw [div_mul_cancel₀ _ hlog]
    ring
