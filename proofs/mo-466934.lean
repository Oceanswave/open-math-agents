import OMAStatements.S_mo_466934

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_466934.main := by
  intro s r
  have hs := Real.sin_sq_add_cos_sq s
  have hr := Real.sin_sq_add_cos_sq r
  have hmul : Real.cos r * -Real.sin s = -Real.cos r * Real.sin s := by ring
  exact ⟨by linear_combination Real.cos r ^ 2 * hs + hr,
    by linear_combination Real.cos r ^ 2 * hs,
    by linear_combination Real.sin r ^ 2 * hs + hr,
    by ring,
    hmul ▸ (Real.hasDerivAt_cos s).const_mul (Real.cos r),
    (Real.hasDerivAt_sin s).const_mul (Real.cos r),
    (Real.hasDerivAt_cos r).mul_const (Real.cos s),
    (Real.hasDerivAt_cos r).mul_const (Real.sin s),
    Real.hasDerivAt_sin r⟩
