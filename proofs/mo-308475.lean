import OMAStatements.S_mo_308475

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_308475.main := by
  constructor
  · rw [MeasureTheory.Measure.prod_prod, Real.volume_Ioi, Real.volume_univ, ENNReal.top_mul_top]
  · intro c hc
    rw [MeasureTheory.Measure.prod_prod, Real.volume_Ioi, Real.volume_univ, ENNReal.top_mul_top,
      ENNReal.mul_top hc]
    exact ENNReal.top_ne_one
