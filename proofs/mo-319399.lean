import OMAStatements.S_mo_319399

/-!
# Proof of MathOverflow 319399

For the first part, splitting the integral over `[0, 4]` into `[0, 1]` and `[1, 4]` via
`intervalIntegral.integral_add_adjacent_intervals` directly gives the equivalence. For the second
part, `f(s) = max 0 (s - 1) * (s - 3)` is continuous, vanishes on `(0, 1)`, satisfies `f 2 = -1`,
and integrates to `0` over `[0, 4]` by the fundamental theorem of calculus on `[1, 4]` with
antiderivative `(s - 1)^3 / 3 - (s - 1)^2`.
-/

-- Credit: @Oceanswave

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_319399.main := by
  constructor
  · intro K f lam hInt
    have hsplit : ∀ x ∈ Ioo (0 : ℝ) 1,
        (∫ s in (0 : ℝ)..1, K s x * f s) + (∫ s in (1 : ℝ)..4, K s x * f s) =
          ∫ s in (0 : ℝ)..4, K s x * f s := by
      intro x hx
      refine intervalIntegral.integral_add_adjacent_intervals
        ((hInt x hx).mono_set ?_) ((hInt x hx).mono_set ?_)
      · rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc (by norm_num) (by norm_num)
      · rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc (by norm_num) (by norm_num)
    constructor
    · intro h x hx
      have hx' := h x hx
      rw [← hsplit x hx, mul_add] at hx'
      rw [neg_mul]
      linarith
    · intro h x hx
      have hx' := h x hx
      rw [neg_mul] at hx'
      rw [← hsplit x hx, mul_add]
      linarith
  · let f : ℝ → ℝ := fun s => max 0 (s - 1) * (s - 3)
    have hf_cont : Continuous f :=
      (continuous_const.max (continuous_id.sub continuous_const)).mul
        (continuous_id.sub continuous_const)
    have hf2 : f 2 ≠ 0 := by
      dsimp only [f]
      rw [max_eq_right (by norm_num)]
      norm_num
    have hint0 : ∫ s in (0 : ℝ)..4, (1 : ℝ) * f s = 0 := by
      simp_rw [one_mul]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 1) (hf_cont.intervalIntegrable 1 4)]
      have h01 : ∫ s in (0 : ℝ)..1, f s = 0 := by
        trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
        · refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le (by norm_num)] at hs
          dsimp only [f]
          rw [max_eq_left (by linarith [hs.2]), zero_mul]
        · simp
      have h14 : ∫ s in (1 : ℝ)..4, f s = 0 := by
        have hcongr : ∫ s in (1 : ℝ)..4, f s = ∫ s in (1 : ℝ)..4, (s - 1) * (s - 3) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le (by norm_num)] at hs
          dsimp only [f]
          rw [max_eq_right (by linarith [hs.1])]
        rw [hcongr]
        have hderiv : ∀ s ∈ uIcc (1 : ℝ) 4,
            HasDerivAt (fun t : ℝ => (t - 1) ^ 3 / 3 - (t - 1) ^ 2) ((s - 1) * (s - 3)) s := by
          intro s _
          have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 s := (hasDerivAt_id s).sub_const 1
          have h2 : HasDerivAt (fun t : ℝ => (t - 1) ^ 3 / 3) ((s - 1) ^ 2) s := by
            have h := (h1.pow 3).div_const 3
            rwa [show ((3 : ℕ) : ℝ) * (s - 1) ^ (3 - 1) * 1 / 3 = (s - 1) ^ 2 by norm_num]
              at h
          have h3 : HasDerivAt (fun t : ℝ => (t - 1) ^ 2) (2 * (s - 1)) s := by
            have h := h1.pow 2
            rwa [show ((2 : ℕ) : ℝ) * (s - 1) ^ (2 - 1) * 1 = 2 * (s - 1) by norm_num] at h
          have h23 := h2.sub h3
          rwa [show (s - 1) ^ 2 - 2 * (s - 1) = (s - 1) * (s - 3) by ring] at h23
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (((continuous_id.sub continuous_const).mul
            (continuous_id.sub continuous_const)).intervalIntegrable 1 4)]
        norm_num
      rw [h01, h14, add_zero]
    refine ⟨f, hf_cont, hf2, fun lam x hx => ?_⟩
    have hfx : f x = 0 := by
      dsimp only [f]
      rw [max_eq_left (by linarith [hx.2]), zero_mul]
    rw [hfx, hint0, mul_zero, add_zero]
