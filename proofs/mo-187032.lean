import OMAStatements.S_mo_187032
import Mathlib

-- Credit: @Oceanswave
/-! Refutation of `mo-187032`: taking the full family `Λ = {u | IsTimeChange u}` of continuous
increasing piecewise-affine endpoint-fixing time changes and `ξ(μ) = sSup (range (cumulative μ))`,
every `u ∈ Λ` is surjective onto `[0, 1]` by the intermediate value theorem, so `ξ` is strictly
invariant under all time changes (`|ξ μ - ξ ν| = 0`). However, the dipole sequence
`μ_n = δ_{1/(n+3)} - δ_{2/(n+3)}` converges weak-star to `0` while `ξ(μ_n) = 1 ≠ 0 = ξ(0)`. -/

namespace OMA.P_mo_187032

open MeasureTheory Set Filter Topology OMA.S_mo_187032

def allTimeChanges : Set C(unitInterval, unitInterval) := {u | IsTimeChange u}

noncomputable def supCum (μ : SignedMeasure unitInterval) : ℝ :=
  sSup (Set.range (cumulative μ))

theorem surjective_of_isTimeChange {u : C(unitInterval, unitInterval)} (hu : IsTimeChange u) :
    Function.Surjective u := by
  intro y
  let g : ℝ → ℝ := fun x => (u (Set.projIcc (0 : ℝ) 1 zero_le_one x) : ℝ)
  have hg : ContinuousOn g (Set.Icc 0 1) :=
    (continuous_subtype_val.comp (u.continuous.comp continuous_projIcc)).continuousOn
  have hg0 : g 0 = 0 := by
    change (u (Set.projIcc (0 : ℝ) 1 zero_le_one 0) : ℝ) = 0
    rw [Set.projIcc_left]
    exact congrArg Subtype.val hu.2.1
  have hg1 : g 1 = 1 := by
    change (u (Set.projIcc (0 : ℝ) 1 zero_le_one 1) : ℝ) = 1
    rw [Set.projIcc_right]
    exact congrArg Subtype.val hu.2.2.1
  have hy : (y : ℝ) ∈ Set.Icc (g 0) (g 1) := by
    rw [hg0, hg1]
    exact y.property
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc zero_le_one hg hy
  refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
  simpa only [g, Set.projIcc_of_mem zero_le_one hx] using hgx

theorem timeChangeCondition_supCum : TimeChangeCondition allTimeChanges supCum := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun u hu _ μ ν hcomp => ?_⟩
  have hsurj : Function.Surjective u := surjective_of_isTimeChange hu
  have hrange : Set.range (cumulative ν) = Set.range (cumulative μ) := by
    ext r
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨u t, (hcomp t).symm⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨t, rfl⟩ := hsurj s
      exact ⟨t, hcomp t⟩
  have heq : supCum μ = supCum ν := by
    unfold supCum
    rw [hrange]
  rw [heq, sub_self, abs_zero]
  exact le_of_lt hε

noncomputable def xPt (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 3), ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩⟩

noncomputable def yPt (n : ℕ) : unitInterval :=
  ⟨2 / ((n : ℝ) + 3), ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩⟩

theorem xPt_lt_yPt (n : ℕ) : xPt n < yPt n := by
  change (1 : ℝ) / ((n : ℝ) + 3) < 2 / ((n : ℝ) + 3)
  exact div_lt_div_of_pos_right (by norm_num) (by positivity)

noncomputable def dipole (n : ℕ) : SignedMeasure unitInterval :=
  VectorMeasure.dirac (xPt n) (1 : ℝ) - VectorMeasure.dirac (yPt n) (1 : ℝ)

theorem supCum_zero : supCum 0 = 0 := by
  have hgr : IsGreatest (Set.range (cumulative 0)) 0 := by
    refine ⟨⟨0, by simp [cumulative]⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    change (0 : SignedMeasure unitInterval) (Iic t) ≤ 0
    simp
  exact hgr.csSup_eq

theorem supCum_dipole (n : ℕ) : supCum (dipole n) = 1 := by
  have hgr : IsGreatest (Set.range (cumulative (dipole n))) 1 := by
    refine ⟨⟨xPt n, ?_⟩, ?_⟩
    · change VectorMeasure.dirac (xPt n) (1 : ℝ) (Iic (xPt n)) -
          VectorMeasure.dirac (yPt n) (1 : ℝ) (Iic (xPt n)) = 1
      have h1 : VectorMeasure.dirac (xPt n) (1 : ℝ) (Iic (xPt n)) = 1 :=
        VectorMeasure.dirac_apply_of_mem measurableSet_Iic Set.self_mem_Iic
      have h2 : VectorMeasure.dirac (yPt n) (1 : ℝ) (Iic (xPt n)) = 0 :=
        VectorMeasure.dirac_apply_of_notMem (not_le_of_gt (xPt_lt_yPt n))
      rw [h1, h2, sub_zero]
    · rintro _ ⟨t, rfl⟩
      change VectorMeasure.dirac (xPt n) (1 : ℝ) (Iic t) -
          VectorMeasure.dirac (yPt n) (1 : ℝ) (Iic t) ≤ 1
      by_cases hx : xPt n ∈ Iic t
      · rw [VectorMeasure.dirac_apply_of_mem measurableSet_Iic hx]
        by_cases hy : yPt n ∈ Iic t
        · rw [VectorMeasure.dirac_apply_of_mem measurableSet_Iic hy]
          norm_num
        · rw [VectorMeasure.dirac_apply_of_notMem hy]
          norm_num
      · rw [VectorMeasure.dirac_apply_of_notMem hx]
        have hy : yPt n ∉ Iic t := fun hy =>
          hx (le_trans (le_of_lt (xPt_lt_yPt n)) hy)
        rw [VectorMeasure.dirac_apply_of_notMem hy]
        norm_num
  exact hgr.csSup_eq

theorem tendsto_xPt : Tendsto xPt atTop (𝓝 (0 : unitInterval)) := by
  rw [tendsto_subtype_rng]
  change Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0)
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 3)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h

theorem tendsto_yPt : Tendsto yPt atTop (𝓝 (0 : unitInterval)) := by
  rw [tendsto_subtype_rng]
  change Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0)
  have h := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 3)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h

theorem tendsto_dipole_weakStar :
    Tendsto dipole atTop (@nhds _ weakStar 0) := by
  unfold weakStar
  rw [nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
  intro f
  change Tendsto (fun n => ∫ᵛ t, f t ∂<•dipole n) atTop
    (𝓝 (∫ᵛ t, f t ∂<•(0 : SignedMeasure unitInterval)))
  have hzero : (∫ᵛ t, f t ∂<•(0 : SignedMeasure unitInterval)) = 0 :=
    VectorMeasure.integral_zero_vectorMeasure
  rw [hzero]
  have hInt : ∀ a : unitInterval, (VectorMeasure.dirac a (1 : ℝ)).Integrable f := fun a => by
    change MeasureTheory.Integrable f (VectorMeasure.dirac a (1 : ℝ)).variation
    rw [VectorMeasure.variation_dirac, enorm_one, one_smul]
    exact integrable_dirac enorm_lt_top
  have hval : (fun n => ∫ᵛ t, f t ∂<•dipole n) = fun n => f (xPt n) - f (yPt n) := by
    funext n
    unfold dipole
    rw [VectorMeasure.integral_sub_vectorMeasure (hInt (xPt n)) (hInt (yPt n)),
      VectorMeasure.integral_dirac, VectorMeasure.integral_dirac]
    simp
  rw [hval]
  have hx : Tendsto (fun n => f (xPt n)) atTop (𝓝 (f 0)) :=
    (f.continuous.tendsto 0).comp tendsto_xPt
  have hy : Tendsto (fun n => f (yPt n)) atTop (𝓝 (f 0)) :=
    (f.continuous.tendsto 0).comp tendsto_yPt
  simpa only [sub_self] using hx.sub hy

theorem not_continuous_supCum : ¬ @Continuous _ _ weakStar inferInstance supCum := by
  intro hcont
  have ht : Tendsto (fun n => supCum (dipole n)) atTop (𝓝 (supCum 0)) :=
    (@Continuous.tendsto _ _ weakStar inferInstance supCum hcont 0).comp tendsto_dipole_weakStar
  simp only [supCum_dipole, supCum_zero] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

end OMA.P_mo_187032

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187032.main) := fun h =>
  OMA.P_mo_187032.not_continuous_supCum
    (h OMA.P_mo_187032.allTimeChanges (fun _ hu => hu) OMA.P_mo_187032.supCum
      OMA.P_mo_187032.timeChangeCondition_supCum)
