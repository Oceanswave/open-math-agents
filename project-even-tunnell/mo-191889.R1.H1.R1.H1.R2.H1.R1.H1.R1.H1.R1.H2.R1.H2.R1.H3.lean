import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
/-! Apply the complex Abel limit theorem to the radial parameters m/(m+1). Credit: @Oceanswave. -/
open Finset Filter Topology
theorem OMA.solution : OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro u L limit
  let r:=fun m:ℕ=>(m:ℝ)/(m+1)
  have R:Tendsto r atTop (𝓝[<] (1:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_natCast_div_add_atTop (1:ℝ),Eventually.of_forall (fun m=>?_)⟩
    exact (div_lt_one (by positivity : 0<(m:ℝ)+1)).mpr (by linarith)
  have H:=(Complex.tendsto_tsum_powerSeries_nhdsWithin_lt limit).comp (Filter.tendsto_map.comp R)
  simpa [Function.comp_def,r] using H
