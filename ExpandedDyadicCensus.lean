import FiniteDyadicStepCensus
import ExtendedSteps22865466
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem expanded_step_census {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (odd : j%2=1) (bound : n ≤ 22865466) (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7)) :
    (normalizedStep f n j < 1 ↔ (n,j)∈fiveReturns) ∧ 1/8 ≤ normalizedStep f n j ∧
      (normalizedStep f n j=1/8 ↔ (n,j)=(6,27)) := by
  have detect (yes : normalizedStep f n j < 1) : (n,j)∈fiveReturns := by
    have near : |f ((j:ℝ)/2^n)-(j:ℝ)/2^n| < 1/(2:ℝ)^n:=by
      apply (lt_div_iff₀ (by positivity)).mpr
      simpa only [normalizedStep,mul_comm] using yes
    by_cases early:n < 18
    · exact early_step_list hf odd early win near
    · exact False.elim (not_lt_of_ge (stepsThrough22865466 f hf n j (by omega) bound win) near)
  refine ⟨⟨detect,fun h=>(listed_bounds hf h).2.1⟩,?_⟩
  by_cases listed:(n,j)∈fiveReturns
  · exact ⟨(listed_bounds hf listed).1,(listed_bounds hf listed).2.2⟩
  · have big:1 ≤ normalizedStep f n j:=le_of_not_gt (fun h=>listed (detect h))
    refine ⟨(by norm_num : (1:ℝ)/8 ≤ 1).trans big,⟨fun h=>by linarith only [h,big],?_⟩⟩
    rintro h
    exact False.elim (listed (h ▸ (by decide : (6,27)∈fiveReturns)))

#print axioms expanded_step_census
end MinkowskiSeparation.CenterGrowth
