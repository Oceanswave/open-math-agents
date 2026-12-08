import SmallDyadicReturns
import DyadicStepThrough11432464
import DyadicSevenDigitReturn
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

noncomputable def normalizedStep (f : ℝ → ℝ) (n j : ℕ) : ℝ := (2:ℝ)^n*|f ((j:ℝ)/2^n)-(j:ℝ)/2^n|

theorem step27 {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : normalizedStep f 6 27=1/8 := by
  have val:=Orbit.question_eq hf 27 (2^6) (by decide) (by decide)
  have code:Orbit.question 27 (2^6)=(217,9):=by decide +kernel
  rw [code] at val
  unfold normalizedStep
  norm_num [Orbit.dyad] at val ⊢
  rw [val]
  norm_num

theorem step431 {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : normalizedStep f 10 431=65529/65536 := by
  have val:=Orbit.question_eq hf 431 (2^10) (by decide) (by decide)
  have code:Orbit.question 431 (2^10)=(28311545,26):=by decide +kernel
  rw [code] at val
  unfold normalizedStep
  norm_num [Orbit.dyad] at val ⊢
  rw [val]
  norm_num

theorem step861 {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : normalizedStep f 11 861=257/512 := by
  have val:=Orbit.question_eq hf 861 (2^11) (by decide) (by decide)
  have code:Orbit.question 861 (2^11)=(441089,20):=by decide +kernel
  rw [code] at val
  unfold normalizedStep
  norm_num [Orbit.dyad] at val ⊢
  rw [val]
  norm_num

theorem step13775 {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : normalizedStep f 15 13775=131029/131072 := by
  have val:=Orbit.question_eq hf 13775 (2^15) (by decide) (by decide)
  have code:Orbit.question 13775 (2^15)=(1805647829,32):=by decide +kernel
  rw [code] at val
  unfold normalizedStep
  norm_num [Orbit.dyad] at val ⊢
  rw [val]
  norm_num

theorem step55099 {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : normalizedStep f 17 55099=58720257/67108864 := by
  have val:=Orbit.question_eq hf 55099 (2^17) (by decide) (by decide)
  have code:Orbit.question 55099 (2^17)=(3697572577279,43):=by decide +kernel
  rw [code] at val
  unfold normalizedStep
  norm_num [Orbit.dyad] at val ⊢
  rw [val]
  norm_num

theorem listed_bounds {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (listed : (n,j)∈fiveReturns) : 1/8 ≤ normalizedStep f n j ∧ normalizedStep f n j < 1 ∧
      (normalizedStep f n j=1/8 ↔ (n,j)=(6,27)) := by
  simp only [fiveReturns,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at listed
  rcases listed with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [step27 hf];norm_num
  · rw [step431 hf];norm_num
  · rw [step861 hf];norm_num
  · rw [step13775 hf];norm_num
  · rw [step55099 hf];norm_num

theorem mesh_step_census {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (odd : j%2=1) (bound : n ≤ 11432464) (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7)) :
    (normalizedStep f n j < 1 ↔ (n,j)∈fiveReturns) ∧ 1/8 ≤ normalizedStep f n j ∧
      (normalizedStep f n j=1/8 ↔ (n,j)=(6,27)) := by
  have detect (yes : normalizedStep f n j < 1) : (n,j)∈fiveReturns := by
    have near : |f ((j:ℝ)/2^n)-(j:ℝ)/2^n| < 1/(2:ℝ)^n:=by
      apply (lt_div_iff₀ (by positivity)).mpr
      simpa only [normalizedStep,mul_comm] using yes
    by_cases early:n < 18
    · exact early_step_list hf odd early win near
    · exact False.elim (not_lt_of_ge (stepsThrough11432464 f hf n j (by omega) bound win) near)
  refine ⟨⟨detect,fun h=>(listed_bounds hf h).2.1⟩,?_⟩
  by_cases listed:(n,j)∈fiveReturns
  · exact ⟨(listed_bounds hf listed).1,(listed_bounds hf listed).2.2⟩
  · have big:1 ≤ normalizedStep f n j:=le_of_not_gt (fun h=>listed (detect h))
    refine ⟨(by norm_num : (1:ℝ)/8 ≤ 1).trans big,⟨fun h=>by linarith only [h,big],?_⟩⟩
    rintro h
    exact False.elim (listed (h ▸ (by decide : (6,27)∈fiveReturns)))

theorem reversal_needs_late_return {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (rev : MixedGrowth.Chords.reversedRow) :
    ∃ j n : ℕ,j%2=1 ∧ 11432464 < n ∧ (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7) ∧
      normalizedStep f n j < 1/128 := by
  obtain ⟨j,n,odd,_,win,near⟩:=MixedGrowth.Chords.BirthFan.reversal_needs_dyadic_return hf rev
  have good:normalizedStep f n j < 1/128:=by
    unfold normalizedStep
    rw [pow_add] at near
    have e:=(lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n*2^7)).mp near
    norm_num at e
    linarith only [e]
  refine ⟨j,n,odd,?_,win,good⟩
  by_contra! early
  exact not_lt_of_ge (mesh_step_census hf odd early win).2.1 (good.trans (by norm_num))

#print axioms mesh_step_census
#print axioms reversal_needs_late_return
end MinkowskiSeparation.CenterGrowth
