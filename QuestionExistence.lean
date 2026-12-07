import QuestionContraction
open private MinkowskiConstruction.fold_val MinkowskiConstruction.fold_mid
  MinkowskiConstruction.flip_mid from QuestionContraction
namespace MinkowskiConstruction
open Set OMA.S_oeis_a048820
noncomputable section

private theorem left_value (x:J) (h:(x:ℝ)≤1-x) :
    solution.val x = solution.val (fold x)/2 := by
  rw [solution_eq x,raw,if_pos h]

private theorem right_value (x:J) (h:1-(x:ℝ)≤x) :
    solution.val x = 1-solution.val (fold (flip x))/2 := by
  rcases eq_or_lt_of_le h with eq|lt
  · rw [left_value x eq.ge,MinkowskiConstruction.flip_mid eq.symm,MinkowskiConstruction.fold_mid eq.symm,solution.property.2]
    norm_num
  · rw [solution_eq x,raw,if_neg (not_le.mpr lt)]

private theorem reflection (x:J) : solution.val (flip x)=1-solution.val x := by
  have invol : flip (flip x)=x:=by apply Subtype.ext;change 1-(1-(x:ℝ))=x;ring
  by_cases h : (x:ℝ)≤1-x
  · have j : 1-((flip x):ℝ)≤flip x:=by change 1-(1-(x:ℝ))≤1-x;linarith
    rw [right_value _ j,invol,left_value x h]
  · have j : ((flip x):ℝ)≤1-(flip x:ℝ):=by change 1-(x:ℝ)≤1-(1-x);linarith
    rw [left_value _ j,right_value x (not_le.mp h).le]
    ring

private theorem image_mem (x:J) : (x:ℝ)/(1+x)∈Icc (0:ℝ) 1 := by
  have den : 0<1+(x:ℝ):=by linarith [x.property.1]
  exact ⟨div_nonneg x.property.1 den.le,(div_le_one den).mpr (by linarith)⟩

private theorem transform (x:J) : solution.val ⟨(x:ℝ)/(1+x),image_mem x⟩ = solution.val x/2 := by
  let y:J:=⟨(x:ℝ)/(1+x),image_mem x⟩
  have den : 0<1+(x:ℝ):=by linarith [x.property.1]
  have low : (y:ℝ)≤1-y:=by
    change (x:ℝ)/(1+x)≤1-x/(1+x)
    have t : (x:ℝ)/(1+x)≤1/2:= (div_le_iff₀ den).mpr (by linarith [x.property.2])
    linarith
  have back : fold y=x:=by
    apply Subtype.ext
    rw [MinkowskiConstruction.fold_val,max_eq_left low]
    change (x:ℝ)/(1+x)/(1-x/(1+x))=x
    have nz : 1-(x:ℝ)/(1+x)≠0:=by
      have t:=(image_mem x).1
      change (x:ℝ)/(1+x)≤1-x/(1+x) at low
      linarith
    field_simp
    <;> ring
  change solution.val y=solution.val x/2
  rw [left_value y low,back]

def minkowski (x:ℝ) : ℝ := solution.val (projIcc (0:ℝ) 1 zero_le_one x)
private theorem evaluate {x:ℝ} (h:x∈Icc (0:ℝ) 1) : minkowski x=solution.val ⟨x,h⟩ := by
  rw [minkowski,projIcc_of_mem zero_le_one h]

theorem exists_question : IsMinkowskiQuestionMark minkowski := by
  refine ⟨(solution.val.continuous.comp continuous_projIcc).continuousOn,?_,?_,?_,?_⟩
  · exact (evaluate (show (0:ℝ)∈Icc 0 1 by constructor <;> norm_num)).trans solution.property.1
  · exact (evaluate (show (1:ℝ)∈Icc 0 1 by constructor <;> norm_num)).trans solution.property.2
  · intro x hx
    have hm : 1-x∈Icc (0:ℝ) 1:=(flip ⟨x,hx⟩).property
    rw [evaluate hm,evaluate hx]
    exact reflection ⟨x,hx⟩
  · intro x hx
    rw [evaluate (image_mem ⟨x,hx⟩),evaluate hx]
    exact transform ⟨x,hx⟩
#print axioms exists_question
end
end MinkowskiConstruction

