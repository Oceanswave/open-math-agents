import DirectionalSplitEscape
import QuestionExistence
open private MinkowskiSeparation.MixedGrowth.LocalSplit.seed_open from SplitTwoStepCensus
namespace MinkowskiSeparation.MixedGrowth.LocalSplit
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth Set

theorem finite_centers {n i:ℕ} (cand:splitCandidate n i) (early:n+1≤11432464)
    (seed:5*2^(n+1)≤12*(2*i+1) ∧ 7*(2*i+1)≤3*2^(n+1)):
    (n,i)∈([(5,13),(9,215),(10,430),(14,6887),(16,27549)]:List (ℕ×ℕ)):=by
  let z:=((2*i+1:ℕ):ℝ)/2^(n+1)
  have mp:0<(2:ℝ)^(n+1):=by positivity
  have lo:(5:ℝ)*2^(n+1)≤12*((2*i+1:ℕ):ℝ):=by exact_mod_cast seed.1
  have hi:(7:ℝ)*((2*i+1:ℕ):ℝ)≤3*2^(n+1):=by exact_mod_cast seed.2
  have zmem:z∈Icc (5/12:ℝ) (3/7):=⟨(div_le_div_iff₀ (by norm_num) mp).mpr (by linarith only [lo,mul_comm (12:ℝ) ((2*i+1:ℕ):ℝ)]),
    (div_le_div_iff₀ mp (by norm_num)).mpr (by linarith only [hi,mul_comm (7:ℝ) ((2*i+1:ℕ):ℝ)])⟩
  have hf:=MinkowskiConstruction.exists_question
  have h:=(mesh_step_census hf (j:=2*i+1) (by omega) early (MinkowskiSeparation.MixedGrowth.LocalSplit.seed_open zmem)).1.mp (candidate_small_step cand hf)
  simp only [fiveReturns,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h ⊢
  omega

theorem unconditional_two_step {n i:ℕ} (cand:splitCandidate n i) (early:n+1≤11432464):
    survives (mesh n i) 2 (2*i+1) (2^(n+1))=false:=two_step_escape cand early MinkowskiConstruction.exists_question
#print axioms finite_centers
#print axioms unconditional_two_step
end MinkowskiSeparation.MixedGrowth.LocalSplit
