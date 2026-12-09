import ExpandedDyadicCensus
import SplitTwoStepCensus
open private MinkowskiSeparation.MixedGrowth.LocalSplit.seed_open from SplitTwoStepCensus
namespace MinkowskiSeparation.MixedGrowth.LocalSplit
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth
theorem expanded_two_step {n i:ℕ} (cand:splitCandidate n i) (early:n+1≤22865466)
    {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):survives (mesh n i) 2 (2*i+1) (2^(n+1))=false:=by
  by_contra! no
  have yes:survives (mesh n i) 2 (2*i+1) (2^(n+1))=true:=by cases e:survives (mesh n i) 2 (2*i+1) (2^(n+1)) <;> simp_all
  have band:= (survives_iff cand.1 hf 2 _ _ (Nat.two_pow_pos _) |>.mp yes) 0 (by omega)
  change ((2*i+1:ℕ):ℝ)/(2^(n+1):ℕ)∈splitBand n i at band
  simp only [Nat.cast_pow,Nat.cast_ofNat] at band
  have win:=MinkowskiSeparation.MixedGrowth.LocalSplit.seed_open ⟨(le_max_left ..).trans band.1,band.2.trans (min_le_left ..)⟩
  have listed:=(expanded_step_census hf (j:=2*i+1) (by omega) early win).1.mp (candidate_small_step cand hf)
  simp only [fiveReturns,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at listed
  rcases listed with h|h|h|h|h
  all_goals obtain ⟨a,b⟩:=h
  · obtain ⟨rfl,rfl⟩:n=5 ∧ i=13:=by omega
    exact no (by decide +kernel)
  · obtain ⟨rfl,rfl⟩:n=9 ∧ i=215:=by omega
    exact no (by decide +kernel)
  · obtain ⟨rfl,rfl⟩:n=10 ∧ i=430:=by omega
    exact no (by decide +kernel)
  · obtain ⟨rfl,rfl⟩:n=14 ∧ i=6887:=by omega
    exact no (by decide +kernel)
  · obtain ⟨rfl,rfl⟩:n=16 ∧ i=27549:=by omega
    exact no (by decide +kernel)
#print axioms expanded_two_step
end MinkowskiSeparation.MixedGrowth.LocalSplit
