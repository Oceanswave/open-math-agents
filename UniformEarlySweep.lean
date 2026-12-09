import FiveSplitSweepRows
import ExpandedSplitEscape
open private MinkowskiSeparation.MixedGrowth.LocalSplit.seed_open from SplitTwoStepCensus
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth CenterGrowth

private theorem down_free {h:ℕ} {x y:ℚ} (lt:x<y):fastSweep true h x y=true:=by simp [fastSweep,lt]
private theorem up_free {h:ℕ} {x y:ℚ} (lt:y<x):fastSweep false h x y=true:=by simp [fastSweep,lt]

theorem early_row_eighteen {n i:ℕ} (cand:splitCandidate n i) (bound:n+1≤22865466):
    fastSplit (mesh n i) 18=true:=by
  let s:=mesh n i
  let z:ℚ:=((2*s.j+1:ℕ):ℚ)/(2*s.m:ℕ)
  have eq:((z:ℚ):ℝ)=((2*i+1:ℕ):ℝ)/2^(n+1):=by dsimp [z,s,mesh];push_cast;rw [pow_succ,mul_comm (2:ℝ) (2^n)]
  by_cases win:z∈Icc (5/12:ℚ) (3/7)
  · have w:((2*i+1:ℕ):ℝ)/2^(n+1)∈Icc (5/12:ℝ) (3/7):=by
      rw [←eq]
      have lw:= (Rat.cast_le (K:=ℝ)).mpr win.1
      have rw':= (Rat.cast_le (K:=ℝ)).mpr win.2
      norm_num at lw rw' ⊢
      exact ⟨lw,rw'⟩
    let hf:=MinkowskiConstruction.exists_question
    have listed:=(expanded_step_census hf (j:=2*i+1) (by omega) bound (MinkowskiSeparation.MixedGrowth.LocalSplit.seed_open w)).1.mp (LocalSplit.candidate_small_step cand hf)
    simp only [fiveReturns,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at listed
    have known:=first_verified
    simp only [firstPass,Bool.and_eq_true,decide_eq_true_eq] at known
    rcases listed with a|a|a|a|a
    all_goals obtain ⟨nn,ii⟩:=a
    · obtain ⟨rfl,rfl⟩:n=5 ∧ i=13:=by omega
      exact fast_persists cand.1 10 8 known.1.1.1.1.1
    · obtain ⟨rfl,rfl⟩:n=9 ∧ i=215:=by omega
      exact fast_persists cand.1 11 7 known.1.1.1.2.1
    · obtain ⟨rfl,rfl⟩:n=10 ∧ i=430:=by omega
      exact fast_persists cand.1 12 6 known.1.1.2.1
    · obtain ⟨rfl,rfl⟩:n=14 ∧ i=6887:=by omega
      exact fast_persists cand.1 16 2 known.1.2.1
    · obtain ⟨rfl,rfl⟩:n=16 ∧ i=27549:=by omega
      exact fast_persists cand.1 18 0 known.2.1
  · have sides:z<(5/12:ℚ) ∨ (3/7:ℚ)<z:=by simpa only [mem_Icc,not_and_or,not_le] using win
    change fastSplit s 18=true
    simp only [fastSplit,Bool.or_eq_true]
    rcases sides with lo|hi
    · have small:z<lowerQ s:=lo.trans_le (le_max_left ..)
      exact Or.inl (Or.inl (Or.inl (down_free small)))
    · have large:upperQ s<z:=(min_le_left ..).trans_lt hi
      exact Or.inl (Or.inl (Or.inr (up_free large)))
#print axioms early_row_eighteen
end MinkowskiSeparation.LevelTest
