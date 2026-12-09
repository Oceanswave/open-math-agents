import CentralFixedFreeGap
open private MinkowskiSeparation.LevelTest.unit_bounds from SplitChainCertificate
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth

theorem segment_clear_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℚ}
    (A:a∈Icc (0:ℚ) 1) (B:b∈Icc (0:ℚ) 1):
    (∀t∈Icc (a:ℝ) b,f t≠t) ↔ ∃h:ℕ,overlapsAt h a b=false:=by
  let S:=Icc (a:ℝ) (b:ℝ)
  have unit:S⊆Icc (0:ℝ) 1:=fun _ ht=>⟨(show (0:ℝ)≤a by exact_mod_cast A.1).trans ht.1,ht.2.trans (by exact_mod_cast B.2)⟩
  constructor
  · intro no
    have cont:ContinuousOn (fun t=>|f t-t|) S:=((hf.1.mono unit).sub continuousOn_id).abs
    obtain ⟨gap,pos,g⟩:=isCompact_Icc.exists_forall_le' cont (a:=0) (fun t ht=>abs_pos.mpr (sub_ne_zero.mpr (no t ht)))
    obtain ⟨h,tiny⟩:=exists_pow_lt_of_lt_one pos (by norm_num : (1/2:ℝ)<1)
    have small:1/(2:ℝ)^h<gap:=by simpa only [div_pow,one_pow] using tiny
    refine ⟨h,Bool.eq_false_iff.mpr ?_⟩
    intro overlap
    obtain ⟨down,up⟩:=(miss_iff_overlap A B h).mpr overlap
    obtain ⟨t,mem,err⟩:=failed_pair_precision hf h A B down up
    exact (g t mem).not_gt (err.trans_lt small)
  · rintro ⟨h,clear⟩ t mem fix
    have T:=unit mem
    have un:=overlap_iff_uncovered hf h T
    have cross:=crossing_at_point hf h T
    have all_:(∃j:ℕ,j<2^h ∧ t∈fineOverlap h j):=by
      apply un.mpr
      rw [cross.1,cross.2,fix]
      constructor <;> rintro ⟨j,_,p,q⟩ <;> exact (p.trans q).false
    obtain ⟨j,fit,hit⟩:=all_
    have yes:overlapsAt h a b=true:=List.any_eq_true.mpr ⟨j,List.mem_range.mpr fit,(intersects_correct ..).mpr ⟨t,mem,hit⟩⟩
    simp [clear] at yes

theorem rayQuick_sweep {n i:ℕ} (cand:splitCandidate n i) (pass:rayQuick n i=true):
    ∃d:ℕ,fastSplit (mesh n i) (n+(d+1))=true:=by
  let hf:=MinkowskiConstruction.exists_question
  obtain ⟨A,B⟩:=MinkowskiSeparation.LevelTest.unit_bounds cand.1 hf
  have Z:=midpoint_unit cand.1
  rcases candidate_free_half hf cand pass with left|right
  · obtain ⟨h,miss⟩:=(segment_clear_iff hf A Z).mp left
    have e:=failed_split_iff cand.1 h
    have win:fastSplit (mesh n i) h=true:=by dsimp only at e;grind
    exact ⟨h,by simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using fast_persists cand.1 h (n+1) win⟩
  · obtain ⟨h,miss⟩:=(segment_clear_iff hf Z B).mp right
    have e:=failed_split_iff cand.1 h
    have win:fastSplit (mesh n i) h=true:=by dsimp only at e;grind
    exact ⟨h,by simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using fast_persists cand.1 h (n+1) win⟩

theorem five_after_ray_test:(type_of% @OMA.S_oeis_a048820.main) ↔
    ∀n i:ℕ,splitCandidate n i → rayQuick n i=false → ∃d:ℕ,frontierSplit (mesh n i) (d+1)=true:=by
  rw [five_iff_local_frontier]
  refine ⟨fun H n i c _=>H n i c,?_⟩
  intro H n i c
  cases check:rayQuick n i with
  | false=>exact H n i c check
  | true=>
    obtain ⟨d,hit⟩:=rayQuick_sweep c check
    exact ⟨d,(frontier_split_exact c _).trans hit⟩
#print axioms segment_clear_iff
#print axioms rayQuick_sweep
#print axioms five_after_ray_test
end MinkowskiSeparation.LevelTest

