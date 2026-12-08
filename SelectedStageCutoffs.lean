import TwoStepLengthGrowth
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket OMA.S_oeis_a048820
noncomputable section

def stageLegal (x:ℝ) (i T:ℕ):Prop:=
  shortCounts traceSlope (zeroPrefix (fun p=>bit x (T+p))) (stage i).length

theorem stage_legal_later {x:ℝ} {i T S:ℕ} (le_:T ≤ S) (legal:stageLegal x i T):stageLegal x i S:=by
  intro p d pos fit
  have h:=legal (S-T+p) d pos fit
  rw [shifted_zero_counts,show T+(S-T+p)=S+p by omega] at h
  rwa [shifted_zero_counts]

theorem stage_coarse_cutoff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃C:ℕ,∀i T,stageLegal x i T → ∃S, T ≤ S ∧ S < 2*T+18*(stage i).length+C ∧ stageLegal x (i+1) S:=by
  obtain ⟨C,advance⟩:=record_step_counts_interior hf c
  refine ⟨C,?_⟩
  intro i T legal
  let v:=stage i
  let g:=bracket (stage_refines i) (trace_slope_inside i)
  have side:=(inside_parent (v:=v) (trace_slope_inside (i+1))).2
  obtain ⟨S,w,after_,cut,coords,_,new_⟩:=advance T g (stage_refines i) trace_slope_irrational legal side
  refine ⟨S,after_,cut,?_⟩
  change (if (christoffelTrace v.numerator v.length).toNat^2 < 2^v.length then
    w.a=v.a ∧ w.m=v.m ∧ w.b=v.numerator ∧ w.n=v.length else
    w.a=v.numerator ∧ w.m=v.length ∧ w.b=v.b ∧ w.n=v.n) at coords
  have len:v.next.length=w.m+w.n:=by
    by_cases yes:(christoffelTrace v.numerator v.length).toNat^2 < 2^v.length
    · rw [if_pos yes] at coords
      simp only [next,contracting,yes,decide_true,if_true];change v.m+v.length=_;rw [coords.2.1,coords.2.2.2]
    · rw [if_neg yes] at coords
      simp only [next,contracting,yes,decide_false,Bool.false_eq_true,if_false];change v.length+v.n=_;rw [coords.2.1,coords.2.2.2]
  change shortCounts traceSlope _ v.next.length
  rwa [len]

theorem ordinary_cutoff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃N:ℕ,∀i T,N ≤ T → stageLegal x i T → ordinaryStep i →
      ∃S,T ≤ S ∧ S ≤ T+9*retainedLength (stage i) ∧ stageLegal x (i+1) S:=by
  obtain ⟨N,fast⟩:=stage_fast_cutoff hf c
  refine ⟨N,?_⟩
  intro i T after_ legal normal
  let b:=retainedLength (stage i)
  obtain ⟨same,room⟩:=normal
  have big:5 ≤ b:=retained_length_big i
  have size:6*((b+1)+1)+1 < updatedLength (stage i):=by change 9*b ≤ _ at room;omega
  have result:=fast i T (b+1) after_ legal size (nonlast_gap i same)
  exact ⟨T+6*((b+1)+1)+1,by omega,by change _ ≤ T+9*b;omega,result⟩

theorem polynomial_stage_cutoff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃K:ℕ,∀i,∃T,T ≤ K*(lengthBudget i)^64 ∧ stageLegal x i T:=by
  obtain ⟨C,slow⟩:=stage_coarse_cutoff hf c
  obtain ⟨N,fast⟩:=ordinary_cutoff hf c
  obtain ⟨B,initial⟩:=initial_farey_counts_interior hf c
  obtain ⟨lo,hi⟩:=trace_slope_interval
  let K:=B+N+C+20
  have kp:0<K:=by dsimp [K];omega
  refine ⟨K,fun i=>?_⟩
  have all_ (i:ℕ):∃T,N ≤ T ∧ T ≤ K*(lengthBudget i)^64 ∧ stageLegal x i T:=by
    induction i with
    | zero=>
      have first:stageLegal x 0 B:=initial _ trace_slope_irrational lo hi
      have base:0<(lengthBudget 0)^64:=pow_pos (by decide +kernel) _
      exact ⟨B+N,by omega,(by dsimp [K];omega : B+N ≤ K).trans (Nat.le_mul_of_pos_right _ base),
        stage_legal_later (by omega) first⟩
    | succ i ih=>
      obtain ⟨T,late,bnd,legal⟩:=ih
      let X:=lengthBudget i
      let Y:=lengthBudget (i+1)
      let L:=(stage i).length
      have len:11 ≤ L:=(by omega : 11 ≤ 11+i).trans (stage_height i)
      have XL:L ≤ X:=Nat.le_add_right _ _
      have Xbig:11 ≤ X:=len.trans XL
      have XL':L ≤ X^64:=XL.trans (by simpa using Nat.pow_le_pow_right (by omega : 0<X) (by decide : 1 ≤ 64))
      by_cases normal:ordinaryStep i
      · obtain ⟨S,st,cap,good⟩:=fast i T late legal normal
        have pow_:=power_budget_fast Xbig (budget_increase i)
        let b:=retainedLength (stage i)
        have adds:9*b ≤ K*(9*b):=Nat.le_mul_of_pos_left _ kp
        refine ⟨S,by omega,cap.trans ?_,good⟩
        calc T+9*b ≤ K*X^64+K*(9*b):=Nat.add_le_add bnd adds
             _ = K*(X^64+9*b):=by ring
             _ ≤ K*Y^64:=Nat.mul_le_mul_left _ pow_
      · obtain ⟨S,st,cap,good⟩:=slow i T legal
        have grow:=power_budget_slow (budget_growth_at_slow_step i normal)
        have room:18+C ≤ K:=by dsimp [K];omega
        have bound:18*L+C ≤ K*X^64:=by
          calc 18*L+C ≤ 18*L+C*L:=Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
               _ = (18+C)*L:=by ring
               _ ≤ K*X^64:=Nat.mul_le_mul room XL'
        refine ⟨S,by omega,cap.le.trans ?_,good⟩
        change 2*T+18*L+C ≤ K*Y^64
        calc 2*T+18*L+C ≤ 3*(K*X^64):=by change T ≤ K*X^64 at bnd;omega
             _ = K*(3*X^64):=by ring
             _ ≤ K*Y^64:=Nat.mul_le_mul_left _ grow
  obtain ⟨T,_,b,g⟩:=all_ i
  exact ⟨T,b,g⟩

#print axioms ordinary_cutoff
#print axioms polynomial_stage_cutoff
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

