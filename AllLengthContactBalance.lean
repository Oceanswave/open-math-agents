import TraceSelectedIntervals
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Set OMA.S_oeis_a048820 TraceBracket

def stageBudget (T C:ℕ):ℕ→ℕ
  | 0=>T
  | j+1=>2*stageBudget T C j+18*(stage j).length+C

theorem all_stage_counts_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (c:InteriorPeak f x):
    ∃B C:ℕ,∀j:ℕ,∀α:ℝ,Irrational α → (stage j).inside α →
      ∃T ≤ stageBudget B C j,shortCounts α (zeroPrefix (fun p=>bit x (T+p))) (stage j).length:=by
  obtain ⟨B,initial⟩:=initial_farey_counts_interior hf c
  obtain ⟨C,advance⟩:=record_step_counts_interior hf c
  refine ⟨B,C,?_⟩
  intro j
  induction j with
  | zero=>
    intro α irr ins
    norm_num [stage,inside] at ins
    exact ⟨B,le_rfl,initial _ irr (by linarith [ins.1]) (by linarith [ins.2])⟩
  | succ j ih=>
    intro α irr ins
    let v:=stage j
    have inNext:v.next.inside α:=ins
    obtain ⟨inParent,side⟩:=inside_parent inNext
    obtain ⟨T,fit,legal⟩:=ih α irr inParent
    let g:=TraceBracket.bracket (stage_refines j) inParent
    have gv:Refinement g.a g.m g.b g.n:=stage_refines j
    have parent:shortCounts α (zeroPrefix (fun p=>bit x (T+p))) (g.m+g.n):=legal
    obtain ⟨S,w,_,cut,coords,_,new_⟩:=advance T g gv irr parent side
    refine ⟨S,?_,?_⟩
    · change S<2*T+18*v.length+C at cut
      change S ≤ 2*stageBudget B C j+18*v.length+C
      omega
    · change shortCounts α (zeroPrefix (fun p=>bit x (S+p))) v.next.length
      change (if (christoffelTrace v.numerator v.length).toNat^2 < 2^v.length then
        w.a=v.a ∧ w.m=v.m ∧ w.b=v.numerator ∧ w.n=v.length else
        w.a=v.numerator ∧ w.m=v.length ∧ w.b=v.b ∧ w.n=v.n) at coords
      by_cases h:(christoffelTrace v.numerator v.length).toNat^2 < 2^v.length
      · rw [if_pos h] at coords
        have size:v.next.length=w.m+w.n:=by simp only [TraceBracket.next,contracting,h,decide_true,if_true];change v.m+v.length=_;rw [coords.2.1,coords.2.2.2]
        rwa [size]
      · rw [if_neg h] at coords
        have size:v.next.length=w.m+w.n:=by simp only [TraceBracket.next,contracting,h,decide_false,Bool.false_eq_true,if_false];change v.length+v.n=_;rw [coords.2.1,coords.2.2.2]
        rwa [size]

theorem all_stage_counts {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (peak:IsLocalMax (fun y=>f y-y) x):
    ∃B C:ℕ,∀j:ℕ,∀α:ℝ,Irrational α → (stage j).inside α →
      ∃T ≤ stageBudget B C j,shortCounts α (zeroPrefix (fun p=>bit x (T+p))) (stage j).length:=
  all_stage_counts_interior hf (lower_peak hf half fx peak)

theorem balanced_after_every_length {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (peak:IsLocalMax (fun y=>f y-y) x) (h:ℕ):
    ∃T:ℕ,∀p ≥ T,∀q ≥ T,∀r ≤ h,
      |subcounts (zeroPrefix (bit x)) p r-subcounts (zeroPrefix (bit x)) q r|  ≤  1:=by
  obtain ⟨B,C,counts⟩:=all_stage_counts hf half fx peak
  obtain ⟨α,irr,ins⟩:=inside_exists (stage_refines h)
  obtain ⟨T,_,legal⟩:=counts h α irr ins
  refine ⟨T,?_⟩
  intro p lp q lq r rh
  by_cases z:r=0
  · simp [z,subcounts]
  have rp:0<r:=by omega
  have short:r<(stage h).length:=by have:=stage_height h;omega
  have a:=legal (p-T) r rp short
  have b:=legal (q-T) r rp short
  rw [shifted_zero_counts,Nat.add_sub_of_le lp] at a
  rw [shifted_zero_counts,Nat.add_sub_of_le lq] at b
  have gap:=FareyBracket.ceil_floor_gap irr rp
  rw [abs_le];omega

#print axioms initial_farey_counts
#print axioms record_step_counts
#print axioms TraceBracket.stage_height
#print axioms all_stage_counts
#print axioms balanced_after_every_length
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

