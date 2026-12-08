import FastRecordObstruction
import OrientedContactFrequency
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket Set OMA.S_oeis_a048820
open scoped Classical
noncomputable section

def updatedLength (v:TraceBracket):ℕ:=if v.contracting then v.n else v.m
def retainedLength (v:TraceBracket):ℕ:=if v.contracting then v.m else v.n
def newMagnitude (v:TraceBracket):ℝ:=|rate v.numerator v.length|

theorem selected_context_gap (i:ℕ):
    let v:=stage i
    let g:=bracket (stage_refines i) (trace_slope_inside i)
    g.contextSpan=updatedLength v ∧
      (if g.upperFailure then rate v.numerator v.length else -rate v.numerator v.length)=newMagnitude v:=by
  let v:=stage i
  let g:=bracket (stage_refines i) (trace_slope_inside i)
  have next_:v.next.inside traceSlope:=trace_slope_inside (i+1)
  have sign:=selected_rate_signs (i+1)
  change 0<rate v.next.a v.next.m ∧ rate v.next.b v.next.n<0 at sign
  by_cases yes:v.contracting=true
  · rw [next,if_pos yes] at next_ sign
    have side:¬g.upperFailure:=by change ¬(v.length:ℝ)*traceSlope<(v.numerator:ℝ);exact not_lt_of_gt next_.1
    change g.contextSpan=updatedLength v ∧ (if g.upperFailure then _ else _)=newMagnitude v
    simp only [FareyBracket.contextSpan,side,if_false,updatedLength,yes,if_true,newMagnitude,abs_of_neg sign.2]
    exact ⟨rfl,rfl⟩
  · rw [next,if_neg yes] at next_ sign
    have side:g.upperFailure:=next_.2
    change g.contextSpan=updatedLength v ∧ (if g.upperFailure then _ else _)=newMagnitude v
    simp only [FareyBracket.contextSpan,side,if_true,updatedLength,yes,newMagnitude,abs_of_pos sign.1]
    exact ⟨rfl,rfl⟩

theorem stage_fast_cutoff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃N:ℕ,∀i T j:ℕ,
      let v:=stage i
      let h:=6*(j+1)
      N≤T → shortCounts traceSlope (zeroPrefix (fun r=>bit x (T+r))) v.length →
      h+1 < updatedLength v → 2/(4:ℝ)^j < newMagnitude v →
      shortCounts traceSlope (zeroPrefix (fun r=>bit x (T+h+1+r))) v.next.length:=by
  obtain ⟨N,fast⟩:=fast_window_legal hf c
  refine ⟨N,?_⟩
  intro i T j v h start legal fit margin
  let s:=fun r=>bit x (T+r)
  let g:=bracket (stage_refines i) (trace_slope_inside i)
  let w:=bracket (stage_refines (i+1)) (trace_slope_inside (i+1))
  obtain ⟨span,sign⟩:=selected_context_gap i
  change g.contextSpan=updatedLength v at span
  change (if g.upperFailure then rate v.numerator v.length else -rate v.numerator v.length)=newMagnitude v at sign
  have gap:if g.upperFailure then 2/(4:ℝ)^j < rate v.numerator v.length else 2/(4:ℝ)^j < -rate v.numerator v.length:=by
    rw [←sign] at margin
    by_cases side:g.upperFailure <;> simpa only [side,if_true,if_false] using margin
  have ⟨lo,hi⟩:=trace_slope_interval
  have full (p:ℕ):mechanicalPrefix traceSlope (subcounts (zeroPrefix s) (h+1+p)) v.length:=
    fast T (h+1+p) j g (stage_refines i) trace_slope_irrational (by linarith) (by linarith) legal
      (span ▸ fit) (by omega) (by omega) gap
  have bounds:w.m≤v.length ∧ w.n≤v.length:=by
    change v.next.m≤v.length ∧ v.next.n≤v.length
    by_cases yes:v.contracting=true <;> simp [next,yes,TraceBracket.length]
  apply extend_short_counts w trace_slope_irrational bounds.1 bounds.2
  intro p d dp fit
  have base:⌊(d:ℝ)*traceSlope⌋ ≤ subcounts (zeroPrefix s) (h+1+p) d ∧ subcounts (zeroPrefix s) (h+1+p) d≤⌈(d:ℝ)*traceSlope⌉:=by
    by_cases b:d<v.length
    · exact legal (h+1+p) d dp b
    · have e:d=v.length:=by omega
      subst d;exact mechanical_total (full p)
  rw [shifted_zero_counts] at base
  rw [shifted_zero_counts,show T+h+1+p=T+(h+1+p) by omega]
  exact base

#print axioms step_magnitude
#print axioms forbidden_word_trace
#print axioms fast_window_legal
#print axioms selected_context_gap
#print axioms stage_fast_cutoff
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

