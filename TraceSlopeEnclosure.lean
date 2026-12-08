import UniformContactFrequency
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket Christoffel MinkowskiSeparation.ReturnGap MinkowskiSeparation.Jump
noncomputable section

structure TraceFrame where
  v:TraceBracket
  x:ℤ
  y:ℤ
  z:ℤ

def traceFrame (v:TraceBracket):TraceFrame:=
  ⟨v,christoffelTrace v.a v.m,christoffelTrace v.b v.n,christoffelTrace v.numerator v.length⟩

def fastNext (s:TraceFrame):TraceFrame:=
  if s.z.toNat^2 < 2^s.v.length then
    ⟨⟨s.v.a,s.v.m,s.v.numerator,s.v.length⟩,s.x,s.z,s.x*s.z-s.y⟩
  else
    ⟨⟨s.v.numerator,s.v.length,s.v.b,s.v.n⟩,s.z,s.y,s.y*s.z-s.x⟩

def fastFrame:ℕ→TraceFrame
  | 0=>⟨⟨1,5,1,6⟩,6,7,40⟩
  | i+1=>fastNext (fastFrame i)

theorem frame_next {v:TraceBracket} (r:Refinement v.a v.m v.b v.n):
    traceFrame v.next=fastNext (traceFrame v):=by
  let h:=r.invariants
  have mp:0 < v.m:=by have:=h.mp;omega
  have np:0 < v.n:=by have:=h.np;omega
  have len:((v.m+v.n:ℕ):ℤ)=(v.m:ℤ)+v.n:=by push_cast;rfl
  obtain ⟨d1,d2⟩:=fareyCounts h.det
  have d1':(v.a+v.b)*v.n-v.b*((v.m+v.n:ℕ):ℤ)=1:=len ▸ d1
  have d2':v.a*((v.m+v.n:ℕ):ℤ)-(v.a+v.b)*v.m=1:=len ▸ d2
  have parent:=mediant_traces h.det mp np
  have child1:=(mediant_traces d1' (by omega) np).1
  have child2:=(mediant_traces d2' mp (by omega)).1
  by_cases low_:(christoffelTrace v.numerator v.length).toNat^2 < 2^v.length
  · simp only [TraceBracket.next,TraceBracket.contracting,low_,decide_true,if_true,traceFrame,fastNext]
    congr 1
    dsimp only [TraceBracket.numerator,TraceBracket.length,christoffelTrace]
    rw [child2];exact parent.2.2
  · simp only [TraceBracket.next,TraceBracket.contracting,low_,decide_false,Bool.false_eq_true,if_false,traceFrame,fastNext]
    congr 1
    dsimp only [TraceBracket.numerator,TraceBracket.length,christoffelTrace]
    rw [child1];exact parent.2.1

theorem fast_trace_frame (i:ℕ):traceFrame (stage i)=fastFrame i:=by
  induction i with
  | zero=>
    obtain ⟨a,b,c⟩:=initial_traces
    change TraceFrame.mk ⟨1,5,1,6⟩ (christoffelTrace 1 5) (christoffelTrace 1 6) (christoffelTrace 2 11)=_
    simp only [christoffelTrace,a,b,c,fastFrame]
  | succ i ih=>change traceFrame (stage i).next=fastNext (fastFrame i);rw [frame_next (stage_refines i),ih]

theorem bounds_of_frame (i:ℕ) (b a:ℤ) (n m:ℕ)
    (coords:let v:=(fastFrame i).v
       v.b=b ∧ v.n=n ∧ v.a=a ∧ v.m=m):
    (b:ℝ)/n < traceSlope ∧ traceSlope < (a:ℝ)/m:=by
  have id:stage i=(fastFrame i).v:=congrArg TraceFrame.v (fast_trace_frame i)
  have bound:=trace_slope_strict i
  unfold low high at bound
  rwa [id,coords.1,coords.2.1,coords.2.2.1,coords.2.2.2] at bound

set_option exponentiation.threshold 5000000 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem trace_slope_enclosure:
    110175/568786 < traceSlope ∧ traceSlope < 469291/2422747:=by
  have coords:let v:=(fastFrame 36).v
       v.b=110175 ∧ v.n=568786 ∧ v.a=469291 ∧ v.m=2422747:=by decide +kernel
  exact bounds_of_frame 36 110175 469291 568786 2422747 coords

#print axioms trace_slope_enclosure
#print axioms trace_slope_irrational
#print axioms trace_slope_unique
#print axioms fixed_slope_factor_counts
#print axioms uniform_contact_frequency
#print axioms contact_prefix_frequency
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

