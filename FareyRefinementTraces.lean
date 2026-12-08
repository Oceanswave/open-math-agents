import DirectedReturnIsolation
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.ReturnGap

inductive Refinement : ℤ→ℕ→ℤ→ℕ→Prop
  | initial : Refinement 1 5 1 6
  | lower {a b:ℤ} {m n:ℕ} : Refinement a m b n → Refinement (a+b) (m+n) b n
  | upper {a b:ℤ} {m n:ℕ} : Refinement a m b n → Refinement a m (a+b) (m+n)

def christoffelTrace (a:ℤ) (m:ℕ):ℤ:=trace (matrixWord (word a m))
structure TraceInvariants (a:ℤ) (m:ℕ) (b:ℤ) (n:ℕ):Prop where
  mp:5 ≤ m
  np:5 ≤ n
  anum:1 ≤ a
  bnum:1 ≤ b
  aban:a < m
  bban:b < n
  det:a*n-b*m=1
  odd:(m:ℤ)%2=1 ∨ (n:ℤ)%2=1
  x4:4 ≤ christoffelTrace a m
  y4:4 ≤ christoffelTrace b n
  zmax:max (christoffelTrace a m) (christoffelTrace b n) ≤ christoffelTrace (a+b) (m+n)
  fricke:FrickeFive (christoffelTrace a m) (christoffelTrace b n) (christoffelTrace (a+b) (m+n))
  xp:christoffelTrace a m%2=1-(m:ℤ)%2
  yp:christoffelTrace b n%2=1-(n:ℤ)%2
  zp:christoffelTrace (a+b) (m+n)%2=1-((m:ℤ)+n)%2

set_option maxHeartbeats 1500000 in
theorem child_traces {a b:ℤ} {m n:ℕ} (v:TraceInvariants a m b n):
    TraceInvariants (a+b) (m+n) b n ∧ TraceInvariants a m (a+b) (m+n):=by
  obtain ⟨mp,np,ap,bp,ab,bb,det,odd,x4,y4,zmax,fr,xp,yp,zp⟩:=v
  have mpos:0 < m:=by omega
  have npos:0 < n:=by omega
  have len:((m+n:ℕ):ℤ)=(m:ℤ)+n:=by push_cast;rfl
  obtain ⟨d1,d2⟩:=fareyCounts det
  have d1':(a+b)*n-b*((m+n:ℕ):ℤ)=1:=len ▸ d1
  have d2':a*((m+n:ℕ):ℤ)-(a+b)*m=1:=len ▸ d2
  have ht:=mediant_traces det mpos npos
  have lc:= (mediant_traces d1' (by omega) npos).1
  have uc:= (mediant_traces d2' mpos (by omega)).1
  have xval:christoffelTrace ((a+b)+b) ((m+n)+n)=christoffelTrace b n*christoffelTrace (a+b) (m+n)-christoffelTrace a m:=by
    dsimp only [christoffelTrace];rw [lc];exact ht.2.1
  have yval:christoffelTrace (a+(a+b)) (m+(m+n))=christoffelTrace a m*christoffelTrace (a+b) (m+n)-christoffelTrace b n:=by
    dsimp only [christoffelTrace];rw [uc];exact ht.2.2
  obtain ⟨f1,f2⟩:=mutateFricke fr
  obtain ⟨g1,g2⟩:=growingTraces (show 3 ≤ min (christoffelTrace a m) (christoffelTrace b n) from le_min (by omega) (by omega)) zmax
  obtain ⟨p1,p2⟩:=parityMutation odd xp yp zp
  have z4:=x4.trans ((max_le_iff.mp zmax).1)
  have ol:((m:ℤ)+n)%2=1 ∨ (n:ℤ)%2=1:=by clear * - odd;omega
  have ou:(m:ℤ)%2=1 ∨ ((m:ℤ)+n)%2=1:=by clear * - odd;omega
  constructor
  · refine ⟨by omega,np,by omega,bp,by omega,bb,d1',len ▸ ol,z4,y4,?_,?_,len ▸ zp,yp,?_⟩
    · rwa [xval]
    · rwa [xval]
    · rw [xval,len,show (m:ℤ)+n+n=m+2*n by ring];exact p1
  · refine ⟨mp,by omega,ap,by omega,ab,by omega,d2',len ▸ ou,x4,z4,?_,?_,xp,len ▸ zp,?_⟩
    · rwa [yval]
    · rwa [yval]
    · rw [yval,len,show (m:ℤ)+(m+n)=2*m+n by ring];exact p2

theorem Refinement.invariants {a b:ℤ} {m n:ℕ} (v:Refinement a m b n):TraceInvariants a m b n:=by
  induction v with
  | initial=>
    obtain ⟨x,y,z⟩:=initial_traces
    constructor <;> norm_num [christoffelTrace,FrickeFive,x,y,z]
  | lower _ ih=>exact (child_traces ih).1
  | upper _ ih=>exact (child_traces ih).2

#print axioms Refinement.invariants
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

