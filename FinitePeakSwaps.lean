import EventualPeakSwaps
import FiniteSwapCertificate
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Jump MinkowskiSeparation.Swaps

theorem homogeneous_difference (s:Box) (X t:ℝ) :
    swapDifference s X (X*t)=X^2*swapDifference s 1 t := by
  unfold swapDifference mass energy;ring

theorem future_coordinates {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (n k:ℕ) :
    let w:=digitsMatrix (bit x) n k
    let z:=param (cellAt x (n+k)) x
    0 < z ∧ 0 < (w.a:ℝ)+w.c*z ∧
      ((w.a:ℝ)+w.c*z)*param (cellAt x n) x=(w.b:ℝ)+w.d*z := by
  let s:=cellAt x n
  let w:=digitsMatrix (bit x) n k
  let z:=param (cellAt x (n+k)) x
  have cell:w.act s=cellAt x (n+k):=matrix_fits unit.1 n k
  have bp:0 < (cellAt x (n+k)).b:=positive .. 
  have dp:0 < (cellAt x (n+k)).d:=positive ..
  obtain ⟨_,lo,hi⟩:=fixed_interior hf unit fx nd (n+k)
  obtain ⟨zp,root⟩:=param_at_point (s:=cellAt x (n+k)) bp dp lo hi
  change 0 < z at zp
  have D:0 < (s.d:ℝ):=by exact_mod_cast positive n (address x n+1)
  have top:x < (s.c:ℝ)/s.d:=(fixed_interior hf unit fx nd n).2.2
  have inside:0 < (s.c:ℝ)-s.d*x:=by linarith only [(lt_div_iff₀ D).mp top]
  have a:0 < (w.a:ℝ):=by exact_mod_cast (matrix_scale (bit x) n k).1
  refine ⟨zp,by change 0 < (w.a:ℝ)+w.c*z;positivity,?_⟩
  exact param_transport (w:=w) (s:=s) (u:=z) zp.le (cell ▸ bp) inside (cell ▸ root)

def finiteSwapConditions (y:ℝ) : Prop :=
  ∃ T:ℕ,∀ n≥T,∀ k:ℕ,let s:=cellAt y n;let w:=digitsMatrix (bit y) (n+2) k
    (bit y n=false → bit y (n+1)=true → forbidden01 s w=false) ∧
    (bit y n=true → bit y (n+1)=false → forbidden10 s w=false)

theorem all_finite_swaps {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {y:ℝ}
    (unit:y∈Ico (0:ℝ) 1) (fy:f y=y) (nd:Nondyadic y) (actual:swapConditions y) :
    finiteSwapConditions y := by
  obtain ⟨T,all_⟩:=actual
  refine ⟨T,?_⟩
  intro n late k
  let s:=cellAt y n
  let w:=digitsMatrix (bit y) (n+2) k
  let u:=param (cellAt y (n+2+k)) y
  let z:=tailAt y n
  let X:ℝ:=w.a+w.c*u
  obtain ⟨up,xp,id⟩:=future_coordinates hf unit fy nd (n+2) k
  change 0 < u at up
  change 0 < X at xp
  change X*z=(w.b:ℝ)+w.d*u at id
  have val:swapDifference s ((w.a:ℝ)*1+w.c*u) ((w.b:ℝ)*1+w.d*u) =
      X^2*(pairMass s z-4*s.m*energy 1 z):=by
    rw [mul_one,mul_one,←id]
    change swapDifference s X (X*z)=_
    rw [homogeneous_difference,value_at_unit]
  obtain ⟨_,L,R⟩:=all_ n late
  constructor
  · intro first second
    apply (exists_allowed s w).1.mpr
    refine ⟨1,u,by norm_num,up,?_⟩
    rw [val];exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (L first second))
  · intro first second
    apply (exists_allowed s w).2.mpr
    refine ⟨1,u,by norm_num,up,?_⟩
    rw [val];exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (R first second))

#print axioms future_coordinates
#print axioms all_finite_swaps
end MinkowskiSeparation.MixedGrowth.Chords.Swap

