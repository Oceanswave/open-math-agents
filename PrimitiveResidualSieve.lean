import PrimitiveReversalPacket
import Mathlib.Data.Nat.Log
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

def lowerBand (wide:Bool):ℚ:=if wide then 13981/16384 else 13971/16384
def upperBand (wide:Bool):ℚ:=if wide then 6993/8192 else 13973/16384
def indexCode (wide:Bool):ℕ:=if wide then 2113 else 1089
def indexMod (wide:Bool):ℕ:=if wide then 4096 else 16384
def primitiveRows (wide:Bool) (r e N:ℕ):Bool:=
  (fanTable (49/400) 4 false false (lowerBand wide) (upperBand wide)).all
    (fun v=>decide (v.d*N≤v.a*(r*e:ℕ)+v.b*(r*r:ℕ)))

def primitiveCandidate (wide:Bool) (r:ℕ):Bool:=
  let e:=indexCode wide*r%indexMod wide
  (39*r<400*e && 400*e<41*r) &&
    (let N:=2^((r*r).log2)
     (121*N<100*r*r && 50*r*r<63*N) && (e.gcd r==1 && primitiveRows wide r e N))

def primitiveSweep (r:ℕ):Bool:=
  (r≥36133 || r%2==0) || !(primitiveCandidate false r || primitiveCandidate true r)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_primitive_sweep :
    (List.range 283).all (fun block=>(List.range 128).all (fun d=>primitiveSweep (block*128+d)))=true:=by
  decide +kernel

theorem no_primitive_candidate {r:ℕ} (cap:r<36133) (odd:Odd r) (w:Bool):primitiveCandidate w r=false:=by
  have block:r/128<283:=by omega
  have d:r%128<128:=Nat.mod_lt _ (by decide)
  have C:=List.all_eq_true.mp (List.all_eq_true.mp checked_primitive_sweep _ (List.mem_range.mpr block)) _ (List.mem_range.mpr d)
  have pos:r/128*128+r%128=r:=by omega
  rw [pos] at C
  obtain ⟨i,I⟩:=odd
  have par:r%2=1:=by omega
  simp [primitiveSweep,cap.not_ge,par] at C
  cases w
  · exact C.1
  · exact C.2

theorem primitiveRows_sound {w:Bool} {r e k:ℕ}
    (H:admissibleRows (lowerBand w) (upperBand w) ((r:ℝ)*e/2^k) ((r:ℝ)^2/2^k)):
    primitiveRows w r e (2^k)=true:=by
  apply List.all_eq_true.mpr
  intro v mem
  apply decide_eq_true
  have bound:=H v mem
  unfold Inequality.holds at bound
  have P:0<(2:ℝ)^k:=by positivity
  have B:=mul_le_mul_of_nonneg_right bound P.le
  have normal: (v.d:ℝ)*2^k ≤ v.a*((r:ℝ)*e)+v.b*((r:ℝ)*r):=by
    calc
      _ ≤ (v.a*((r:ℝ)*e/2^k)+v.b*((r:ℝ)^2/2^k))*2^k:=B
      _ = _ := by field_simp <;> ring
  exact_mod_cast normal
#print axioms no_primitive_candidate
#print axioms primitiveRows_sound
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
