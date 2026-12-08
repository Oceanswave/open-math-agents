import PeriodicExtremalPrefixes
import FixedPointBinaryDigits
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection Chords

open MinkowskiMidpoints MinkowskiMidpoints.Batch MinkowskiMidpoints.Batch.Cached MinkowskiMidpoints.IndexRecovery
private theorem addr33 {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x):address x 33=3610970899:=by
  let r:=(rowsR 28).headD ⟨0,0,0,0⟩
  exact fixed_prefix_from_cell (n:=28) (r:=r) (j:=121309971) (by decide +kernel) (by decide +kernel) hf half fx
private theorem small_cubes:∀h:Fin 12,0<h.val →
    (3610970899/2^(33-3*h.val))%((2^h.val)^2+2^h.val+1)≠0:=by decide +kernel

theorem initial_cube_excluded {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (side:LeftOuter f x ∨ RightOuter f x)
    {h t:ℕ} (hp:0<h) (fit:t<2^h):
    address x (3*h)≠repeatedIndex (2^h) t 0 3:=by
  by_cases big:12≤h
  · exact large_initial_cube_excluded hf win fx side big fit
  intro eq
  have xp:0≤x:=by linarith [win.1]
  have mem:=addr33 hf (show x∈Ioo (0:ℝ) (1/2) from ⟨by linarith [win.1],by linarith [win.2]⟩) fx
  have pr:=address_div (x:=x) xp (n:=33) (m:=3*h) (by omega)
  rw [mem,eq] at pr
  have val:repeatedIndex (2^h) t 0 3=t*((2^h)^2+2^h+1):=by simp [repeatedIndex];ring
  have bad:=small_cubes ⟨h,by omega⟩ hp
  change 3610970899/2^(33-3*h)%((2^h)^2+2^h+1)≠0 at bad
  exact bad (by rw [pr,val,Nat.mul_mod_left])
#print axioms initial_cube_excluded
end MinkowskiSeparation.MixedGrowth

