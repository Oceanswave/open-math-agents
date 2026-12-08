import Mathlib
namespace MinkowskiSeparation.SupportingSlope
open Set

def UpperLine (F:ℝ→ℝ) (z p:ℝ):Prop:=∀ v:ℝ,0≤v → F v-F z≤p*(v-z)

theorem ordered {F:ℝ→ℝ} {z u p q:ℝ} (zp:0≤z) (up:0≤u) (less:z < u)
    (left:UpperLine F z p) (right:UpperLine F u q):q≤p:=by
  by_contra! contrary
  have a:=left u up
  have b:=right z zp
  have gt:=mul_lt_mul_of_pos_right contrary (sub_pos.mpr less)
  linarith only [a,b,gt]

theorem no_uniform_corners {F:ℝ→ℝ} {z low high:ℕ→ℝ} {δ C:ℝ}
    (inj:Function.Injective z) (pos:∀i,0≤z i) (lp:∀i,0≤low i)
    (dp:0 < δ) (gap:∀i,low i+δ≤high i) (bounded:∀i,low i≤C)
    (one:∀i,UpperLine F (z i) (low i)) (two:∀i,UpperLine F (z i) (high i)):False:=by
  let bin (i:ℕ):Fin (⌊C/δ⌋₊+1):=⟨⌊low i/δ⌋₊,Nat.lt_succ_of_le (Nat.floor_le_floor
    (div_le_div_of_nonneg_right (bounded i) dp.le))⟩
  obtain ⟨i,j,ij,same⟩:=Finite.exists_ne_map_eq_of_infinite bin
  have eq:⌊low i/δ⌋₊=⌊low j/δ⌋₊:=congrArg Fin.val same
  have narrow (i j:ℕ) (h:⌊low i/δ⌋₊=⌊low j/δ⌋₊):low i < low j+δ:=by
    have a:=Nat.lt_floor_add_one (low i/δ)
    rw [h] at a
    have b:=Nat.floor_le (div_nonneg (lp j) dp.le)
    have q:low i/δ < (low j+δ)/δ:=by rw [add_div,div_self dp.ne'];linarith only [a,b]
    exact (div_lt_div_iff_of_pos_right dp).mp q
  have ne:z i≠z j:=fun h=>ij (inj h)
  rcases lt_or_gt_of_ne ne with lt|gt
  · have cmp:=ordered (pos i) (pos j) lt (one i) (two j)
    linarith only [cmp,gap j,narrow i j eq]
  · have cmp:=ordered (pos j) (pos i) gt (one j) (two i)
    linarith only [cmp,gap i,narrow j i eq.symm]

theorem unique_supported_scale {F:ℝ→ℝ} {z gain:ℕ→ℝ} {A B c C:ℝ}
    (inj:Function.Injective z) (zp:∀i,0≤z i) (cp:0 < c) (ap:0 < A)
    (low:∀i,c≤A*gain i) (upper:∀i,A*gain i≤C)
    (one:∀i,UpperLine F (z i) (A*gain i)) (two:∀i,UpperLine F (z i) (B*gain i)):
    B≤A:=by
  by_contra! bigger
  have diff:0 < (B-A)*(c/A):=mul_pos (sub_pos.mpr bigger) (div_pos cp ap)
  apply no_uniform_corners (low:=fun i=>A*gain i) (high:=fun i=>B*gain i)
    inj zp (fun i=>cp.le.trans (low i)) diff _ upper one two
  intro i
  have lo:c/A≤gain i:=(div_le_iff₀ ap).mpr (by simpa only [mul_comm] using low i)
  have result:=mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr bigger.le)
  linarith only [result]

#print axioms ordered
#print axioms no_uniform_corners
#print axioms unique_supported_scale
end MinkowskiSeparation.SupportingSlope

