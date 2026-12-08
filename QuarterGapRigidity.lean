import FareyChordCoordinates
import RationalOnlySignedCovers
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem quarter_gap_comparison {B D u v w:ℝ} (bp:0<B) (dp:0<D)
    (left:u*(B*(2*B+D))=1) (mid:v*((2*B+D)*(B+2*D))=3) (right:w*((B+2*D)*D)=1):
    v≤u ∨ v≤w:=by
  have L:0<B*(2*B+D):=by positivity
  have M:0<(2*B+D)*(B+2*D):=by positivity
  have R:0<(B+2*D)*D:=by positivity
  rw [(eq_div_iff L.ne').mpr left,(eq_div_iff M.ne').mpr mid,(eq_div_iff R.ne').mpr right]
  rcases le_total B D with bd|db
  · left;apply (div_le_div_iff₀ M L).mpr
    nlinarith only [mul_le_mul_of_nonneg_left bd (by positivity : 0≤2*(2*B+D))]
  · right;apply (div_le_div_iff₀ M R).mpr
    nlinarith only [mul_le_mul_of_nonneg_left db (by positivity : 0≤2*(B+2*D))]

theorem quarter_spatial_shape (n i:ℕ) (fit:i < 2^n):
    let t:=fun j:ℕ=>point (n+2) (4*i+j)
    t 3-t 1≤t 1-t 0 ∨ t 3-t 1≤t 4-t 3:=by
  let t:=fun j:ℕ=>point (n+2) (4*i+j)
  let B:ℝ:=(vertex n i).2
  let D:ℝ:=(vertex n (i+1)).2
  have bp:0<B:=by dsimp[B];exact_mod_cast positive n i
  have dp:0<D:=by dsimp[D];exact_mod_cast positive n (i+1)
  apply quarter_gap_comparison (B:=B) (D:=D) bp dp
  · have h:=point_coordinates (N:=2) (l:=0) (j:=1) fit (by decide) (by decide)
    dsimp only at h
    rw [vertex_coordinates n i 2 0 (by decide),vertex_coordinates n i 2 1 (by decide)] at h
    norm_num [weights,combine,det,add] at h
    dsimp [t,B,D]
    convert h using 1 <;> ring
  · have h:=point_coordinates (N:=2) (l:=1) (j:=3) fit (by decide) (by decide)
    dsimp only at h
    rw [vertex_coordinates n i 2 1 (by decide),vertex_coordinates n i 2 3 (by decide)] at h
    norm_num [weights,combine,det,add] at h
    dsimp [t,B,D]
    convert h using 1 <;> ring
  · have h:=point_coordinates (N:=2) (l:=3) (j:=4) fit (by decide) (by decide)
    dsimp only at h
    rw [vertex_coordinates n i 2 3 (by decide),vertex_coordinates n i 2 4 (by decide)] at h
    norm_num [weights,combine,det,add] at h
    dsimp [t,B,D]
    convert h using 1 <;> ring

theorem quarter_drift_test {u v w z h y:ℝ} (pos:0<h) (shape:w-v≤v-u ∨ w-v≤z-w):
    h/16≤|y-u| ∨ h/16≤|y+h/4-v| ∨ h/16≤|y+3*h/4-w| ∨ h/16≤|y+h-z|:=by
  by_contra! tiny
  obtain ⟨a,b,c,d⟩:=tiny
  obtain ⟨a1,a2⟩:=abs_lt.mp a
  obtain ⟨b1,b2⟩:=abs_lt.mp b
  obtain ⟨c1,c2⟩:=abs_lt.mp c
  obtain ⟨d1,d2⟩:=abs_lt.mp d
  rcases shape with left|right <;> linarith

#print axioms quarter_gap_comparison
#print axioms quarter_spatial_shape
#print axioms quarter_drift_test
end MinkowskiSeparation.MixedGrowth.Chords

