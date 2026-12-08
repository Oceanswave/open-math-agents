import UniformFixedSetHoles
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

private theorem spatial_seven {B D u v w:ℝ} (bp:0<B) (dp:0<D)
    (l:u*(B*(15*B+4*D))=4) (m:v*((15*B+4*D)*(4*B+15*D))=209) (r:w*((4*B+15*D)*D)=4):
    4*v≤11*u ∨ 4*v≤11*w:=by
  have L:0<B*(15*B+4*D):=by positivity
  have M:0<(15*B+4*D)*(4*B+15*D):=by positivity
  have R:0<(4*B+15*D)*D:=by positivity
  rw [(eq_div_iff L.ne').mpr l,(eq_div_iff M.ne').mpr m,(eq_div_iff R.ne').mpr r]
  simp only [←mul_div_assoc]
  rcases le_total B D with bd|db
  · left;apply (div_le_div_iff₀ M L).mpr
    nlinarith only [mul_le_mul_of_nonneg_left bd (by positivity : 0≤660*(15*B+4*D))]
  · right;apply (div_le_div_iff₀ M R).mpr
    nlinarith only [mul_le_mul_of_nonneg_left db (by positivity : 0≤660*(4*B+15*D))]

private theorem seven_shape (n i:ℕ) (fit:i < 2^n):
    let t:=fun j:ℕ=>point (n+7) (128*i+j)
    4*(t 119-t 9)≤11*(t 9-t 0) ∨ 4*(t 119-t 9)≤11*(t 128-t 119):=by
  let t:=fun j:ℕ=>point (n+7) (128*i+j)
  let B:ℝ:=(vertex n i).2
  let D:ℝ:=(vertex n (i+1)).2
  have bp:0<B:=by dsimp[B];exact_mod_cast positive n i
  have dp:0<D:=by dsimp[D];exact_mod_cast positive n (i+1)
  have i0:weights 7 0=(1,0):=by decide +kernel
  have i1:weights 7 9=(15,4):=by decide +kernel
  have i2:weights 7 119=(4,15):=by decide +kernel
  have i3:weights 7 128=(0,1):=by decide +kernel
  apply spatial_seven (B:=B) (D:=D) bp dp
  · have h:=point_coordinates (N:=7) (l:=0) (j:=9) fit (by decide) (by decide)
    dsimp only at h
    rw [vertex_coordinates n i 7 0 (by decide),vertex_coordinates n i 7 9 (by decide),i0,i1] at h
    norm_num [combine,det,add] at h
    dsimp [t,B,D]
    convert h using 1 <;> ring
  · have h:=point_coordinates (N:=7) (l:=9) (j:=119) fit (by decide) (by decide)
    dsimp only at h
    rw [vertex_coordinates n i 7 9 (by decide),vertex_coordinates n i 7 119 (by decide),i1,i2] at h
    norm_num [combine,det,add] at h
    dsimp [t,B,D]
    convert h using 1 <;> ring
  · have h:=point_coordinates (N:=7) (l:=119) (j:=128) fit (by decide) (by decide)
    dsimp only at h
    rw [vertex_coordinates n i 7 119 (by decide),vertex_coordinates n i 7 128 (by decide),i2,i3] at h
    norm_num [combine,det,add] at h
    dsimp [t,B,D]
    convert h using 1 <;> ring

private theorem seven_drift_test {u v w z h y:ℝ} (shape:4*(w-v)≤11*(v-u) ∨ 4*(w-v)≤11*(z-w)):
    341*h/3840≤|y-u| ∨ 341*h/3840≤|y+9*h/128-v| ∨
    341*h/3840≤|y+119*h/128-w| ∨ 341*h/3840≤|y+h-z|:=by
  by_contra! tiny
  obtain ⟨a,b,c,d⟩:=tiny
  obtain ⟨a1,a2⟩:=abs_lt.mp a
  obtain ⟨b1,b2⟩:=abs_lt.mp b
  obtain ⟨c1,c2⟩:=abs_lt.mp c
  obtain ⟨d1,d2⟩:=abs_lt.mp d
  rcases shape with left|right <;> linarith

theorem seven_drift_vertex {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n i:ℕ) (fit:i < 2^n):
    ∃ j:ℕ,j≤128 ∧ (341/3840:ℝ)/(2:ℝ)^n≤|f (point (n+7) (128*i+j))-point (n+7) (128*i+j)|:=by
  let t:=fun j:ℕ=>point (n+7) (128*i+j)
  let H:ℝ:=(2:ℝ)^n
  have images (j:ℕ) (cap:j≤128):f (t j)=(i:ℝ)/H+j/(128*H):=by
    have sz:128*i+j≤2^(n+7):=by rw [pow_add];norm_num;omega
    rw [(mesh_value hf sz).2,pow_add]
    change (↑(128*i+j):ℝ)/((2:ℝ)^n*2^7)=(i:ℝ)/(2:ℝ)^n+j/(128*(2:ℝ)^n)
    push_cast;ring
  have test:=seven_drift_test (u:=t 0) (v:=t 9) (w:=t 119) (z:=t 128) (y:=(i:ℝ)/H) (h:=1/H) (seven_shape n i fit)
  change ∃ j:ℕ,j≤128 ∧ (341/3840:ℝ)/H≤|f (t j)-t j|
  rw [show (341/3840:ℝ)/H=341*(1/H)/3840 by ring]
  rcases test with a|a|a|a
  · refine ⟨0,by decide,?_⟩;rw [images 0 (by decide)];simpa using a
  · refine ⟨9,by decide,?_⟩;rw [images 9 (by decide)]
    convert a using 2 <;> push_cast <;> ring
  · refine ⟨119,by decide,?_⟩;rw [images 119 (by decide)]
    convert a using 2 <;> push_cast <;> ring
  · refine ⟨128,by decide,?_⟩;rw [images 128 (by decide)]
    convert a using 2 <;> push_cast <;> ring

#print axioms seven_drift_vertex
end MinkowskiSeparation.MixedGrowth.Chords

