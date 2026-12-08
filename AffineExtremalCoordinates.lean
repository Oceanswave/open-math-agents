import AllSupportOrdinates
import SupportedCutoffCriterion
import ContactBadApproximation
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
open scoped Topology

theorem interior_ordinate {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    f x∈Ioo (0:ℝ) 1 := by
  have dom:x∈Icc (0:ℝ) 1:=⟨hx.1.le,hx.2.le⟩
  have l:=Orbit.increasing hf (show (0:ℝ)∈Icc (0:ℝ) 1 by simp) dom hx.1.le
  have r:=Orbit.increasing hf dom (show (1:ℝ)∈Icc (0:ℝ) 1 by simp) hx.2.le
  rw [hf.2.1] at l
  rw [hf.2.2.1] at r
  constructor
  · apply l.lt_of_ne;intro eq
    have h:=Orbit.dyadic_fiber hf dom 0 0 (by simpa using eq.symm)
    norm_num [point,vertex] at h
    exact hx.1.ne' h
  · apply r.lt_of_ne;intro eq
    have h:=Orbit.dyadic_fiber hf dom 0 1 (by simpa using eq)
    norm_num [point,vertex] at h
    exact hx.2.ne h

theorem affine_max_nondyadic {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x A : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (ap : 0 < A) (peak : IsLocalMax (fun t=>f t-A*t) x) : Nondyadic (f x) := by
  intro n j val
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {t : ℝ | f t-A*t ≤ f x-A*x}∈𝓝 x from peak)
  have h:=interior_ordinate hf hx
  rw [val] at h
  have mp:0 < (2:ℝ)^n:=by positivity
  have pos:0 < j:=by exact_mod_cast (div_pos_iff_of_pos_right mp).mp h.1
  have bound:j ≤ 2^n:=by exact_mod_cast (div_le_one mp).mp h.2.le
  have where_:=Orbit.dyadic_fiber hf ⟨hx.1.le,hx.2.le⟩ n j val
  let i:=j-1
  have id:i+1=j:=by dsimp[i];omega
  obtain ⟨u,_,ux,near,small⟩:=vertex_left_secant hf (n:=n) (i:=i) (id ▸ bound) ap dp
  rw [id,←where_] at ux near small
  have b:u∈Metric.ball x δ:=by rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr ux)];linarith only [near]
  have v:=ball b
  change f u-A*u ≤ f x-A*x at v
  linarith only [small,v]

theorem affine_max_suffix {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x A : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (ap : 0 < A) (peak : IsLocalMax (fun t=>f t-A*t) x) :
    ∃ m : ℕ,∃ z P : ℝ,0 < z ∧ 0 < P ∧ Supports (ordinate f) z P ∧ ordinate f z=suffixValue (f x) m := by
  have y:=interior_ordinate hf hx
  have nd:=affine_max_nondyadic hf hx ap peak
  have dom:x∈Icc (0:ℝ) 1:=⟨hx.1.le,hx.2.le⟩
  have unit:f x∈Ico (0:ℝ) 1:=⟨y.1.le,y.2⟩
  obtain ⟨m,next⟩:=graph_affine_chart hf dom unit nd ap.le peak
  let i:=address (f x) m
  let s:=mesh m i
  let z:=param s x
  obtain ⟨zp,back,line⟩:=next m le_rfl
  have fit:i < 2^m:=(graph_interior hf dom unit nd m).1
  have b:0 < (s.b:ℝ):=by change 0 < ((vertex m i).2:ℝ);exact_mod_cast positive m i
  have pp:0 < A*slope s z:=by
    have M:0 < (s.m:ℝ):=by change 0 < ((2^m:ℕ):ℝ);positivity
    change 0 < z at zp
    unfold slope weight;positivity
  refine ⟨m,z,A*slope s z,zp,pp,line,?_⟩
  have eq:(s.m:ℝ)*f (ray s z)=s.j+ordinate f z:=
    Chart.mesh_conjugacy m i fit f hf 1 z (by norm_num) zp.le (by linarith only [zp])
  change ray s z=x at back
  rw [back] at eq
  change ((2^m:ℕ):ℝ)*f x=(address (f x) m:ℝ)+ordinate f z at eq
  push_cast at eq
  unfold suffixValue;linarith only [eq]

theorem suffix_bit {y : ℝ} (yp : 0 ≤ y) (m n : ℕ) : bit (suffixValue y m) n=bit y (m+n) := by
  change decide (address (suffixValue y m) (n+1)≠2*address (suffixValue y m) n)=_
  rw [suffix_shift yp,suffix_shift yp,block.eq_2]
  cases b:bit y (m+n) <;> simp

theorem affine_max_bad_abscissa {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x A : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (ap : 0 < A) (peak : IsLocalMax (fun t=>f t-A*t) x) : BadlyApproximable x := by
  have y:=interior_ordinate hf hx
  have nd:=affine_max_nondyadic hf hx ap peak
  obtain ⟨m,z,P,zp,pp,line,val⟩:=affine_max_suffix hf hx ap peak
  obtain ⟨T,windows⟩:=Rotation.supported_thick_tail hf zp pp line (nondyadic_at_support hf zp pp line)
  apply graph_bad_of_mix hf hx ⟨y.1.le,y.2⟩ nd (B:=m+T+8)
  intro a v
  obtain ⟨j,l,h,b⟩:=windows (a+T) (by omega) v
  rw [val,suffix_bit y.1.le] at b
  exact ⟨m+j,by omega,by omega,b⟩

theorem affine_max_irrational_ordinate {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x A : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (ap : 0 < A) (peak : IsLocalMax (fun t=>f t-A*t) x) : Irrational (f x) := by
  obtain ⟨m,z,P,zp,pp,line,val⟩:=affine_max_suffix hf hx ap peak
  rintro ⟨r,eq⟩
  apply irrational_at_support hf zp pp line
  refine ⟨(2:ℚ)^m*r-address (f x) m,?_⟩
  rw [val];unfold suffixValue
  push_cast;rw [eq]

#print axioms affine_max_suffix
#print axioms affine_max_bad_abscissa
#print axioms affine_max_irrational_ordinate
end MinkowskiSeparation.MixedGrowth.Chords

