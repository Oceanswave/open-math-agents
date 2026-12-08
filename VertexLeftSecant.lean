import MeshFanFlatness
import ProjectiveMeshChord
import ExcursionRationalContacts
open private MinkowskiLocalSlopes.Mesh.Orbit.inherited MinkowskiLocalSlopes.Mesh.Orbit.narrow from DyadicFiber
open private MinkowskiSeparation.Bisection.Excursion.sq_le_pow from ExcursionRationalContacts
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Bisection.Fourfold Set

theorem vertex_left_secant {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n i : ℕ}
    (fit : i+1 ≤ 2^n) {P δ : ℝ} (pp : 0 < P) (dp : 0 < δ) :
    ∃ u : ℝ,0 ≤ u ∧ u < point n (i+1) ∧ point n (i+1)-u < δ ∧
      f (point n (i+1))-f u < P*(point n (i+1)-u) := by
  let b:ℝ:=den n i
  let q:ℝ:=den n (i+1)
  have bp:0 < b:=by change 0 < ((vertex n i).2:ℝ);exact_mod_cast positive n i
  have qp:0 < q:=by change 0 < ((vertex n (i+1)).2:ℝ);exact_mod_cast positive n (i+1)
  obtain ⟨k,hk⟩:=exists_nat_gt (max ((q*b+q^2)/P) (1/δ))
  let t:=k+4
  have t4:4 ≤ t:=by omega
  have tk:(k:ℝ) ≤ t:=by exact_mod_cast (by omega : k ≤ t)
  have t1:(1:ℝ) ≤ t:=by exact_mod_cast (by omega : 1 ≤ t)
  have far:(q*b+q^2)/P < (t:ℝ):=((le_max_left _ _).trans_lt hk).trans_le tk
  have large:1/δ < (t:ℝ):=((le_max_right _ _).trans_lt hk).trans_le tk
  let J:=2^t*(i+1)
  let m:=n+t
  have jp:0 < J:=Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have bound:J ≤ 2^m:=by change 2^t*(i+1) ≤ 2^(n+t);rw [pow_add 2 n t,mul_comm (2^n)];exact Nat.mul_le_mul_left _ fit
  have last:J-1+1=J:=by omega
  have left:J-1 < 2^m:=by omega
  have mid:point m J=point n (i+1):=MinkowskiLocalSlopes.Mesh.Orbit.inherited .. 
  have dy:f (point m J)-f (point m (J-1))=1/(2:ℝ)^m:=by
    rw [(mesh_value hf bound).2,(mesh_value hf left.le).2, ←sub_div]
    have e:(J:ℝ)-((J-1:ℕ):ℝ)=1:=by rw [Nat.cast_sub (by omega : 1 ≤ J)];push_cast;ring
    rw [e]
  have lens:=fan_dens n i t
  have leftden:den m (J-1)=den n i+t*den n (i+1):=lens.1
  have center:den m J=den n (i+1):=lens.2.1
  have w:=width m (J-1) left
  rw [last] at w
  change point m J-point m (J-1)=1/((den m (J-1):ℝ)*den m J) at w
  rw [leftden,center] at w
  push_cast at w
  change point m J-point m (J-1)=1/((b+(t:ℝ)*q)*q) at w
  have gain:(b+(t:ℝ)*q)*q < P*(2:ℝ)^m:=by
    have sq:(t:ℝ)^2 ≤ (2:ℝ)^t:=by exact_mod_cast MinkowskiSeparation.Bisection.Excursion.sq_le_pow t t4
    have growth:(2:ℝ)^t ≤ (2:ℝ)^m:=pow_le_pow_right₀ (by norm_num) (by dsimp[m];omega)
    have hi:=mul_lt_mul_of_pos_right ((div_lt_iff₀ pp).mp far) (zero_lt_one.trans_le t1)
    have lo:=mul_le_mul_of_nonneg_right t1 (mul_nonneg qp.le bp.le)
    have cap:=mul_le_mul_of_nonneg_left (sq.trans growth) pp.le
    nlinarith only [hi,lo,cap]
  refine ⟨point m (J-1),by unfold point;positivity,?_,?_,?_⟩
  · rw [←mid]
    exact strict_point_order (by omega : J-1 < J) bound
  · rw [←mid]
    have h:=MinkowskiLocalSlopes.Mesh.Orbit.narrow m (J-1) left
    rw [last] at h
    apply h.trans_lt
    apply (div_lt_iff₀ (by positivity)).mpr
    have cmp:(t:ℝ) ≤ m:=by exact_mod_cast (by dsimp[m];omega : t ≤ m)
    nlinarith only [(div_lt_iff₀ dp).mp large,mul_le_mul_of_nonneg_right cmp dp.le,dp]
  · rw [←mid,dy,w,mul_one_div]
    exact (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [gain])

#print axioms vertex_left_secant
end MinkowskiSeparation.MixedGrowth.Chords

