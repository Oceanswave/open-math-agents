import ProjectiveTailCharts
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem last_weights (n : ℕ) : weights n (2^n)=(0,1) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [pow_succ,Nat.mul_comm];simpa [weights] using ih

theorem certificate_interior {n l j k : ℕ} (cert : above n l j k) : k < 2^n := by
  obtain ⟨lj,jk,lim,_,_,g,_⟩:=cert
  apply lim.lt_of_ne
  intro eq
  rw [eq,last_weights] at g
  simp only [det,Nat.cast_one,Nat.cast_zero,mul_one,mul_zero,sub_zero] at g
  have nonneg:0 ≤ (j:ℤ)+1-l:=by omega
  have h:=mul_nonneg (mul_nonneg nonneg (show 0 ≤ ((weights n l).1:ℤ) by positivity)) (show 0 ≤ ((weights n j).1:ℤ) by positivity)
  omega

theorem chord_of_certificate {n l j k : ℕ} (cert : above n l j k) :
    ((j:ℝ)+1-l)*(projective (point n k)-projective (point n l)) <
    ((k:ℝ)-l)*(projective (point n j)-projective (point n l)) := by
  have fit:=certificate_interior cert
  obtain ⟨lj,jk,_,_,_,strict,_⟩:=cert
  let L:=weights n l;let J:=weights n j;let R:=weights n k
  let rl:=projective (point n l);let rj:=projective (point n j);let rk:=projective (point n k)
  have lf:=lj.trans (jk.trans fit)
  have jf:=jk.trans fit
  have lp:0 < (L.1:ℝ):=by exact_mod_cast first_weight_pos lf
  have jp:0 < (J.1:ℝ):=by exact_mod_cast first_weight_pos jf
  have rp:0 < (R.1:ℝ):=by exact_mod_cast first_weight_pos fit
  have W:(rj-rl)*((L.1:ℝ)*J.1)=(det L J:ℝ):=projective_difference lf jf
  have V:(rk-rl)*((L.1:ℝ)*R.1)=(det L R:ℝ):=projective_difference lf fit
  have real_:((j:ℝ)+1-l)*(det L R)*J.1 < ((k:ℝ)-l)*(det L J)*R.1:=by exact_mod_cast strict
  rw [←V,←W] at real_
  change ((j:ℝ)+1-l)*(rk-rl) < ((k:ℝ)-l)*(rj-rl)
  apply (mul_lt_mul_iff_left₀ (mul_pos lp (mul_pos jp rp))).mp
  linarith only [real_]

theorem clear_at_support {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z slope_ : ℝ}
    (zp : 0 < z) (sp : 0 < slope_) (line : Supports (ordinate f) z slope_) (nd : Nondyadic (ordinate f z))
    (n l k : ℕ) : ¬above n l (address (ordinate f z) n) k := by
  intro cert
  let x:=rayUnit z
  let y:=ordinate f z
  let j:=address y n
  let M:ℝ:=2^n
  let P:=fun i=>projective (point n i)
  have mp:0 < M:=by dsimp[M];positivity
  have dom:=rayUnit_mem zp.le
  have ub:y < 1:=by
    have h:=Orbit.increasing hf (show x∈Icc (0:ℝ) 1 from ⟨dom.1,dom.2.le⟩) (show (1:ℝ)∈Icc 0 1 by simp) dom.2.le
    rw [hf.2.2.1] at h
    exact h.lt_of_ne (by intro eq;have r:=nd 0 1;norm_num at r;exact r eq)
  have yp:0 ≤ y:=by
    have h:=Orbit.increasing hf (show (0:ℝ)∈Icc 0 1 by simp) (show x∈Icc (0:ℝ) 1 from ⟨dom.1,dom.2.le⟩) dom.1
    rw [hf.2.1] at h
    exact h
  have int_:=graph_interior hf (show x∈Icc (0:ℝ) 1 from ⟨dom.1,dom.2.le⟩) ⟨yp,ub⟩ nd n
  have jf:j < 2^n:=int_.1
  have xj:point n j < x:=int_.2.1
  have pj:P j < z:=by
    have h:=projective_strict xj dom.2
    rwa [projective_rayUnit zp.le] at h
  have fit:k < 2^n:=certificate_interior cert
  have lj:l < j:=cert.1;have jk:j < k:=cert.2.1
  let off:=M*slope_*z-M*y
  have support (i : ℕ) (bound : i < 2^n) : off+(i:ℝ) ≤ M*slope_*P i := by
    obtain ⟨v,val⟩:=mesh_value hf bound.le
    have inside:=point_lt_one bound
    have posP:0 ≤ P i:=div_nonneg v.1 (sub_pos.mpr inside).le
    have h:=line (P i) posP
    change f (rayUnit (projective (point n i)))-y ≤ slope_*(P i-z) at h
    rw [Rotation.rayUnit_projective v.1 inside,val] at h
    change (i:ℝ)/M-y ≤ _ at h
    have scale:=mul_le_mul_of_nonneg_left h mp.le
    have cancel:M*((i:ℝ)/M)=i:=by field_simp
    dsimp only [off]
    linarith only [scale,cancel]
  have dy: M*y < (j:ℝ)+1:=(cell_address yp n).2
  have central:M*slope_*P j < off+j+1:=by
    have gain:=mul_lt_mul_of_pos_left pj (mul_pos mp sp)
    dsimp only [off]
    linarith only [dy,gain]
  exact chord_excludes (projective_strict (strict_point_order lj jf.le) (point_lt_one jf))
    (projective_strict (strict_point_order jk fit.le) (point_lt_one fit))
    (support l (lj.trans jf)) (support k fit) central (chord_of_certificate cert)

#print axioms clear_at_support
end MinkowskiSeparation.MixedGrowth.Chords

