import RunSwitchDenominators
namespace MinkowskiSeparation.Bisection.Fourfold

theorem oriented_area (n:ℕ) (side:Bool):let s:=frame side (registers n)
    s.1*s.2.1-s.1*s.2.2.2-s.2.1*s.2.2.1=(2:ℤ)^(16+n):=by
  have h:=area_along_path n
  unfold area at h
  cases side <;> simp only [frame,Bool.false_eq_true,if_false,if_true] <;> nlinarith only [h]

private theorem endpoint_bounds {b d l h M:ℤ} (bp:0<b) (dp:0<d) (lp:0<l) (hp:0<h) (mp:0<M)
    (inv:b*d-b*h-d*l=M) (weak:b*d≤4*M) (ratio:5*b<d):
    5*b*l<3*M ∧ (26*b*l<15*M ∨ 26*d*h<15*M) ∧ (6*b≤d → 2*b*l<M):=by
  have total:d*l+b*h≤3*M:=by linarith only [inv,weak]
  have hpos:0<b*h:=mul_pos bp hp
  have stat:d*l<3*M:=by linarith only [total,hpos]
  have other:0<5*d-b:=by omega
  have geom:0<(5*d-b)*(d-5*b):=mul_pos other (sub_pos.mpr ratio)
  refine ⟨by nlinarith only [stat,mul_lt_mul_of_pos_right ratio lp],?_,?_⟩
  · by_contra! fail
    obtain ⟨one,two⟩:=fail
    have v:=mul_le_mul_of_nonneg_right one (sq_nonneg d)
    have w:=mul_le_mul_of_nonneg_right two (sq_nonneg b)
    have u:=mul_le_mul_of_nonneg_right total (show 0≤26*b*d by positivity)
    nlinarith only [v,w,u,mul_pos mp geom]
  · intro big
    nlinarith only [stat,mul_le_mul_of_nonneg_right big lp.le]

def endpointObstruction (n:ℕ) (side:Bool):Prop:=
  let v:=frame side (registers n)
  let M:ℤ:=2^(16+n)
  5*v.1*v.2.2.1<3*M ∧
    (26*v.1*v.2.2.1<15*M ∨ 26*v.2.1*v.2.2.2<15*M) ∧
    (6*v.1≤v.2.1 → 2*v.1*v.2.2.1<M)

theorem small_endpoint_at_switch {n:ℕ} {side:Bool} (small:¬strong n) (ratio:unbalanced (registers n) side):
    endpointObstruction n side:=by
  obtain ⟨bp,dp,lp,hp⟩:=frame_pos n side
  apply endpoint_bounds bp dp lp hp (by positivity) (oriented_area n side)
  · have ns: pathArea n≤4*2^(16+n):=le_of_not_gt small
    have z:denProduct n ≤ 4*(2:ℤ)^(16+n):=by rw [←area_cast];exact_mod_cast ns
    unfold denProduct at z
    cases side <;> simp only [frame,Bool.false_eq_true,if_false,if_true] <;> nlinarith only [z]
  · cases side <;> exact ratio

#print axioms small_endpoint_at_switch
end MinkowskiSeparation.Bisection.Fourfold

