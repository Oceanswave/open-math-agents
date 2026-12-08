import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1
/-! Polynomial inequalities and the opposite parent of a Farey birth rule out the normalized first-reversal data. Credit: @Oceanswave. -/
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
def poly0 (x:ℝ):ℝ:=x^4 - 6*x^3 + 4*x^2 + 10*x + 1
theorem cert_low {x:ℝ} (lo:0≤x) (hi:x≤2):0<poly0 x:=by
  let u:ℝ:=(2-x)/(2-0)
  let v:ℝ:=(x-0)/(2-0)
  have up:0≤u:=div_nonneg (sub_nonneg.mpr hi) (by norm_num)
  have vp:0≤v:=div_nonneg (sub_nonneg.mpr lo) (by norm_num)
  have sum:u+v=1:=by dsimp [u,v];ring
  have eq:poly0 x=u^4 + 24*u^3*v + 82*u^2*v^2 + 48*u*v^3 + 5*v^4:=by dsimp [poly0,u,v];ring
  rw [eq]
  rcases lt_or_eq_of_le up with pos|zero
  · positivity
  · have y:0<v:=by linarith only [zero,sum]
    positivity
theorem cert_high {x:ℝ} (lo:(47/10)≤x):0<poly0 x:=by
  let v:ℝ:=x-(47/10)
  have vp:0≤v:=sub_nonneg.mpr lo
  have eq:poly0 x=v^4 + 64*v^3/5 + 2597*v^2/50 + 8159*v/125 + 13901/10000:=by dsimp [poly0,v];ring
  rw [eq];positivity
def poly2 (x:ℝ):ℝ:=7*x^4 - 70*x^3 + 180*x^2 - 26*x - 211
theorem cert_two {x:ℝ} (lo:2≤x) (hi:x≤3):0<poly2 x:=by
  let u:ℝ:=(3-x)/(3-2)
  let v:ℝ:=(x-2)/(3-2)
  have up:0≤u:=div_nonneg (sub_nonneg.mpr hi) (by norm_num)
  have vp:0≤v:=div_nonneg (sub_nonneg.mpr lo) (by norm_num)
  have sum:u+v=1:=by dsimp [u,v];ring
  have eq:poly2 x=9*u^4 + 114*u^3*v + 216*u^2*v^2 + 112*u*v^3 + 8*v^4:=by dsimp [poly2,u,v];ring
  rw [eq]
  rcases lt_or_eq_of_le up with pos|zero
  · positivity
  · have y:0<v:=by linarith only [zero,sum]
    positivity
def poly3 (x:ℝ):ℝ:=15*x^4 - 180*x^3 + 619*x^2 - 338*x - 896
theorem cert_three {x:ℝ} (lo:3≤x) (hi:x≤(27/7)):0<poly3 x:=by
  let u:ℝ:=((27/7)-x)/((27/7)-3)
  let v:ℝ:=(x-3)/((27/7)-3)
  have up:0≤u:=div_nonneg (sub_nonneg.mpr hi) (by norm_num)
  have vp:0≤v:=div_nonneg (sub_nonneg.mpr lo) (by norm_num)
  have sum:u+v=1:=by dsimp [u,v];ring
  have eq:poly3 x=16*u^4 + 1264*u^3*v/7 + 14964*u^2*v^2/49 + 6520*u*v^3/49 + 820*v^4/2401:=by dsimp [poly3,u,v];ring
  rw [eq]
  rcases lt_or_eq_of_le up with pos|zero
  · positivity
  · have y:0<v:=by linarith only [zero,sum]
    positivity
def poly4 (x:ℝ):ℝ:=31*x^4 - 434*x^3 + 1840*x^2 - 1614*x - 3119
theorem cert_four {x:ℝ} (lo:4≤x) (hi:x≤(47/10)):0<poly4 x:=by
  let u:ℝ:=((47/10)-x)/((47/10)-4)
  let v:ℝ:=(x-4)/((47/10)-4)
  have up:0≤u:=div_nonneg (sub_nonneg.mpr hi) (by norm_num)
  have vp:0≤v:=div_nonneg (sub_nonneg.mpr lo) (by norm_num)
  have sum:u+v=1:=by dsimp [u,v];ring
  have eq:poly4 x=25*u^4 + 247*u^3*v + 9973*u^2*v^2/25 + 89053*u*v^3/500 + 86291*v^4/10000:=by dsimp [poly4,u,v];ring
  rw [eq]
  rcases lt_or_eq_of_le up with pos|zero
  · positivity
  · have y:0<v:=by linarith only [zero,sum]
    positivity
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

def floorAt (r z H:ℝ) (j:ℕ):Prop:=1/(r-j)+1/(8*(r-j)^2)≤z+2^j*H
def ceilingAt (r z H:ℝ):Prop:=z+H/2≤1/(r+1)-1/(8*(r+1)^2)

theorem eliminated {R d A z H:ℝ} (Rp:0<R) (dp:0<d) (Ap:1≤A)
    (anchor:1/8≤z) (old:1/d+1/(8*d^2)≤z+A*H/2)
    (new_:z+H/2≤1/R-1/(8*R^2)) :
    (A-1)*R^2*d^2+A*d^2+R^2-8*(A*R*d^2-d*R^2)≤0:=by
  have up:=mul_le_mul_of_nonneg_left new_ (by linarith : 0≤A)
  have base:=mul_le_mul_of_nonneg_left anchor (sub_nonneg.mpr Ap)
  have le:1/d+1/(8*d^2)+(A-1)/8≤A*(1/R-1/(8*R^2)):=by linarith only [up,base,old]
  field_simp [Rp.ne',dp.ne'] at le
  linarith only [le]

theorem ancestor_window {r θ z H:ℝ} {u:ℕ} (θp:0<θ) (θs:θ<1) (shape:r=θ+u)
    (anchor:1/8≤z) (new_:ceilingAt r z H) (prior:∀ j≤u,floorAt r z H j):
    u=3 ∧ 27/7<r ∧ r < 4 := by
  have rp:0<r:=by linarith only [θp,shape,(Nat.cast_nonneg u : 0≤(u:ℝ))]
  have rule (j:ℕ) (ok:j≤u):
      (2^(j+1)-1)*(r+1)^2*(r-j)^2+2^(j+1)*(r-j)^2+(r+1)^2-
      8*((2:ℝ)^(j+1)*(r+1)*(r-j)^2-(r-j)*(r+1)^2)≤0:=by
    have jp:(j:ℝ)≤u:=by exact_mod_cast ok
    apply eliminated (z:=z) (H:=H) (by linarith) (by linarith) (one_le_pow₀ (by norm_num)) anchor _ new_
    have old:=prior j ok
    unfold floorAt at old
    rw [pow_succ (2:ℝ) j]
    linarith only [old]
  have P:poly0 r≤0:=by unfold poly0;have a:=rule 0 (Nat.zero_le _);norm_num at a;linarith only [a]
  have low:2<r:=lt_of_not_ge (fun l=>not_lt_of_ge P (cert_low rp.le l))
  have high:r < 47/10:=lt_of_not_ge (fun l=>not_lt_of_ge P (cert_high l))
  have two:2≤u:=by
    by_contra! h
    have c:(u:ℝ)≤1:=by exact_mod_cast (show u≤1 by omega)
    linarith only [c,shape,θs,low]
  have P2:poly2 r≤0:=by unfold poly2;have a:=rule 2 two;norm_num at a;linarith only [a]
  have above:3<r:=lt_of_not_ge (fun l=>not_lt_of_ge P2 (cert_two low.le l))
  have three:3≤u:=by
    by_contra! h
    have c:(u:ℝ)≤2:=by exact_mod_cast (show u≤2 by omega)
    linarith only [c,shape,θs,above]
  have P3:poly3 r≤0:=by unfold poly3;have a:=rule 3 three;norm_num at a;linarith only [a]
  have left:27/7<r:=lt_of_not_ge (fun l=>not_lt_of_ge P3 (cert_three above.le l))
  have back:u < 4:=by
    by_contra! four
    have P4:poly4 r≤0:=by unfold poly4;have a:=rule 4 four;norm_num at a;linarith only [a]
    have r4:(4:ℝ)≤r:=by
      have c:(4:ℝ)≤u:=by exact_mod_cast four
      linarith only [c,shape,θp]
    exact (not_lt_of_ge P4) (cert_four r4 high.le)
  have eu:u=3:=by omega
  exact ⟨eu,left,by rw [shape,eu];norm_num;linarith⟩

theorem opposite_small {s z H:ℝ} (sp:0 < s) (ss:s<1/7) (hp:0<H) (zp:0<z)
    (new_:ceilingAt (4-s) z H) (old:floorAt (4-s) z H 3):
    |s+s^2*(z-8*H)| < 1/8 := by
  unfold ceilingAt at new_
  unfold floorAt at old
  norm_num only [Nat.cast_ofNat,show (2:ℝ)^3=8 by norm_num] at old
  have a:4-s+1=5-s:=by ring
  have b:4-s-3=1-s:=by ring
  rw [a] at new_
  rw [b] at old
  have Rp:0<5-s:=by linarith
  have dp:0<1-s:=by linarith
  have small:1/(5-s)<7/34:=(div_lt_iff₀ Rp).mpr (by linarith only [ss])
  have extra:1/200≤1/(8*(5-s)^2):=by
    rw [le_div_iff₀ (by positivity : 0<8*(5-s)^2)]
    have t:0 ≤ s*(5-s):=mul_nonneg sp.le Rp.le
    nlinarith only [t,sp.le]
  have zmax:z<7/34-1/200:=by linarith only [new_,small,extra,hp]
  have hmax:H<1/2:=by linarith only [new_,small,extra,zp]
  have first:1+s≤1/(1-s):=(le_div_iff₀ dp).mpr (by nlinarith only [sq_nonneg s])
  have second:1+2*s≤1/(1-s)^2:=by
    rw [le_div_iff₀ (sq_pos_of_pos dp)]
    have h:0 ≤ s^2*(1-s):=mul_nonneg (sq_nonneg _) dp.le
    nlinarith only [h,sq_nonneg s]
  have scale:1/(8*(1-s)^2)=(1/(1-s)^2)/8:=by field_simp [dp.ne']
  rw [scale] at old
  have neg:z-8*H<0:=by linarith only [old,zmax,first,second,sp]
  have positive:0 < s+s^2*(z-8*H):=by
    have mul:=mul_lt_mul_of_pos_left (show -4<z-8*H by linarith only [hmax,zp]) (sq_pos_of_pos sp)
    nlinarith only [mul,mul_pos sp (show 0<1-4*s by linarith)]
  rw [abs_of_pos positive]
  by_cases low:s≤1/8
  · linarith only [low,mul_neg_of_pos_of_neg (sq_pos_of_pos sp) neg]
  · have stronger:z-8*H < -7/8:=by linarith only [old,zmax,first,second,lt_of_not_ge low]
    have mul:=mul_lt_mul_of_pos_left stronger (sq_pos_of_pos sp)
    nlinarith only [mul,mul_pos dp (show 0<1-7*s by linarith)]

end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

theorem no_normalized_fan (θ z H:ℝ) (u:ℕ)
    (θp:0<θ) (θs:θ<1) (anchor:1/8≤z) (hp:0<H)
    (new_:ceilingAt (θ+u) z H) (old:∀ j≤u,floorAt (θ+u) z H j)
    (opposite:1/8≤|(1-θ)+(1-θ)^2*(z-2^u*H)|):False:=by
  obtain ⟨count,l,r⟩:=ancestor_window θp θs rfl anchor new_ old
  subst u
  let e:=1-θ
  have ep:0<e:=sub_pos.mpr θs
  have es:e<1/7:=by dsimp[e];norm_num at l;linarith only [l]
  have eq:θ+(3:ℕ)=4-e:=by dsimp[e];push_cast;ring
  have prior:=old 3 le_rfl
  rw [eq] at new_ prior
  have cut:=opposite_small ep es hp (by linarith only [anchor] : 0<z) new_ prior
  exact not_lt_of_ge (by simpa only [show (2:ℝ)^3=8 by norm_num] using opposite) cut
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

open MinkowskiSeparation.MixedGrowth.Chords.BirthFan
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  rintro ⟨θ,z,H,u,θp,θs,anchor,hp,new_,old,op⟩
  exact no_normalized_fan θ z H u θp θs anchor hp new_ old op
