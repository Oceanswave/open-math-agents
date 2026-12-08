import BirthFanPeak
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
