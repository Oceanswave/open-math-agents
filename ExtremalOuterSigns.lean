import OuterCellArea
import ExtremalExponent
open private MinkowskiLocalSlopes.Mesh.Orbit.between MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs from OrbitBracket
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

def LeftOuter (f:ℝ→ℝ) (x:ℝ):Prop:=∀ y∈Ioo (5/12:ℝ) x,f y<y
def RightOuter (f:ℝ→ℝ) (x:ℝ):Prop:=∀ y∈Ioo x (3/7:ℝ),y<f y

theorem extremal_outer {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ∃ l u:ℝ,l∈Ioo (5/12:ℝ) (3/7) ∧ u∈Ioo (5/12:ℝ) (3/7) ∧ f l=l ∧ f u=u ∧
      LeftOuter f l ∧ RightOuter f u ∧ ∀ x∈Icc (5/12:ℝ) (3/7),f x=x → l≤x ∧ x≤u:=by
  obtain ⟨l,u,wl,wu,fl,fu,_,_,bound⟩:=extremal_exponents hf
  obtain ⟨a,b⟩:=MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf
  refine ⟨l,u,wl,wu,fl,fu,?_,?_,bound⟩
  · rintro y ⟨ay,yl⟩
    by_contra! bad
    obtain ⟨z,hz,fz⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf (by norm_num) (by linarith [wl.2]) ay.le a.le bad
    exact (not_le_of_gt yl) ((bound z ⟨hz.1,hz.2.trans (yl.trans wl.2).le⟩ fz).1.trans hz.2)
  · rintro y ⟨uy,yb⟩
    by_contra! bad
    obtain ⟨z,hz,fz⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf (by linarith [wu.1]) (by norm_num) yb.le bad b.le
    exact (not_le_of_gt uy) (hz.1.trans (bound z ⟨(wu.1.trans uy).le.trans hz.1,hz.2⟩ fz).2)

theorem outer_indices {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) {n:ℕ} (large:16≤n):
    let i:=address x n; (0 < i) ∧ i+2≤2^n ∧ (5/12:ℝ) < ((i:ℝ)-1)/2^n ∧ ((i:ℝ)+2)/2^n < 3/7:=by
  obtain ⟨l,r⟩:=Bisection.mem_cell.mp (lower_seed hf half fx)
  norm_num [CenterGrowth.Located] at l r
  have P:(65536:ℝ)≤2^n:=by
    simpa only [show (2:ℝ)^16=65536 by norm_num] using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) large)
  have pp:0<(2:ℝ)^n:=by positivity
  let i:=address x n
  obtain ⟨L,R⟩:=cell_address half.1.le n
  change (i:ℝ)≤(2:ℝ)^n*x at L
  change (2:ℝ)^n*x<(i:ℝ)+1 at R
  have xl:5/12+(1/1000:ℝ)≤x:=by linarith only [l]
  have xr:x+(1/1000:ℝ)≤3/7:=by linarith only [r]
  have le:(5/12:ℝ)*2^n<(i:ℝ)-1:=by nlinarith only [mul_le_mul_of_nonneg_left xl pp.le,P,R]
  have ge:(i:ℝ)+2<(3/7:ℝ)*2^n:=by nlinarith only [mul_le_mul_of_nonneg_left xr pp.le,P,L]
  refine ⟨?_,?_,(lt_div_iff₀ pp).mpr le,(div_lt_iff₀ pp).mpr ge⟩
  · exact_mod_cast (by linarith only [le,pp] : (0:ℝ) < i)
  · exact_mod_cast (by linarith only [ge,pp] : (i:ℝ)+2≤2^n)

theorem leftSignAt {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (side:LeftOuter f x) {n j:ℕ} (sz:j≤2^n)
    (ltx:(j:ℝ)/2^n<x) (above:5/12<(j:ℝ)/2^n):j*den n j≤2^n*(vertex n j).1:=by
  obtain ⟨dom,ev⟩:=mesh_value hf sz
  have xdom:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have lo:5/12<point n j:=by
    by_contra! no
    have step:=Orbit.increasing hf dom (by norm_num : (5/12:ℝ)∈Icc 0 1) no
    rw [ev] at step
    linarith only [step,above,(MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf).1]
  have hi:point n j<x:=by
    by_contra! no
    have step:=Orbit.increasing hf xdom dom no
    rw [fx,ev] at step
    exact (not_le_of_gt ltx) step
  have sign:=side _ ⟨lo,hi⟩
  rw [ev] at sign
  have h: (j:ℝ)*(vertex n j).2≤2^n*(vertex n j).1:=by
    simpa only [mul_comm ((vertex n j).1:ℝ)] using
      (div_le_div_iff₀ (by positivity : 0<(2:ℝ)^n) (by exact_mod_cast positive n j : (0:ℝ)<(vertex n j).2)).mp sign.le
  unfold den;exact_mod_cast h

theorem rightSignAt {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (side:RightOuter f x) {n j:ℕ} (sz:j≤2^n)
    (gtx:x<(j:ℝ)/2^n) (below:(j:ℝ)/2^n<3/7):2^n*(vertex n j).1≤j*den n j:=by
  obtain ⟨dom,ev⟩:=mesh_value hf sz
  have xdom:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have hi:point n j<3/7:=by
    by_contra! no
    have step:=Orbit.increasing hf (by norm_num : (3/7:ℝ)∈Icc 0 1) dom no
    rw [ev] at step
    linarith only [step,below,(MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf).2]
  have lo:x<point n j:=by
    by_contra! no
    have step:=Orbit.increasing hf dom xdom no
    rw [fx,ev] at step
    exact (not_le_of_gt gtx) step
  have sign:=side _ ⟨lo,hi⟩
  rw [ev] at sign
  have h: (2:ℝ)^n*(vertex n j).1≤j*(vertex n j).2:=by
    simpa only [mul_comm ((vertex n j).1:ℝ)] using
      (div_le_div_iff₀ (by exact_mod_cast positive n j : (0:ℝ)<(vertex n j).2) (by positivity : 0<(2:ℝ)^n)).mp sign.le
  unfold den;exact_mod_cast h
#print axioms extremal_outer
#print axioms outer_indices
end MinkowskiSeparation.MixedGrowth

