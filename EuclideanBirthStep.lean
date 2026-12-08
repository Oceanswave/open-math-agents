import BalancedBirthCoordinates
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth

private theorem lower_central {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {u v : ℝ}
    (vp : 0<v) (ord : v≤u) : |2*f (v/(u+v))-1|=f ((u-v)/u) := by
  have up:=vp.trans_le ord
  have hp:0<u+v:=by positivity
  let t:=v/u
  have fit:t∈Icc (0:ℝ) 1:=⟨by dsimp[t];positivity,(div_le_one up).mpr ord⟩
  have low:=hf.2.2.2.2 t fit
  have symm:=hf.2.2.2.1 t fit
  have e:t/(1+t)=v/(u+v):=by dsimp[t];field_simp [up.ne',hp.ne']
  have g:1-t=(u-v)/u:=by dsimp[t];field_simp
  rw [e] at low
  rw [g] at symm
  have bound:=Orbit.increasing hf fit (show (1:ℝ)∈Icc (0:ℝ) 1 by constructor <;> norm_num) fit.2
  rw [hf.2.2.1] at bound
  rw [abs_of_nonpos (by linarith : 2*f (v/(u+v))-1≤0)]
  linarith

theorem central_normal_form {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {u v : ℝ}
    (up : 0<u) (vp : 0<v) : |2*f (v/(u+v))-1|=f (|u-v|/max u v) := by
  by_cases ord:v≤u
  · rw [abs_of_nonneg (sub_nonneg.mpr ord),max_eq_left ord]
    exact lower_central hf vp ord
  · have uv:u≤v:=by linarith
    rw [abs_of_nonpos (sub_nonpos.mpr uv),max_eq_right uv,neg_sub]
    have sum:0<v+u:=by positivity
    have fit:u/(v+u)∈Icc (0:ℝ) 1:=⟨by positivity,(div_le_one sum).mpr (by linarith)⟩
    have symm:=hf.2.2.2.1 _ fit
    have e:1-u/(v+u)=v/(u+v):=by field_simp [sum.ne',show u+v≠0 by positivity];ring
    rw [e] at symm
    have opposite:2*f (v/(u+v))-1= -(2*f (u/(v+u))-1):=by linarith
    rw [opposite,abs_neg];exact lower_central hf up uv

theorem exact_balanced_step {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n i : ℕ}
    (fit : i<2^n) (lp : 0<leftWeight n i) (rp : 0<rightWeight n i) :
    let u:ℝ:=leftWeight n i
    let v:ℝ:=rightWeight n i
    (2:ℝ)^(n+1)*|f (((2*i+1:ℕ):ℝ)/2^(n+1))-((2*i+1:ℕ):ℝ)/2^(n+1)|=f (|u-v|/max u v) := by
  let a:ℝ:=(vertex n i).1
  let b:ℝ:=(vertex n i).2
  let c:ℝ:=(vertex n (i+1)).1
  let d:ℝ:=(vertex n (i+1)).2
  let M:ℝ:=2^(n+1)
  let J:ℝ:=2*i+1
  let u:ℝ:=leftWeight n i
  let v:ℝ:=rightWeight n i
  have up:0<u:=by dsimp only [u];exact_mod_cast lp
  have vp:0<v:=by dsimp only [v];exact_mod_cast rp
  have formU:u=M*c-J*d:=by dsimp [u,M,c,J,d,leftWeight];push_cast;rfl
  have formV:v=J*b-M*a:=by dsimp [v,J,b,M,a,rightWeight];push_cast;rfl
  have unit:b*c=a*d+1:=by dsimp only [a,b,c,d];exact_mod_cast oriented n i fit
  have denom:b*u+d*v=M:=by rw [formU,formV];linear_combination M*unit
  have numer:a*u+c*v=J:=by rw [formU,formV];linear_combination J*unit
  have chart:=Chart.mesh_conjugacy n i fit f hf u v up.le vp.le (by positivity)
  change ((2^n:ℕ):ℝ)*f ((a*u+c*v)/(b*u+d*v))=i+f (v/(u+v)) at chart
  rw [numer,denom] at chart
  push_cast at chart
  have e:M*(f (J/M)-J/M)=2*f (v/(u+v))-1:=by
    have pos:0<M:=by dsimp [M];positivity
    rw [mul_sub, mul_div_cancel₀ J pos.ne']
    dsimp only [M,J] at chart ⊢
    rw [pow_succ] at chart ⊢;linarith only [chart]
  have absEq:=congrArg abs e
  rw [abs_mul,abs_of_pos (by dsimp [M];positivity : 0<M)] at absEq
  dsimp only
  push_cast
  exact absEq.trans (central_normal_form hf up vp)

#print axioms central_normal_form
#print axioms exact_balanced_step
end MinkowskiSeparation.Stern

