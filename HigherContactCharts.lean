import FourthPowerFan
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set

structure FineChart (f:ℝ→ℝ) (x:ℝ) extends FlatChart f x where
  fine:|x-(p:ℝ)/q| < 1/(8*(q:ℝ)^4)

noncomputable def FineChart.width {f:ℝ→ℝ} {x:ℝ} (c:FineChart f x):ℝ:=1/(c.q:ℝ)^4

theorem FineChart.width_pos {f:ℝ→ℝ} {x:ℝ} (c:FineChart f x):0 < c.width:=by
  have q:0 < (c.q:ℝ):=by exact_mod_cast c.pp.trans c.pq
  dsimp [width];positivity

theorem refine_flat_chart {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (a:FlatChart f x):∃ b:FineChart f x,a.q < b.q ∧
    ∀ m:ℕ,8*m+10 ≤ a.q → |x-(a.p:ℝ)/a.q| < 1/(a.q:ℝ)^4 →
    ∀ y∈Icc (0:ℝ) 1,|y-x| ≤ 1/(a.q:ℝ)^4 → |f y-x| ≤ (1/(b.q:ℝ))*b.width^m:=by
  let r:ℝ:=(a.p:ℝ)/a.q
  have q2:(2:ℝ)≤a.q:=by exact_mod_cast (show 2≤a.q by have i:=a.pp;have j:=a.pq;omega)
  have qr:0<(a.q:ℝ):=by linarith
  have u:x∈Icc (0:ℝ) 1:=⟨by linarith [win.1],by linarith [win.2]⟩
  have err:|x-r|<a.radius:=a.near
  have cap:a.radius≤1/128:=by
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<128)
    have z:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) q2 3
    norm_num at z;linarith only [z]
  have half:r∈Ioo (0:ℝ) (1/2):=⟨by linarith [(abs_lt.mp (err.trans_le cap)).2,win.1],by linarith [(abs_lt.mp (err.trans_le cap)).1,win.2]⟩
  have nonfix:f r≠r:=by
    intro eq
    exact (Orbit.left_irrational hf half eq) ⟨(a.p:ℚ)/a.q,by simp [r]⟩
  obtain ⟨i,N,ip,im,odd,level,coded,sep,chart⟩:=image_chart hf a.pp a.pq a.reduced (x:=r) rfl 0
  let Q:=2^N
  have Qp:0<(Q:ℝ):=by exact_mod_cast Nat.two_pow_pos N
  have Q2:(2:ℝ)≤Q:=by exact_mod_cast (show 2≤Q by dsimp only [Q];omega)
  have QN:((Q:ℕ):ℝ)=(2:ℝ)^N:=by simp [Q]
  have val:f r=(i:ℝ)/Q:=by rw [QN,coded]
  have small:|f r-r|<1/(8*(a.q:ℝ)^3):=a.small
  have gap:=sep nonfix
  have big:a.q<Q:=by
    rw [←QN] at gap
    have tiny:|f r-r| *(8*(a.q:ℝ)^3)<1:=(lt_div_iff₀ (by positivity)).mp small
    have large:(a.q:ℝ)<Q:=by
      by_contra! low
      have bound: (Q:ℝ)*a.q≤8*(a.q:ℝ)^3:=by
        nlinarith only [mul_le_mul_of_nonneg_right low qr.le,mul_le_mul_of_nonneg_right q2 (sq_nonneg (a.q:ℝ)),sq_nonneg (a.q:ℝ)]
      nlinarith only [gap,tiny,mul_le_mul_of_nonneg_right bound (abs_nonneg (f r-r))]
    exact_mod_cast large
  have dbl:2*a.radius=1/(8*(a.q:ℝ)^3):=by unfold FlatChart.radius;field_simp <;> norm_num
  have next (y:ℝ) (unit:y∈Icc (0:ℝ) 1) (near:|y-r|<2*a.radius):|f y-f r|<1/(8*(Q:ℝ)^4):=by
    rw [dbl] at near
    simpa only [QN] using (chart y unit near).1
  have nextX:=next x u (by linarith only [err,a.radius_pos])
  rw [fx] at nextX
  have unit:f r∈Icc (0:ℝ) 1:=by rw [val];exact ⟨by positivity,(div_le_one Qp).mpr (by exact_mod_cast im.le)⟩
  have nextF:=next _ unit (by rwa [dbl])
  have inv:1/(8*(Q:ℝ)^4)≤1/(16*(Q:ℝ)^3):=by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right Q2 (pow_nonneg Qp.le 3)]
  have weak:1/(16*(Q:ℝ)^3)≤1/(8*(Q:ℝ)^3):=one_div_le_one_div_of_le (by positivity) (by nlinarith only [pow_nonneg Qp.le 3])
  let b:FlatChart f x:=⟨i,Q,ip,im,odd,by rw [←val];exact nextX.trans_le inv,by rw [←val];exact nextF.trans_le (inv.trans weak)⟩
  let B:FineChart f x:=⟨b,by change |x-(i:ℝ)/Q| < _;rw [←val];exact nextX⟩
  refine ⟨B,big,?_⟩
  intro m large close y uy hy
  change |x-r| < 1/(a.q:ℝ)^4 at close
  have R:0 < 1/(a.q:ℝ)^4:=by positivity
  have twice:2/(a.q:ℝ)^4=2*(1/(a.q:ℝ)^4):=by ring
  have far:|y-r| < 2/(a.q:ℝ)^4:=by
    have tri:=abs_sub_le y x r
    rw [twice];linarith only [tri,hy,close]
  have nearx:|x-r| < 2/(a.q:ℝ)^4:=by rw [twice];linarith only [close,R]
  have A:=fourth_power_fan hf a.pp a.pq a.reduced level large uy far
  have C:=fourth_power_fan hf a.pp a.pq a.reduced level large u nearx
  change |f x-f r| ≤ 1/(2*((2:ℝ)^N)^(4*m+1)) at C
  change |f y-f r| ≤ 1/(2*((2:ℝ)^N)^(4*m+1)) at A
  rw [fx,←QN] at C
  rw [←QN] at A
  have tri:=abs_sub_le (f y) (f r) x
  rw [abs_sub_comm (f r) x] at tri
  change |f y-x| ≤ (1/(Q:ℝ))*(1/(Q:ℝ)^4)^m
  have eqn:(1/(Q:ℝ))*(1/(Q:ℝ)^4)^m=2*(1/(2*(Q:ℝ)^(4*m+1))):=by
    rw [div_pow,one_pow,←pow_mul,pow_succ]
    field_simp
  rw [eqn]
  linarith only [tri,A,C]

#print axioms refine_flat_chart
end MinkowskiSeparation.MixedGrowth
