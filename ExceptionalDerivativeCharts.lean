import RationalOrbitCriterion
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set

structure FlatChart (f:ℝ→ℝ) (x:ℝ) where
  p:ℕ
  q:ℕ
  pp:0<p
  pq:p<q
  reduced:p.Coprime q
  near:|x-(p:ℝ)/q|<1/(16*(q:ℝ)^3)
  small:|f ((p:ℝ)/q)-(p:ℝ)/q|<1/(8*(q:ℝ)^3)

noncomputable def FlatChart.radius {f:ℝ→ℝ} {x:ℝ} (a:FlatChart f x):ℝ:=1/(16*(a.q:ℝ)^3)

theorem FlatChart.radius_pos {f:ℝ→ℝ} {x:ℝ} (a:FlatChart f x):0<a.radius:=by
  have qpos:0<(a.q:ℝ):=by exact_mod_cast a.pp.trans a.pq
  dsimp [radius];positivity

theorem initial_chart {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (li:Liouville x):Nonempty (FlatChart f x):=by
  obtain ⟨p,q,pp,pq,cop,_,sm,err⟩:=nearby_code_of_liouville hf half fx li
  have qr:0<(q:ℝ):=by exact_mod_cast pp.trans pq
  exact ⟨⟨p,q,pp,pq,cop,err.trans_le (one_div_le_one_div_of_le (by positivity) (by nlinarith only [pow_pos qr 3] : 16*(q:ℝ)^3≤32*q^3)),sm⟩⟩

theorem advance_chart {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (a:FlatChart f x):∃ b:FlatChart f x,a.q < b.q ∧
      ∀ y∈Icc (0:ℝ) 1,|y-x|≤a.radius → |f y-x|≤(4/(b.q:ℝ))*b.radius:=by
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
  obtain ⟨i,N,ip,im,odd,_,coded,sep,chart⟩:=image_chart hf a.pp a.pq a.reduced (x:=r) rfl 0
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
  refine ⟨b,big,?_⟩
  intro y uy hy
  have tri:=abs_sub_le y x r
  have d:=next y uy (by linarith only [tri,hy,err])
  have z:=abs_sub_le (f y) (f r) x
  rw [abs_sub_comm (f r) x] at z
  have eq:(4/(Q:ℝ))*(1/(16*(Q:ℝ)^3))=2*(1/(8*(Q:ℝ)^4)):=by field_simp <;> ring
  change |f y-x|≤(4/(Q:ℝ))*(1/(16*(Q:ℝ)^3))
  rw [eq];linarith only [z,d,nextX]

#print axioms advance_chart
end MinkowskiSeparation.MixedGrowth

