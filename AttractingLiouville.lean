import RationalOrbitCriterion
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Filter
open scoped Topology

def SharedTube (h:ℕ) (r x y:ℝ):Prop:=
  ∃ p q:ℕ,0<p ∧ p<q ∧ p.Coprime q ∧ r=(p:ℝ)/q ∧
    |x-r|<1/(8*(q:ℝ)^(h+3)) ∧ |y-r|<1/(8*(q:ℝ)^(h+3))

theorem tube_next {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {r x y:ℝ} {h:ℕ}
    (ux:x∈Icc (0:ℝ) 1) (uy:y∈Icc (0:ℝ) 1) (share:SharedTube h r x y):
    SharedTube (h+1) (f r) (f x) (f y):=by
  obtain ⟨p,q,pp,pq,cop,rep,hx,hy⟩:=share
  obtain ⟨i,N,ip,im,odd,_,encoded,_,next⟩:=image_chart hf pp pq cop rep h
  exact ⟨i,2^N,ip,im,odd,by simpa using encoded,by simpa using (next x ux hx).1,by simpa using (next y uy hy).1⟩

theorem tube_distance {h:ℕ} {r x y:ℝ} (share:SharedTube h r x y):|x-y|≤1/(2:ℝ)^h:=by
  obtain ⟨p,q,pp,pq,_,_,hx,hy⟩:=share
  have q2:(2:ℝ)≤q:=by exact_mod_cast (show 2≤q by omega)
  have one:1≤(q:ℝ):=by linarith
  have po:(2:ℝ)^h≤(q:ℝ)^(h+3):=(pow_le_pow_left₀ (by norm_num) q2 h).trans (pow_le_pow_right₀ one (by omega))
  have sep:1/(8*(q:ℝ)^(h+3))≤(1/(2:ℝ)^h)/8:=by
    rw [div_div,mul_comm ((2:ℝ)^h)]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left po (by norm_num))
  have tri:=abs_sub_le x r y
  rw [abs_sub_comm r y] at tri
  linarith only [tri,hx.trans_le sep,hy.trans_le sep,show 0<1/(2:ℝ)^h by positivity]

theorem liouville_basin {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (li:Liouville x):∃ δ>0,∀ y:ℝ,|y-x|<δ →
      Tendsto (fun n:ℕ=>(f^[n]) y) atTop (𝓝 x):=by
  obtain ⟨p,q,pp,pq,cop,_,_,err⟩:=nearby_step_of_liouville hf half fx li
  let r:ℝ:=(p:ℝ)/q
  have qr:0<(q:ℝ):=by exact_mod_cast pp.trans pq
  let R:ℝ:=1/(32*(q:ℝ)^3)
  let δ:=min R (min x (1-x))
  have dp:0<δ:=lt_min (by dsimp [R];positivity) (lt_min half.1 (by linarith [half.2]))
  refine ⟨δ,dp,?_⟩
  intro y near
  have lo:δ≤x:=(min_le_right ..).trans (min_le_left ..)
  have hi:δ≤1-x:=(min_le_right ..).trans (min_le_right ..)
  have u:y∈Icc (0:ℝ) 1:=⟨by linarith [(abs_lt.mp near).1],by linarith [(abs_lt.mp near).2]⟩
  have unit:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have iterUnit (n:ℕ):(f^[n]) y∈Icc (0:ℝ) 1:=by
    induction n with
    | zero=>exact u
    | succ n ih=>
      rw [Function.iterate_succ_apply']
      have mono:=Orbit.increasing hf
      exact ⟨hf.2.1 ▸ mono (by norm_num : (0:ℝ)∈Icc 0 1) ih ih.1,hf.2.2.1 ▸ mono ih (by norm_num : (1:ℝ)∈Icc 0 1) ih.2⟩
  have h (n:ℕ):SharedTube n ((f^[n]) r) ((f^[n]) y) x:=by
    induction n with
    | zero=>
      change |x-r|<R at err
      have bound:4*R=1/(8*(q:ℝ)^3):=by dsimp only [R];field_simp <;> norm_num
      have small:=near.trans_le (min_le_left .. : δ≤R)
      have tri:=abs_sub_le y x r
      refine ⟨p,q,pp,pq,cop,rfl,?_,?_⟩
      · change |y-r|<1/(8*(q:ℝ)^3);rw [←bound];linarith only [tri,err,small,abs_nonneg (x-r)]
      · change |x-r|<1/(8*(q:ℝ)^3);rw [←bound];linarith only [err,abs_nonneg (x-r)]
    | succ n ih=>
      simpa only [Function.iterate_succ_apply',fx] using tube_next hf (iterUnit n) unit ih
  apply Metric.tendsto_atTop.mpr
  intro ε ep
  obtain ⟨k,big⟩:=pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ)<2)
  refine ⟨k,?_⟩
  intro n after
  rw [Real.dist_eq]
  apply (tube_distance (h n)).trans_lt
  apply (div_lt_iff₀ (by positivity)).mpr
  have last:=big.trans_le (pow_le_pow_right₀ (by norm_num) after)
  linarith only [(div_lt_iff₀ ep).mp last,mul_comm ε ((2:ℝ)^n)]

theorem isolated_exceptional {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (li:Liouville x):∃ δ>0,∀ y:ℝ,|y-x|<δ → f y=y → y=x:=by
  obtain ⟨δ,d,basin⟩:=liouville_basin hf half fx li
  refine ⟨δ,d,?_⟩
  intro y near fy
  have h:=basin y near
  have same (n:ℕ):(f^[n]) y=y:=Function.iterate_fixed fy n
  simpa only [same] using (show y=x from tendsto_nhds_unique (by simpa only [same] using (tendsto_const_nhds : Tendsto (fun _:ℕ=>y) atTop (𝓝 y)) : Tendsto (fun n:ℕ=>(f^[n]) y) atTop (𝓝 y)) h)

#print axioms liouville_basin
#print axioms isolated_exceptional
end MinkowskiSeparation.MixedGrowth

