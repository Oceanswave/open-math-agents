import TangentRunPairs
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection
open scoped Topology

theorem nondyadic_reflect {x:ℝ} (xp:0≤x) (nd:Nondyadic x):Nondyadic (1-x):=by
  intro n j eq
  have P:0 < (2:ℝ)^n:=by positivity
  have id:=(eq_div_iff P.ne').mp eq
  have fit:j≤2^n:=by exact_mod_cast (by nlinarith only [id,mul_nonneg xp P.le] : (j:ℝ)≤2^n)
  apply nd n (2^n-j)
  rw [Nat.cast_sub fit,Nat.cast_pow,Nat.cast_ofNat]
  apply (eq_div_iff P.ne').mpr
  linarith only [id]

theorem reflected_address {x:ℝ} (unit:x∈Icc (0:ℝ) 1) (nd:Nondyadic x) (n:ℕ):
    address x n+address (1-x) n+1=2^n:=by
  let M:ℝ:=2^n
  have pos:0 < M:=by dsimp [M];positivity
  obtain ⟨a,b⟩:=cell_address unit.1 n
  obtain ⟨c,d⟩:=cell_address (sub_nonneg.mpr unit.2) n
  have strict:(address x n:ℝ) < (2:ℝ)^n*x:=a.lt_of_ne (by
    intro eq;apply nd n (address x n);apply (eq_div_iff pos.ne').mpr;rw [mul_comm,←eq])
  have lo:address x n+address (1-x) n < 2^n:=by
    exact_mod_cast (by linarith only [strict,c] : (address x n:ℝ)+address (1-x) n < (2:ℝ)^n)
  have hi:2^n < address x n+address (1-x) n+2:=by
    exact_mod_cast (by linarith only [b,d] : (2:ℝ)^n < (address x n:ℝ)+address (1-x) n+2)
  omega

theorem reflected_bit {x:ℝ} (unit:x∈Icc (0:ℝ) 1) (nd:Nondyadic x) (n:ℕ):
    bit (1-x) n=(!bit x n):=by
  have cur:=reflected_address unit nd n
  have nxt:=reflected_address unit nd (n+1)
  rw [address_succ unit.1,address_succ (sub_nonneg.mpr unit.2),pow_succ] at nxt
  cases a:bit x n <;> cases b:bit (1-x) n <;> simp_all <;> omega

theorem reflected_maximum {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (wide:x∈Icc (1/4:ℝ) (3/4)) (fx:f x=x) (valley:IsLocalMin (fun t=>f t-t) x):
    IsLocalMax (fun t=>f t-t) (1-x):=by
  have unit:x∈Icc (0:ℝ) 1:=⟨by linarith [wide.1],by linarith [wide.2]⟩
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f x-x≤f v-v}∈𝓝 x from valley)
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min δ (1/4),lt_min dp (by norm_num),?_⟩
  intro y near
  rw [Real.dist_eq] at near
  have yb:|y-(1-x)| < 1/4:=near.trans_le (min_le_right ..)
  obtain ⟨lo,hi⟩:=abs_lt.mp yb
  have yu:1-y∈Icc (0:ℝ) 1:=⟨by linarith [wide.1],by linarith [wide.2]⟩
  have h:=ball (show 1-y∈Metric.ball x δ by
    rw [Metric.mem_ball,Real.dist_eq,show 1-y-x= -(y-(1-x)) by ring,abs_neg]
    exact near.trans_le (min_le_left ..))
  change f x-x≤f (1-y)-(1-y) at h
  have H:=hf.2.2.2.1 (1-y) yu
  rw [show 1-(1-y)=y by ring] at H
  change f y-y≤f (1-x)-(1-x)
  rw [hf.2.2.2.1 x unit,fx]
  linarith only [h,H,fx]

#print axioms reflected_bit
#print axioms reflected_maximum
end MinkowskiSeparation.MixedGrowth

