import NormalInverseModulus
import Mathlib.Topology.DiscreteSubset
open private MinkowskiLocalSlopes.Mesh.choose_level from RecurringWide
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set OMA.S_oeis_a048820

theorem inverse_power {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1)
    (yp:0 ≤ f x) (yu:f x < 1) (normal:SimplyNormal64 (f x)):
    ∃ δ>0,∀ t∈Icc (0:ℝ) 1,0 < |f t-f x| → |f t-f x| < δ →
      |t-x|^200 ≤ |f t-f x|^201:=by
  obtain ⟨N,all⟩:=inverse_modulus hf hx yp yu normal
  let B:=max (N+3) 1003
  refine ⟨3/(2:ℝ)^B,by positivity,?_⟩
  intro t ht ne small
  let y:=|f t-f x|
  obtain ⟨d,late,lo,hi⟩:=MinkowskiLocalSlopes.Mesh.choose_level ne B small
  let m:=d-3
  have big:1000 ≤ m:=by dsimp [m,B] at *;omega
  have mn:N ≤ m:=by dsimp [m,B] at *;omega
  have eq:(2:ℝ)^d=(2:ℝ)^m*8:=by
    rw [show d=m+3 by dsimp [m];omega,pow_add];norm_num
  rw [eq] at lo hi
  have pp:0 < (2:ℝ)^m:=by positivity
  have uf:y ≤ 1/(2:ℝ)^m:=(le_div_iff₀ pp).mpr (by dsimp [y];nlinarith only [hi])
  have lf:1/(2:ℝ)^(m+2) ≤ y:=by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^(m+2))).mpr
    rw [pow_add];dsimp [y];nlinarith only [lo]
  have modl:=all m mn t ht uf
  have up:=pow_le_pow_left₀ (abs_nonneg (t-x)) modl 200
  have low:=pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1/2^(m+2)) lf 201
  apply up.trans (le_trans _ low)
  rw [one_div_pow,one_div_pow,←pow_mul,←pow_mul]
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  omega

set_option maxRecDepth 10000 in
theorem normal_fixed_isolated {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (hx:x∈Ioo (0:ℝ) 1) (fx:f x=x) (normal:SimplyNormal64 x):
    ∃ δ>0,∀ t∈Icc (0:ℝ) 1,|t-x| < δ → f t=t → t=x:=by
  obtain ⟨δ,pos,law⟩:=inverse_power hf (x:=x) ⟨hx.1.le,hx.2.le⟩ (by rw [fx];exact hx.1.le) (by rw [fx];exact hx.2) (by simpa only [fx] using normal)
  refine ⟨min δ 1,lt_min pos zero_lt_one,?_⟩
  intro t ht small ft
  by_contra ne
  have dist:0 < |t-x|:=abs_pos.mpr (sub_ne_zero.mpr ne)
  have h:=law t ht (by rwa [ft,fx]) (by rw [ft,fx];exact small.trans_le (min_le_left ..))
  rw [ft,fx,show 201=200+1 by decide,pow_succ] at h
  have lt:|t-x| < 1:=small.trans_le (min_le_right ..)
  exact (not_lt_of_ge h) (mul_lt_of_lt_one_right (pow_pos dist 200) lt)

theorem normal_fixed_countable {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    {x∈Ioo (0:ℝ) 1 | f x=x ∧ SimplyNormal64 x}.Countable:=by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨δ,pos,iso⟩:=normal_fixed_isolated hf hx.1 hx.2.1 hx.2.2
  refine ⟨Metric.ball x δ,Metric.isOpen_ball,Set.Subset.antisymm ?_ ?_⟩
  · rintro t ⟨ball,ht⟩
    apply Set.mem_singleton_iff.mpr
    exact iso t ⟨ht.1.1.le,ht.1.2.le⟩ (by simpa only [Metric.mem_ball,Real.dist_eq] using ball) ht.2.1
  · rintro t ht;obtain rfl:=Set.mem_singleton_iff.mp ht
    exact ⟨Metric.mem_ball_self pos,hx⟩
#print axioms inverse_power
#print axioms normal_fixed_isolated
#print axioms normal_fixed_countable
end MinkowskiLocalSlopes.Mesh.Blocks

