import ProjectiveTree
import Mathlib.Topology.MetricSpace.HausdorffDimension
namespace MinkowskiProjective
open Set Finset Filter MeasureTheory Metric OMA.S_oeis_a048820
open scoped ENNReal NNReal Topology MeasureTheory
noncomputable def scaleExponent (K : ℕ) : ℝ := Real.log K / Real.log 64
private theorem base_weight {K : ℕ} (pos : 0<K) : ((64:ℝ)⁻¹)^scaleExponent K=(K:ℝ)⁻¹:=by
  have k : 0<(K:ℝ):=by exact_mod_cast pos
  have logpos : 0<Real.log 64:=Real.log_pos (by norm_num)
  rw [Real.inv_rpow (by norm_num),Real.rpow_def_of_pos (by norm_num),scaleExponent,
    show Real.log 64*(Real.log K/Real.log 64)=Real.log K by field_simp,Real.exp_log k]
private theorem box_size (m j : ℕ) : ediam (intervalBox m j)=ENNReal.ofReal (((64:ℝ)⁻¹)^m):=by
  rw [intervalBox,Real.ediam_Icc]
  congr 1
  rw [inv_pow];ring

theorem dimension_from_capacity {f : ℝ→ℝ} {K : ℕ} (pos : 0<K)
    (bound : ∀ n j,(children f n j).card≤K) :
    dimH {x∈Icc (0:ℝ) 1 | f x=x}≤ENNReal.ofReal (scaleExponent K) := by
  classical
  let S:={x∈Icc (0:ℝ) 1 | f x=x}
  let T:=S \ dyadics
  let s:=scaleExponent K
  let w:=ENNReal.ofReal ((64:ℝ)⁻¹)
  have kp : 0<(K:ℝ):=by exact_mod_cast pos
  have sn : 0 ≤ s:=div_nonneg (Real.log_nonneg (by exact_mod_cast pos)) (Real.log_pos (by norm_num)).le
  have wl : w<1:=ENNReal.ofReal_lt_one.mpr (by norm_num)
  let t (m : ℕ) (j : descendants f 0 0 m):=intervalBox m j.val
  have small (m : ℕ) (j : descendants f 0 0 m) : ediam (t m j)≤w^m:=by
    change ediam (intervalBox m j.val)≤(ENNReal.ofReal ((64:ℝ)⁻¹))^m
    rw [box_size,ENNReal.ofReal_pow (by norm_num)]
  have mass (m : ℕ) : (∑' j : descendants f 0 0 m,ediam (t m j)^s)≤1:=by
    simp only [t,box_size,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    have poweq : (((64:ℝ)⁻¹)^m)^s=((K:ℝ)⁻¹)^m:=by
      rw [←Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num),base_weight pos]
    rw [ENNReal.ofReal_rpow_of_pos (by positivity),poweq,←ENNReal.ofReal_natCast,
      ←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have ct : ((descendants f 0 0 m).card:ℝ)≤(K:ℝ)^m:=by exact_mod_cast tree_card bound 0 0 m
    calc
      _≤(K:ℝ)^m*((K:ℝ)⁻¹)^m:=mul_le_mul_of_nonneg_right ct (by positivity)
      _=1:=by rw [←mul_pow,mul_inv_cancel₀ kp.ne',one_pow]
  have hm : μH[s] T≤1:=le_trans
    (Measure.hausdorffMeasure_le_liminf_tsum s T (fun m : ℕ=>w^m)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one wl) t (Eventually.of_forall small) (Eventually.of_forall (tree_cover (f:=f))))
    (liminf_le_of_frequently_le' (Frequently.of_forall mass))
  have dim : dimH T≤ENNReal.ofReal s:=by
    let d : ℝ≥0:=⟨s,sn⟩
    rw [ENNReal.ofReal_eq_coe_nnreal sn]
    exact dimH_le_of_hausdorffMeasure_ne_top (d:=d) (lt_of_le_of_lt hm (by simp)).ne
  have sub : S⊆T∪dyadics:=by
    intro x hx
    by_cases h : x∈dyadics
    · exact Or.inr h
    · exact Or.inl ⟨hx,h⟩
  apply le_trans (dimH_mono sub)
  rw [dimH_union,dyadics_countable.dimH_zero]
  simpa using dim
#print axioms dimension_from_capacity
end MinkowskiProjective

