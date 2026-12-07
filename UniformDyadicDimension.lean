import UniformDyadicTree
import Mathlib.Topology.MetricSpace.HausdorffDimension
namespace MinkowskiProjective.Scale
open Set Finset Filter MeasureTheory Metric OMA.S_oeis_a048820
open scoped ENNReal NNReal Topology MeasureTheory
noncomputable def scaleExponent (h K : ℕ) : ℝ := Real.log K / Real.log ((2:ℝ)^h)
private theorem base_weight {h K : ℕ} (pw : 1<(2:ℝ)^h) (pos : 0<K) : (((2:ℝ)^h)⁻¹)^scaleExponent h K=(K:ℝ)⁻¹:=by
  have k : 0<(K:ℝ):=by exact_mod_cast pos
  have logpos : 0<Real.log ((2:ℝ)^h):=Real.log_pos pw
  rw [Real.inv_rpow (by positivity),Real.rpow_def_of_pos (by positivity),scaleExponent,
    show Real.log ((2:ℝ)^h)*(Real.log K/Real.log ((2:ℝ)^h))=Real.log K by field_simp,Real.exp_log k]
private theorem box_size (h m j : ℕ) : ediam (box h m j)=ENNReal.ofReal ((((2:ℝ)^h)⁻¹)^m):=by
  rw [box,Real.ediam_Icc]
  congr 1
  rw [inv_pow];ring

theorem dimension_from_capacity {f : ℝ→ℝ} {h K : ℕ} (hp : 0<h) (pos : 0<K)
    (bound : ∀ n j,(cells f h n j).card≤K) :
    dimH {x∈Icc (0:ℝ) 1 | f x=x}≤ENNReal.ofReal (scaleExponent h K) := by
  classical
  let S:={x∈Icc (0:ℝ) 1 | f x=x}
  let T:=S \ dyadics h
  let s:=scaleExponent h K
  let w:=ENNReal.ofReal (((2:ℝ)^h)⁻¹)
  have pw : 1<(2:ℝ)^h:=one_lt_pow₀ (by norm_num) (by omega)
  have kp : 0<(K:ℝ):=by exact_mod_cast pos
  have sn : 0 ≤ s:=div_nonneg (Real.log_nonneg (by exact_mod_cast pos)) (Real.log_pos pw).le
  have wl : w<1:=ENNReal.ofReal_lt_one.mpr (inv_lt_one_of_one_lt₀ pw)
  let t (m : ℕ) (j : tree f h 0 0 m):=box h m j.val
  have small (m : ℕ) (j : tree f h 0 0 m) : ediam (t m j)≤w^m:=by
    change ediam (box h m j.val)≤(ENNReal.ofReal (((2:ℝ)^h)⁻¹))^m
    rw [box_size,ENNReal.ofReal_pow (by positivity)]
  have mass (m : ℕ) : (∑' j : tree f h 0 0 m,ediam (t m j)^s)≤1:=by
    simp only [t,box_size,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    have poweq : ((((2:ℝ)^h)⁻¹)^m)^s=((K:ℝ)⁻¹)^m:=by
      rw [←Real.rpow_natCast_mul (by positivity),mul_comm,Real.rpow_mul_natCast (by positivity),base_weight pw pos]
    rw [ENNReal.ofReal_rpow_of_pos (by positivity),poweq,←ENNReal.ofReal_natCast,
      ←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have ct : ((tree f h 0 0 m).card:ℝ)≤(K:ℝ)^m:=by exact_mod_cast size bound 0 0 m
    calc
      _≤(K:ℝ)^m*((K:ℝ)⁻¹)^m:=mul_le_mul_of_nonneg_right ct (by positivity)
      _=1:=by rw [←mul_pow,mul_inv_cancel₀ kp.ne',one_pow]
  have hm : μH[s] T≤1:=le_trans
    (Measure.hausdorffMeasure_le_liminf_tsum s T (fun m : ℕ=>w^m)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one wl) t (Eventually.of_forall small) (Eventually.of_forall (cover (f:=f) h)))
    (liminf_le_of_frequently_le' (Frequently.of_forall mass))
  have dim : dimH T≤ENNReal.ofReal s:=by
    let d : ℝ≥0:=⟨s,sn⟩
    rw [ENNReal.ofReal_eq_coe_nnreal sn]
    exact dimH_le_of_hausdorffMeasure_ne_top (d:=d) (lt_of_le_of_lt hm (by simp)).ne
  have sub : S⊆T∪dyadics h:=by
    intro x hx
    by_cases e : x∈dyadics h
    · exact Or.inr e
    · exact Or.inl ⟨hx,e⟩
  apply le_trans (dimH_mono sub)
  rw [dimH_union,(show (dyadics h).Countable from Set.countable_range _).dimH_zero]
  simpa using dim
#print axioms dimension_from_capacity
end MinkowskiProjective.Scale

