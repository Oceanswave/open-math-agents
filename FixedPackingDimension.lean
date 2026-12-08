import FixedPointNets
import Mathlib.Topology.MetricSpace.HausdorffDimension
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set Metric Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory

theorem fixed_local_measure {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ} (ab:a < b):
    μH[fixedExponent] {x∈Icc a b | x∈Icc (0:ℝ) 1 ∧ f x=x}≤
      ENNReal.ofReal (64*(2*(b-a))^fixedExponent):=by
  classical
  let D:=b-a
  have dp:0<D:=sub_pos.mpr ab
  let d:=fun n:ℕ=>D*(1/2:ℝ)^n
  have pos (n:ℕ):0<d n:=by dsimp[d];positivity
  have fit (n:ℕ):d n≤b-a:=by
    have p:(1/2:ℝ)^n≤1:=pow_le_one₀ (by norm_num) (by norm_num)
    exact (mul_le_mul_of_nonneg_left p dp.le).trans_eq (mul_one D)
  choose S count on_ covers using (fun n:ℕ=>finite_fixed_net hf (pos n) (fit n))
  let I:=fun (n:ℕ) (i:S n)=>Icc ((i:ℝ)-d n) ((i:ℝ)+d n)
  have size (n:ℕ) (i:S n):ediam (I n i)=ENNReal.ofReal (2*d n):=by
    dsimp[I];rw [Real.ediam_Icc];congr 1;ring
  have limit:Tendsto (fun n=>ENNReal.ofReal (2*d n)) atTop (𝓝 0):=by
    have h:Tendsto (fun n:ℕ=>(1/2:ℝ)^n) atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have r:Tendsto (fun n=>2*d n) atTop (𝓝 (2*(D*0))):=tendsto_const_nhds.mul (tendsto_const_nhds.mul h)
    simpa only [mul_zero,ENNReal.ofReal_zero,Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (2*(D*0))).comp r
  have cov (n:ℕ):{x∈Icc a b | x∈Icc (0:ℝ) 1 ∧ f x=x} ⊆ ⋃ i:S n,I n i:=by
    rintro x ⟨w,u,fx⟩
    obtain ⟨y,mem,close⟩:=covers n x w u fx
    obtain ⟨l,r⟩:=abs_le.mp close
    exact mem_iUnion.mpr ⟨⟨y,mem⟩,⟨by linarith only [l],by linarith only [r]⟩⟩
  have mass (n:ℕ):(∑' i:S n,ediam (I n i)^fixedExponent)≤ENNReal.ofReal (64*(2*D)^fixedExponent):=by
    have dn:0<d n:=pos n
    have rad:0<2*d n:=by positivity
    simp only [size,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    rw [ENNReal.ofReal_rpow_of_pos rad,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have wt:=mul_le_mul_of_nonneg_right (count n) (Real.rpow_nonneg rad.le fixedExponent)
    change ((S n).card:ℝ)*(2*d n)^fixedExponent≤64*(D/d n)^fixedExponent*(2*d n)^fixedExponent at wt
    rw [mul_assoc,←Real.mul_rpow (div_nonneg dp.le dn.le) rad.le,
      show D/d n*(2*d n)=2*D by field_simp] at wt
    exact wt
  exact (Measure.hausdorffMeasure_le_liminf_tsum fixedExponent _ _ limit I
    (Eventually.of_forall (fun n i=>(size n i).le)) (Eventually.of_forall cov)).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall mass))

theorem improved_fixed_dimension {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    dimH {x∈Icc (0:ℝ) 1 | f x=x}≤ENNReal.ofReal (31/32:ℝ):=by
  let s:ℝ≥0:=⟨fixedExponent,by norm_num [fixedExponent]⟩
  have h:=fixed_local_measure hf (a:=0) (b:=1) (by norm_num)
  have eq:{x∈Icc (0:ℝ) 1 | x∈Icc (0:ℝ) 1 ∧ f x=x}={x∈Icc (0:ℝ) 1 | f x=x}:=by ext; simp
  rw [eq] at h
  rw [show ENNReal.ofReal (31/32:ℝ)=(s:ℝ≥0∞) from ENNReal.ofReal_eq_coe_nnreal s.2]
  exact dimH_le_of_hausdorffMeasure_ne_top (d:=s) (h.trans_lt ENNReal.ofReal_lt_top).ne

#print axioms fixed_local_measure
#print axioms improved_fixed_dimension
end MinkowskiSeparation.MixedGrowth.Chords

