import TwelveSlow
import TwelveRates
import CrossingDimension
namespace MinkowskiLocalSlopes.Mesh.Blocks.Twelve
open Set Finset Filter MeasureTheory Metric OMA.S_oeis_a048820
open scoped ENNReal NNReal Topology MeasureTheory
private theorem size_box (B j : ℕ) : ediam (box B j)=ENNReal.ofReal (widthRatio^B) := by
  rw [box,Real.ediam_Ico,width_pow]
  congr 1
  ring

private theorem one_layer (B : ℕ) (hb : ((badPrefixes B).card:ℝ)*(widthRatio^B)^exponent≤dimensionRatio^B) :
    (∑' j : badPrefixes B, ediam (box B j.val)^exponent)≤(ENNReal.ofReal dimensionRatio)^B := by
  simp only [size_box,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  rw [ENNReal.ofReal_rpow_of_pos (pow_pos width_pos _),←ENNReal.ofReal_natCast,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_pow dimension_pos.le]
  exact ENNReal.ofReal_le_ofReal hb

theorem limsup_dimension : dimH (thin)≤ENNReal.ofReal exponent := by
  let S:=thin
  let t (n : ℕ) (j : Σ k : ℕ, badPrefixes (n+k)) : Set ℝ:=box (n+j.1) j.2
  let w:=ENNReal.ofReal widthRatio
  let q:=ENNReal.ofReal dimensionRatio
  have wl : w<1 := by
    change ENNReal.ofReal widthRatio<1
    rw [ENNReal.ofReal_lt_one]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by decide))
  have ql : q<1 := by
    change ENNReal.ofReal dimensionRatio<1
    exact ENNReal.ofReal_lt_one.mpr dimension_lt
  have geom : (∑' k : ℕ, q^k)<⊤ := by
    rw [ENNReal.tsum_geometric,ENNReal.inv_lt_top]
    exact tsub_pos_of_lt ql
  have cover (n : ℕ) : S⊆⋃ j,t n j := by
    intro x xs
    have rep:=Filter.mem_limsup_iff_frequently_mem.mp xs
    rw [Filter.frequently_atTop] at rep
    obtain ⟨b,nb,h⟩:=rep n
    obtain ⟨j,h⟩:=Set.mem_iUnion.mp h
    obtain ⟨mem,loc⟩:=Set.mem_iUnion.mp h
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le nb
    exact Set.mem_iUnion.mpr ⟨⟨k,⟨j,mem⟩⟩,loc⟩
  have diam (n : ℕ) (j : Σ k : ℕ, badPrefixes (n+k)) : ediam (t n j)≤w^n := by
    change ediam (box (n+j.1) j.2)≤w^n
    rw [size_box,ENNReal.ofReal_pow width_pos.le]
    exact pow_le_pow_right_of_le_one' wl.le (Nat.le_add_right ..)
  obtain ⟨cut,good⟩:=Filter.eventually_atTop.mp weighted_population
  have mass (n : ℕ) (hn : cut≤n) : (∑' j, ediam (t n j)^exponent)≤∑' k : ℕ,q^k := by
    rw [ENNReal.tsum_sigma']
    apply ENNReal.tsum_le_tsum
    intro k
    exact (one_layer (n+k) (good _ (by omega))).trans (pow_le_pow_right_of_le_one' ql.le (Nat.le_add_left ..))
  have bounded : μH[exponent] S<⊤ := by
    apply lt_of_le_of_lt (Measure.hausdorffMeasure_le_liminf_tsum exponent S (fun n : ℕ=>w^n)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one wl) t (Eventually.of_forall diam) (Eventually.of_forall cover)) _
    exact lt_of_le_of_lt (liminf_le_of_frequently_le' ((eventually_ge_atTop cut).mono (fun n hn => mass n hn)).frequently) geom
  let d : ℝ≥0:=⟨exponent,(by norm_num [exponent] : 0≤exponent)⟩
  rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num [Twelve.exponent] : (0:ℝ) ≤ Twelve.exponent)]
  exact dimH_le_of_hausdorffMeasure_ne_top (d:=d) bounded.ne

theorem slow_image_dimension {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) :
    dimH (f '' {z ∈ Icc (24/55:ℝ) (7/16) | Slow f z}) ≤ ENNReal.ofReal (49/50:ℝ) := by
  apply le_trans (dimH_mono _) limsup_dimension
  rintro _ ⟨z,⟨hz,slow⟩,rfl⟩
  exact slow_in_thin hf hz slow

theorem slow_crossing_dimension {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) :
    dimH {z ∈ Icc (24/55:ℝ) (7/16) | f z=curve z ∧ Slow f z} ≤ ENNReal.ofReal (49/50:ℝ) := by
  let T:=thin∩Ici (0:ℝ)
  have subset_ : {z ∈ Icc (24/55:ℝ) (7/16) | f z=curve z ∧ Slow f z}⊆inverseCurve '' T := by
    rintro z ⟨mem,eq,slow⟩
    refine ⟨curve z,⟨eq ▸ slow_in_thin hf mem slow,?_⟩,inverse_on mem⟩
    change 0≤(4+z)/(12-5*z)
    exact div_nonneg (by linarith [mem.1]) (by linarith [mem.2])
  have lips : LipschitzOnWith 32 inverseCurve T:=inverse_lipschitz.mono Set.inter_subset_right
  exact (dimH_mono subset_).trans (lips.dimH_image_le.trans ((dimH_mono Set.inter_subset_left).trans limsup_dimension))
#print axioms limsup_dimension
#print axioms slow_image_dimension
#print axioms slow_crossing_dimension
end MinkowskiLocalSlopes.Mesh.Blocks.Twelve
