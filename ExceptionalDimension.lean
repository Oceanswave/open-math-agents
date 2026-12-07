import DimensionWeights
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set Finset Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology MeasureTheory

private def box (B j : ℕ) : Set ℝ :=
  Ico ((j:ℝ)/2^(396*B)) ((j+1:ℝ)/2^(396*B))

private theorem size_box (B j : ℕ) : ediam (box B j)=ENNReal.ofReal (widthRatio^B) := by
  rw [box,Real.ediam_Ico,width_pow]
  congr 1
  ring

private theorem one_layer (i : Fin 64) (B : ℕ) :
    (∑' j : rarePrefixes i B, ediam (box B j.val)^exponent)≤(ENNReal.ofReal dimensionRatio)^B := by
  simp only [size_box,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  rw [ENNReal.ofReal_rpow_of_pos (pow_pos width_pos _),←ENNReal.ofReal_natCast,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_pow dimension_pos.le]
  exact ENNReal.ofReal_le_ofReal (weighted_population i B)

theorem limsup_dimension (i : Fin 64) : dimH (limsup (wordCover i) atTop)≤ENNReal.ofReal exponent := by
  let S:=limsup (wordCover i) atTop
  let t (n : ℕ) (j : Σ k : ℕ, rarePrefixes i (n+k)) : Set ℝ:=box (n+j.1) j.2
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
  have diam (n : ℕ) (j : Σ k : ℕ, rarePrefixes i (n+k)) : ediam (t n j)≤w^n := by
    change ediam (box (n+j.1) j.2)≤w^n
    rw [size_box,ENNReal.ofReal_pow width_pos.le]
    exact pow_le_pow_right_of_le_one' wl.le (Nat.le_add_right ..)
  have mass (n : ℕ) : (∑' j, ediam (t n j)^exponent)≤∑' k : ℕ,q^k := by
    rw [ENNReal.tsum_sigma']
    apply ENNReal.tsum_le_tsum
    intro k
    exact (one_layer i (n+k)).trans (pow_le_pow_right_of_le_one' ql.le (Nat.le_add_left ..))
  have bounded : μH[exponent] S<⊤ := by
    apply lt_of_le_of_lt (Measure.hausdorffMeasure_le_liminf_tsum exponent S (fun n : ℕ=>w^n)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one wl) t (Eventually.of_forall diam) (Eventually.of_forall cover)) _
    exact lt_of_le_of_lt (liminf_le_of_frequently_le' (Eventually.of_forall mass).frequently) geom
  let d : ℝ≥0:=⟨exponent,exponent_bounds.1.le⟩
  rw [ENNReal.ofReal_eq_coe_nnreal exponent_bounds.1.le]
  exact dimH_le_of_hausdorffMeasure_ne_top (d:=d) bounded.ne

theorem exceptional_dimension : dimH exceptional≤ENNReal.ofReal exponent := by
  rw [exceptional,dimH_iUnion]
  exact iSup_le limsup_dimension

#print axioms exceptional_dimension
end MinkowskiLocalSlopes.Mesh.Blocks

