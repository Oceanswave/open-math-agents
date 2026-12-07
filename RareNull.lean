import RareWordCrossings
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set Filter Finset MeasureTheory OMA.S_oeis_a048820
open scoped ENNReal

noncomputable def rareRatio : ℝ := 2047^66 / (64^66 * (31*32^65))
theorem ratio_pos : 0<rareRatio := by unfold rareRatio;positivity
theorem ratio_lt : rareRatio<1 := by
  unfold rareRatio
  apply (div_lt_one (by positivity)).mpr
  exact_mod_cast strict_saving

def wordCover (i : Fin 64) (B : ℕ) : Set ℝ :=
  ⋃ j∈rarePrefixes i B,Ico ((j:ℝ)/2^(396*B)) ((j+1:ℝ)/2^(396*B))

set_option maxRecDepth 12000 in
private theorem normalized_card (i : Fin 64) (B : ℕ) :
    ((rarePrefixes i B).card:ℝ)/2^(396*B)≤rareRatio^B := by
  have h : ((rarePrefixes i B).card:ℝ)*(31*32^65)^B≤(2047^66)^B := by exact_mod_cast rare_prefix_card i B
  have eq : (2:ℝ)^(396*B)=(64^66)^B := by rw [show 396*B=6*(66*B) by omega,pow_mul (2:ℝ) 6 (66*B),show (2:ℝ)^6=64 by norm_num,pow_mul]
  rw [eq,rareRatio,div_pow,mul_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  convert mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ)≤(64^66)^B) using 1 <;> ring

theorem cover_measure (i : Fin 64) (B : ℕ) : volume (wordCover i B) ≤ (ENNReal.ofReal rareRatio)^B := by
  have width (j : ℕ) : volume (Ico ((j:ℝ)/2^(396*B)) ((j+1:ℝ)/2^(396*B)))=ENNReal.ofReal (1/2^(396*B)) := by
    rw [Real.volume_Ico]
    congr 1
    ring
  calc
    _ ≤ ∑ j∈rarePrefixes i B,volume (Ico ((j:ℝ)/2^(396*B)) ((j+1:ℝ)/2^(396*B))) := measure_biUnion_finset_le _ _
    _ = ((rarePrefixes i B).card:ℝ≥0∞)*ENNReal.ofReal (1/2^(396*B)) := by simp [width]
    _ = ENNReal.ofReal (((rarePrefixes i B).card:ℝ)/2^(396*B)) := by
      simp only [div_eq_mul_inv,one_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (rareRatio^B) := ENNReal.ofReal_le_ofReal (normalized_card i B)
    _ = _ := ENNReal.ofReal_pow ratio_pos.le _

def exceptional : Set ℝ := ⋃ i : Fin 64,limsup (wordCover i) atTop

theorem exceptional_null : volume exceptional=0 := by
  apply measure_iUnion_null
  intro i
  apply measure_limsup_atTop_eq_zero
  apply ne_of_lt
  calc
    ∑' b : ℕ, volume (wordCover i b) ≤ ∑' b : ℕ, (ENNReal.ofReal rareRatio)^b := ENNReal.tsum_le_tsum (cover_measure i)
    _ < ⊤ := by
      rw [ENNReal.tsum_geometric,ENNReal.inv_lt_top]
      exact tsub_pos_of_lt (by simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).mpr ratio_lt)

theorem second_crossing_null {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x y : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (xy : x<y)
    (cx : f x=curve x) (cy : f y=curve y) :
    ∃ z∈Icc (24/55:ℝ) (7/16),f z=curve z ∧ curve z∈exceptional := by
  obtain ⟨z,hz,eq,i,repeats⟩:=recurring_prefix hf hx hy xy cx cy
  refine ⟨z,hz,eq,Set.mem_iUnion.mpr ⟨i,?_⟩⟩
  apply Filter.mem_limsup_iff_frequently_mem.mpr
  rw [Filter.frequently_atTop]
  intro b
  obtain ⟨B,late,mem⟩:=repeats b
  refine ⟨B,late.le,Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨mem,?_⟩⟩⟩
  have pos : 0≤curve z := by unfold curve;exact div_nonneg (by linarith [hz.1]) (by linarith [hz.2])
  have floor:=Nat.floor_le (mul_nonneg (by positivity : 0≤(2:ℝ)^(396*B)) pos)
  have ceil:=Nat.lt_floor_add_one ((2:ℝ)^(396*B)*curve z)
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by simpa only [indexAt,mul_comm (curve z)] using floor),
    (lt_div_iff₀ (by positivity)).mpr (by simpa only [indexAt,mul_comm (curve z)] using ceil)⟩
end MinkowskiLocalSlopes.Mesh.Blocks

