import FixedSetPacking
import Mathlib.Topology.MetricSpace.CoveringNumbers
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set Metric
open scoped ENNReal NNReal

theorem finite_fixed_net {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b δ:ℝ}
    (dp:0<δ) (scale:δ≤b-a):
    ∃ S:Finset ℝ,(S.card:ℝ)≤64*((b-a)/δ)^fixedExponent ∧
      (∀ y∈S,y∈Icc a b ∧ y∈Icc (0:ℝ) 1 ∧ f y=y) ∧
      ∀ x∈Icc a b,x∈Icc (0:ℝ) 1 → f x=x → ∃ y∈S,|x-y|≤δ:=by
  classical
  let A:={x∈Icc a b | x∈Icc (0:ℝ) 1 ∧ f x=x}
  let d:ℝ≥0:=⟨δ,dp.le⟩
  have dpos:0<d:=dp
  have tb:TotallyBounded A:=isCompact_Icc.totallyBounded.subset (show A ⊆ Icc a b from fun _ w=>w.1)
  obtain ⟨C,_,hfin,hcov⟩:=exists_finite_isCover_of_totallyBounded (ε:=d/2) (by positivity) tb
  have lim:=packingNumber_two_mul_le_externalCoveringNumber (d/2) A
  rw [show 2*(d/2)=d by ring] at lim
  have nt:packingNumber d A≠⊤:=(lim.trans_lt (hcov.externalCoveringNumber_le_encard.trans_lt hfin.encard_lt_top)).ne
  let P:=maximalSeparatedSet d A
  have sub:P⊆A:=maximalSeparatedSet_subset
  have pc:IsCover d A P:=isCover_maximalSeparatedSet nt
  have ps:IsSeparated d P:=isSeparated_maximalSeparatedSet
  have fin:P.Finite:=encard_ne_top_iff.mp ((encard_maximalSeparatedSet nt).trans_ne nt)
  let S:=fin.toFinset
  have mem (x:ℝ):x∈S ↔ x∈P:=fin.mem_toFinset
  have sepa:∀ x∈S,∀ y∈S,x < y → δ≤y-x:=by
    intro x wx y wy lt
    have h:=ps ((mem x).mp wx) ((mem y).mp wy) lt.ne
    change (d:ℝ≥0∞) < edist x y at h
    rw [←ENNReal.ofReal_coe_nnreal,edist_dist] at h
    have cmp:δ < dist x y:=(ENNReal.ofReal_lt_ofReal_iff_of_nonneg dp.le).mp h
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr lt),neg_sub] at cmp
    exact cmp.le
  have hits:∀ y∈S,y∈Icc a b ∧ y∈Icc (0:ℝ) 1 ∧ f y=y:=fun x wx=>sub ((mem x).mp wx)
  refine ⟨S,?_,hits,?_⟩
  · by_cases big:1<S.card
    · exact fixed_packing hf dp S (fun x wx=>(hits x wx).2) sepa (fun x wx=>(hits x wx).1) big
    · have num:(S.card:ℝ)≤1:=by exact_mod_cast le_of_not_gt big
      have wt:=Real.one_le_rpow ((one_le_div dp).mpr scale) (show 0≤fixedExponent by norm_num [fixedExponent])
      linarith only [num,wt]
  · intro x w unit fx
    obtain ⟨y,wy,h⟩:=pc (show x∈A from ⟨w,unit,fx⟩)
    change edist x y ≤ (d:ℝ≥0∞) at h
    rw [←ENNReal.ofReal_coe_nnreal,edist_dist] at h
    have cmp:dist x y ≤ δ:=(ENNReal.ofReal_le_ofReal_iff dp.le).mp h
    exact ⟨y,(mem y).mpr wy,by simpa only [Real.dist_eq] using cmp⟩

#print axioms finite_fixed_net
end MinkowskiSeparation.MixedGrowth.Chords

