import ExactTailCutoff
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set

theorem five_iff_directed_tails : (type_of% @OMA.S_oeis_a048820.main) ↔
    ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ r y:ℚ,r∈Icc 0 1 → y∈Icc (5/12:ℚ) (3/7) →
      (y:ℝ)=f (r:ℝ) → r≠y → effectiveTail f r y:=by
  rw [five_iff_signed_covers]
  exact forall_congr' (fun _=>forall_congr' (fun hf=>(unique_iff_signed_covers hf).symm.trans (unique_iff_all_tails hf)))

#print axioms quarter_gap_comparison
#print axioms quarter_spatial_shape
#print axioms quarter_drift_test
#print axioms dyadic_inner_interval
#print axioms quarter_drift_vertex
#print axioms fixed_interval_drift
#print axioms uniform_fixed_hole
#print axioms compact_zeros
#print axioms next_positive_zero
#print axioms previous_negative_zero
#print axioms sided_witness_of_hit
#print axioms directed_drift_bound
#print axioms covered_between_fixed
#print axioms signed_cover_diameter
#print axioms tail_at_fixed
#print axioms fixed_pair_rejects_tail
#print axioms pair_has_rational_drift
#print axioms tail_from_full_at
#print axioms unique_iff_all_tails
#print axioms tail_cutoff_iff
#print axioms tail_cutoff_real
#print axioms sided_cutoff_mono
#print axioms rational_tail_mono
#print axioms effective_at_minimum
#print axioms unique_rational_covers
#print axioms certified_tail_range
#print axioms five_iff_directed_tails
end MinkowskiSeparation.MixedGrowth.Chords

