import ExactReversalCensus
import OrdinaryReversalTest
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820

theorem finite_card_mod_four {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (noc:¬lowerContact f) (fin:(unitFixed f).Finite):(unitFixed f).ncard%4=1 := by
  obtain ⟨k,h⟩:=(exact_census_eventually hf noc fin).exists
  omega

#print axioms reversal_count_step
#print axioms reversal_counts_monotone
#print axioms crossing_card
#print axioms four_per_reversal
#print axioms detect_finite_fixed
#print axioms census_cap
#print axioms exact_census_eventually
#print axioms finite_card_mod_four
#print axioms mesh_error_of_ordinary
#print axioms reversed_iff_birth_or_budget
end MinkowskiSeparation.MixedGrowth.Chords

