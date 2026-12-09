#!/usr/bin/env bash
set -eu
export LEAN_NAT_MAX_SIZE=536870912
workspace=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "$1" && pwd)
cd "$workspace"
sha256sum --quiet -c sha256.txt
python3 verify_separation.py
python3 verify_rational_jumps.py
python3 verify_bounded_tree.py
python3 verify_tail_chart.py
python3 verify_nondyadic_shadows.py
python3 verify_binary_runs.py
python3 verify_signed_extension.py
python3 verify_fan_cutoff.py
python3 verify_signed_area.py
python3 verify_canonical_digits.py
python3 verify_fan_decisions.py
python3 verify_envelope_peaks.py
python3 verify_excursion.py
python3 verify_extended_farey.py
python3 verify_fourfold.py
python3 verify_signed_runs.py
python3 verify_mixed_growth.py
python3 verify_vertex_fans.py
python3 verify_normal_cells.py
python3 verify_exceptional_census.py
python3 verify_dyadic_fans.py
python3 verify_tangent_pairs.py
python3 verify_contact_hulls.py
python3 contact_return_bound.py
python3 verify_reversal_rows.py
python3 farey_return_directive.py
python3 verify_reversal_descent.py
python3 verify_swap_identities.py
python3 verify_contact_swap_frontier.py
python3 verify_fan_prefixes.py
python3 verify_billion_farey.py
python3 verify_ten_million.py
python3 verify_seed_extrema.py
python3 verify_displacement_numerators.py
python3 verify_fixed_enclosures.py
python3 verify_global_dyadic_returns.py
python3 verify_successive_returns.py
python3 verify_palindrome_factors.py
python3 verify_peak_swaps.py
python3 verify_recurrent_witnesses.py
python3 verify_periodic_rigidity.py
python3 verify_forbidden_covers.py
python3 verify_signed_covers.py
python3 verify_two_billion_farey.py
python3 verify_directed_tails.py
python3 verify_fixed_packing.py
python3 verify_swap_margin.py
python3 verify_two_periods.py
python3 verify_prefix_growth.py
python3 verify_orbit_ladders.py
python3 verify_sliding_four.py
python3 verify_continuant_frequency.py
python3 verify_equal_runs.py
python3 verify_sharp_continuant.py
python3 verify_run_length_score.py
python3 verify_farey_return_coding.py
python3 verify_mixed_return_cutoff.py
python3 verify_farey_loop_traces.py
python3 verify_farey_contact_isolation.py
python3 verify_all_length_contact_balance.py
python3 verify_trace_drift_budget.py
python3 verify_uniform_contact_frequency.py
python3 verify_oriented_contact_windows.py
python3 verify_selected_cutoffs.py
python3 verify_two_step_budget.py
python3 verify_fixed_contact_census.py
python3 verify_unit_fixed_set.py
python3 verify_bounded_ratio_windows.py
python3 verify_density_reversal_rows.py
python3 verify_first_fan_threshold.py
python3 verify_ordered_ancestor_floor.py
python3 verify_twelve_million_frontier.py
python3 verify_signed_walk_floor.py
python3 verify_twenty_million_frontier.py
python3 verify_generated_prefix.py
python3 verify_extremal_fibonacci.py
python3 verify_extremal_prefix_decision.py
python3 verify_minimum_prefix_height.py
python3 verify_simultaneous_split.py
python3 verify_arithmetic_split.py
python3 verify_quotient_split.py
python3 verify_oriented_split.py
python3 verify_farey_orbit_chains.py
python3 verify_rational_levels.py
python3 verify_row_sweeps.py
python3 verify_relative_overlap.py
python3 verify_pruned_frontier.py
python3 verify_central_rays.py
python3 verify_rational_ray_chains.py
python3 verify_full_farey_history.py
python3 verify_first_reversal_residues.py
python3 verify_dyadic_orbit_alternative.py
python3 verify_odd_part_reversals.py
python3 verify_periodic_phase.py
python3 verify_confined_locus.py
python3 verify_thirty_two_million_frontier.py
python3 verify_continuant_return.py
python3 verify_barrier_envelope.py
python3 verify_golden_extremal.py
python3 verify_quadrillion_phase.py
python3 verify_oriented_criterion.py
python3 verify_rational_secant_covers.py
python3 verify_four_slope_covers.py
python3 verify_sibling_slope_ceiling.py
python3 verify_four_billion_farey.py
python3 verify_farey_oscillation_cones.py
python3 verify_unit_slope_covers.py
python3 verify_steep_farey_endpoints.py
python3 verify_hundred_million.py
diff -u denominator-chart-32768.json <(python3 denominator_chart.py 32768)
cd "$checkout"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$1:$LEAN_PATH"
  while IFS= read -r mod; do
    src="$mod.lean"
    if [ ! -s "$mod.olean" ] || [ "$src" -nt "$mod.olean" ]; then
      echo "Checking $mod"
      lean -j1 -s 65536 -o "$mod.olean" "$src"
    fi
  done < build-order.txt
  lean -j1 -s 65536 RationalJumpAudit.lean
  lean -j1 -s 65536 BoundedTreeCertificate.lean
  lean -j1 -s 65536 TailChartAudit.lean
  lean -j1 -s 65536 RationalShadowAudit.lean
  lean -j1 -s 65536 ShellSearchAudit.lean
  lean -j1 -s 65536 SignedBisectionAudit.lean
  lean -j1 -s 65536 SingleTestAudit.lean
  lean -j1 -s 65536 CanonicalAreaAudit.lean
  lean -j1 -s 65536 CanonicalDigitAudit.lean
  lean -j1 -s 65536 FiniteFanGeometryAudit.lean
  lean -j1 -s 65536 CriticalEnvelopeAudit.lean
  lean -j1 -s 65536 ExcursionAudit.lean
  lean -j1 -s 65536 FiveMillionAudit.lean
  lean -j1 -s 65536 FourfoldAudit.lean
  lean -j1 -s 65536 RunSwitchAudit.lean
  lean -j1 -s 65536 InverseExponentAudit.lean
  lean -j1 -s 65536 OneSidedExponentAudit.lean
  lean -j1 -s 65536 UniformNormalAudit.lean
  lean -j1 -s 65536 ExceptionalCensusAudit.lean
  lean -j1 -s 65536 DyadicFanAudit.lean
  lean -j1 -s 65536 SevenPointAudit.lean
  lean -j1 -s 65536 ContactChordAudit.lean
  lean -j1 -s 65536 ContactReturnAudit.lean
  lean -j1 -s 65536 ReversalAudit.lean
  lean -j1 -s 65536 ContactFrequencyAudit.lean
  lean -j1 -s 65536 FlatAndAdjacentAudit.lean
  lean -j1 -s 65536 SwapContactAudit.lean
  lean -j1 -s 65536 ReversalCountAudit.lean
  lean -j1 -s 65536 EighthReversalAudit.lean
  lean -j1 -s 65536 SturmianContactAudit.lean
  lean -j1 -s 65536 SupportedWordsAudit.lean
  lean -j1 -s 65536 DyadicReturnAudit.lean
  lean -j1 -s 65536 SupportedSpectrumAudit.lean
  lean -j1 -s 65536 DyadicNumeratorAudit.lean
  lean -j1 -s 65536 ComputableOccupancyAudit.lean
  lean -j1 -s 65536 GlobalDyadicAudit.lean
  lean -j1 -s 65536 SuccessiveReturnAudit.lean
  lean -j1 -s 65536 ForbiddenContextAudit.lean
  lean -j1 -s 65536 PeakFilterAudit.lean
  lean -j1 -s 65536 RecurrentWitnessAudit.lean
  lean -j1 -s 65536 CrossingRigidityAudit.lean
  lean -j1 -s 65536 FiniteCoverAudit.lean
  lean -j1 -s 65536 SignedCoverAudit.lean
  lean -j1 -s 65536 DriftCoverJumps.lean
  lean -j1 -s 65536 RationalTailAudit.lean
  lean -j1 -s 65536 FixedPackingAudit.lean
  lean -j1 -s 65536 ContactMarginAudit.lean
  lean -j1 -s 65536 PeriodicContactAudit.lean
  lean -j1 -s 65536 PrefixGrowthAudit.lean
  lean -j1 -s 65536 SeedEscapeAudit.lean
  lean -j1 -s 65536 SlidingFourAudit.lean
  lean -j1 -s 65536 ContinuantFrequencyAudit.lean
  lean -j1 -s 65536 EqualRunAudit.lean
  lean -j1 -s 65536 SharpContinuantAudit.lean
  lean -j1 -s 65536 LengthScoreCriterion.lean
  lean -j1 -s 65536 RauzyReturnAudit.lean
  lean -j1 -s 65536 EventualReturnOrdering.lean
  lean -j1 -s 65536 FixedReturnEigencones.lean
  lean -j1 -s 65536 FareyContactIsolation.lean
  lean -j1 -s 65536 AllLengthContactBalance.lean
  lean -j1 -s 65536 TraceDriftBudget.lean
  lean -j1 -s 65536 TraceSlopeEnclosure.lean
  lean -j1 -s 65536 OrientedContactFrequency.lean
  lean -j1 -s 65536 FastSelectedCutoff.lean
  lean -j1 -s 65536 SelectedStageCutoffs.lean
  lean -j1 -s 65536 FixedContactExcluded.lean
  lean -j1 -s 65536 ComputableUnitFixedSet.lean
  lean -j1 -s 65536 BoundedSimultaneousRationals.lean
  lean -j1 -s 65536 PositiveDensityReversalRows.lean
  lean -j1 -s 65536 NearSharpFirstFan.lean
  lean -j1 -s 65536 ContactConsequences.lean
  lean -j1 -s 65536 OrderedRationalSeparation.lean
  lean -j1 -s 65536 FareyFrontier12000000Audit.lean
  lean -j1 -s 65536 SignedRationalSeparation.lean
  lean -j1 -s 65536 FareyFrontier20000000Audit.lean
  lean -j1 -s 65536 GeneratedLowerPrefix.lean
  lean -j1 -s 65536 ExtremalFibonacciSeparation.lean
  lean -j1 -s 65536 ExtremalPrefixDecision.lean
  lean -j1 -s 65536 MinimumHeightAudit.lean
  lean -j1 -s 65536 AlignedSplitAudit.lean
  lean -j1 -s 65536 ArithmeticSplitAudit.lean
  lean -j1 -s 65536 TwoStepSeparationAudit.lean
  lean -j1 -s 65536 SplitImageHullAudit.lean
  lean -j1 -s 65536 FareyOrbitChainAudit.lean
  lean -j1 -s 65536 RationalLevelAudit.lean
  lean -j1 -s 65536 ClippedRowAudit.lean
  lean -j1 -s 65536 RelativeOverlapAudit.lean
  lean -j1 -s 65536 PrunedFrontierAudit.lean
  lean -j1 -s 65536 CentralRayAudit.lean
  lean -j1 -s 65536 RationalRayAudit.lean
  lean -j1 -s 65536 FullHistoryAudit.lean
  lean -j1 -s 65536 FirstReversalResidueAudit.lean
  lean -j1 -s 65536 DyadicOrbitAlternativeAudit.lean
  lean -j1 -s 65536 OddPartReversalAudit.lean
  lean -j1 -s 65536 PeriodicPhaseAudit.lean
  lean -j1 -s 65536 ConfinedLocusAudit.lean
  lean -j1 -s 65536 ConfinedFrontier32000000.lean
  lean -j1 -s 65536 ContinuantReturnAudit.lean
  lean -j1 -s 65536 CalibratedBarrierEnvelope.lean
  lean -j1 -s 65536 GoldenGapAudit.lean
  lean -j1 -s 65536 QuadrillionPhaseAudit.lean
  lean -j1 -s 65536 OrientedCriterionAudit.lean
  lean -j1 -s 65536 RationalSecantAudit.lean
  lean -j1 -s 65536 ThreeSlopeAudit.lean
  lean -j1 -s 65536 SlopeTwoAudit.lean
  lean -j1 -s 65536 AttractorsAndChordsAudit.lean
  lean -j1 -s 65536 TwoThresholdAudit.lean
' bash "$workspace"
