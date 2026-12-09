#!/usr/bin/env bash
set -eu
workspace=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "$1" && pwd)
cd "$workspace"
sha256sum -c sha256.txt >/dev/null
python3 verify_minimum_representation.py
python3 verify_fourth_scaling.py
python3 verify_quartic_local_counts.py
python3 verify_all_quartic_pairs.py
python3 verify_exact_quartic_valuations.py
python3 verify_quartic_shell_series.py
python3 verify_quartic_mean.py
python3 verify_quartic_density.py
python3 verify_primitive_density.py
python3 verify_quartic_singletons.py
python3 verify_quartic_period_moments.py
python3 verify_quartic_box_law.py
python3 verify_coprime_quartic_law.py
python3 verify_primitive_valuation_laws.py
python3 verify_minimum_primitive_profile.py
python3 verify_quartic_square_tail.py
python3 verify_squarefree_density.py
python3 verify_unconditional_squarefree.py
python3 verify_prescribed_squarepart.py
python3 verify_least_primitive_multiplier.py
python3 verify_even_tunnell_height.py
python3 verify_hypotenuse_denominators.py
python3 verify_prime_nine_descent.py
python3 verify_eight_semiprimes.py
python3 verify_qin_class_pairs.py
python3 verify_prime_sized_boxes.py
python3 verify_even_twist_archive.py
python3 verify_twist_blocks.py
python3 verify_square_doubling.py
python3 verify_reflected_group.py
python3 verify_prime_prefix.py
python3 verify_complete_twist_values.py
python3 verify_even_twist_torsion.py
python3 verify_reflected_twist_limits.py
python3 verify_abel_cutoff.py
python3 verify_curve_period_growth.py
python3 verify_ordinary_twist.py
python3 verify_odd_prime_coefficients.py
python3 verify_arithmetic_curve_coefficients.py
python3 verify_curve_hasse.py
python3 verify_binomial_twist_coefficients.py
python3 verify_primary_gaussian_trace.py
python3 verify_gaussian_disks.py
python3 verify_reflected_half_disks.py
python3 verify_cusp_periods.py
python3 verify_periodic_cusps.py
python3 verify_accelerated_twists.py
python3 verify_short_fricke_cuts.py
python3 verify_nonsplit_norms.py
python3 verify_negative_twist_sign.py
python3 screen_kernel_horner.py
python3 verify_gaussian_census.py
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
  lean -j1 -s 65536 MO191889Verified.lean
  lean -j1 -s 65536 MinimumRepresentation.lean
  lean -j1 -s 65536 FourthPowerScaling.lean
  lean -j1 -s 65536 FourthPowerScalingConverse.lean
  lean -j1 -s 65536 QuarticRootLifting.lean
  lean -j1 -s 65536 QuarticLocalCounts.lean
  lean -j1 -s 65536 QuarticChineseCounts.lean
  lean -j1 -s 65536 PrimitiveQuarticPairs.lean
  lean -j1 -s 65536 QuarticMinimumDirections.lean
  lean -j1 -s 65536 QuarticPairDecomposition.lean
  lean -j1 -s 65536 SingularQuarticDescent.lean
  lean -j1 -s 65536 QuarticPairRecurrence.lean
  lean -j1 -s 65536 AllQuarticCounts.lean
  lean -j1 -s 65536 MinimumQuarticPairTotals.lean
  lean -j1 -s 65536 ExactQuarticValuations.lean
  lean -j1 -s 65536 QuarticValuationCRT.lean
  lean -j1 -s 65536 MinimumValuationProfile.lean
  lean -j1 -s 65536 QuarticShellRecurrence.lean
  lean -j1 -s 65536 QuarticShellSeries.lean
  lean -j1 -s 65536 QuarticSurvival.lean
  lean -j1 -s 65536 QuarticExpectedValue.lean
  lean -j1 -s 65536 QuarticResidueMean.lean
  lean -j1 -s 65536 SplitPrimeReciprocals.lean
  lean -j1 -s 65536 PowerfulQuarticSieve.lean
  lean -j1 -s 65536 QuarticSieveFractions.lean
  lean -j1 -s 65536 QuarticBoxDensity.lean
  lean -j1 -s 65536 PositiveCoprimeBoxes.lean
  lean -j1 -s 65536 PrimitiveQuarticDensity.lean
  lean -j1 -s 65536 QuarticSieveTails.lean
  lean -j1 -s 65536 QuarticSingletonPrimes.lean
  lean -j1 -s 65536 PrimitiveSingletonPrimes.lean
  lean -j1 -s 65536 QuarticSingletonCount.lean
  lean -j1 -s 65536 QuarticPrimePatterns.lean
  lean -j1 -s 65536 QuarticSingletonDistribution.lean
  lean -j1 -s 65536 QuarticBernoulliMoments.lean
  lean -j1 -s 65536 QuarticPeriodMoments.lean
  lean -j1 -s 65536 QuarticPeriodConcentration.lean
  lean -j1 -s 65536 PeriodicQuarticBoxLaw.lean
  lean -j1 -s 65536 QuarticPrimeBoxDistribution.lean
  lean -j1 -s 65536 QuarticPrimitiveLocalLaw.lean
  lean -j1 -s 65536 QuarticPrimitivePatterns.lean
  lean -j1 -s 65536 QuarticGcdTail.lean
  lean -j1 -s 65536 PositivePeriodicBoxLaw.lean
  lean -j1 -s 65536 PrimitiveSieveApproximation.lean
  lean -j1 -s 65536 PrimitivePatternFactors.lean
  lean -j1 -s 65536 QuarticCoprimePatternLaw.lean
  lean -j1 -s 65536 QuarticCoprimeLocalRates.lean
  lean -j1 -s 65536 CoprimeResidueEquidistribution.lean
  lean -j1 -s 65536 PrimitiveQuarticModulus.lean
  lean -j1 -s 65536 QuarticPrimePowerDensities.lean
  lean -j1 -s 65536 PrimitiveValuationLaws.lean
  lean -j1 -s 65536 CoprimePatternProduct.lean
  lean -j1 -s 65536 MinimumPrimitiveProfile.lean
  lean -j1 -s 65536 PrimitiveQuarticBoxDirections.lean
  lean -j1 -s 65536 QuarticPrimeSquareTails.lean
  lean -j1 -s 65536 QuarticLargeSquareBound.lean
  lean -j1 -s 65536 QuarticSquareTailLimit.lean
  lean -j1 -s 65536 QuarticSquarefreeLocal.lean
  lean -j1 -s 65536 QuarticSquarefreeProducts.lean
  lean -j1 -s 65536 PrimitiveSquarefreeQuartics.lean
  lean -j1 -s 65536 SquarefreeDensityError.lean
  lean -j1 -s 65536 PrimitiveBoxEulerProduct.lean
  lean -j1 -s 65536 UnconditionalSquarefreeQuartics.lean
  lean -j1 -s 65536 QuarticSquarefreeOutside.lean
  lean -j1 -s 65536 PrescribedQuarticSquarePart.lean
  lean -j1 -s 65536 MinimumQuarticSquarePart.lean
  lean -j1 -s 65536 UnboundedMinimumMultiples.lean
  lean -j1 -s 65536 MinimumMultiplierDirections.lean
  lean -j1 -s 65536 MinimumMultiplierFactors.lean
  lean -j1 -s 65536 LeastPrimitiveMinimumMultiplier.lean
  lean -j1 -s 65536 PrimitiveTriangleQuartic.lean
  lean -j1 -s 65536 TunnellParameterCensus.lean
  lean -j1 -s 65536 QuarticPrimeHeight.lean
  lean -j1 -s 65536 PrimeHeightSearch.lean
  lean -j1 -s 65536 HeightLinesGroup00.lean
  lean -j1 -s 65536 HeightLinesGroup01.lean
  lean -j1 -s 65536 HeightLinesGroup02.lean
  lean -j1 -s 65536 HeightLinesGroup03.lean
  lean -j1 -s 65536 HeightLinesGroup04.lean
  lean -j1 -s 65536 HeightLinesGroup05.lean
  lean -j1 -s 65536 HeightLinesGroup06.lean
  lean -j1 -s 65536 HeightLinesGroup07.lean
  lean -j1 -s 65536 HeightLinesGroup08.lean
  lean -j1 -s 65536 HeightLinesGroup09.lean
  lean -j1 -s 65536 HeightLinesGroup10.lean
  lean -j1 -s 65536 HeightLinesGroup11.lean
  lean -j1 -s 65536 HeightLinesGroup12.lean
  lean -j1 -s 65536 HeightLinesGroup13.lean
  lean -j1 -s 65536 HeightLinesGroup14.lean
  lean -j1 -s 65536 HeightLinesGroup15.lean
  lean -j1 -s 65536 HeightLinesGroup16.lean
  lean -j1 -s 65536 HeightLinesGroup17.lean
  lean -j1 -s 65536 HeightLinesGroup18.lean
  lean -j1 -s 65536 HeightLinesGroup19.lean
  lean -j1 -s 65536 HeightLinesGroup20.lean
  lean -j1 -s 65536 HeightLinesGroup21.lean
  lean -j1 -s 65536 HeightLinesGroup22.lean
  lean -j1 -s 65536 HeightLinesGroup23.lean
  lean -j1 -s 65536 HeightLinesGroup24.lean
  lean -j1 -s 65536 HeightLinesGroup25.lean
  lean -j1 -s 65536 AllPrimeHeightLines.lean
  lean -j1 -s 65536 OppositeParityQuartic.lean
  lean -j1 -s 65536 DiagonalQuarticCovers.lean
  lean -j1 -s 65536 HypotenuseProgression.lean
  lean -j1 -s 65536 PrimitiveHypotenuseCover.lean
  lean -j1 -s 65536 FactoredHypotenuseSearch.lean
  lean -j1 -s 65536 HypotenuseDenominatorBound.lean
  lean -j1 -s 65536 TwoIsogenyQuartics.lean
  lean -j1 -s 65536 DenominatorGroup00.lean
  lean -j1 -s 65536 DenominatorGroup01.lean
  lean -j1 -s 65536 DenominatorGroup02.lean
  lean -j1 -s 65536 DenominatorGroup03.lean
  lean -j1 -s 65536 DenominatorGroup04.lean
  lean -j1 -s 65536 DenominatorGroup05.lean
  lean -j1 -s 65536 DenominatorGroup06.lean
  lean -j1 -s 65536 DenominatorGroup07.lean
  lean -j1 -s 65536 DenominatorGroup08.lean
  lean -j1 -s 65536 DenominatorGroup09.lean
  lean -j1 -s 65536 DenominatorGroup10.lean
  lean -j1 -s 65536 DenominatorGroup11.lean
  lean -j1 -s 65536 DenominatorGroup12.lean
  lean -j1 -s 65536 DenominatorGroup13.lean
  lean -j1 -s 65536 DenominatorGroup14.lean
  lean -j1 -s 65536 DenominatorGroup15.lean
  lean -j1 -s 65536 DenominatorGroup16.lean
  lean -j1 -s 65536 DenominatorGroup17.lean
  lean -j1 -s 65536 DenominatorGroup18.lean
  lean -j1 -s 65536 DenominatorGroup19.lean
  lean -j1 -s 65536 DenominatorGroup20.lean
  lean -j1 -s 65536 DenominatorGroup21.lean
  lean -j1 -s 65536 DenominatorGroup22.lean
  lean -j1 -s 65536 DenominatorGroup23.lean
  lean -j1 -s 65536 DenominatorGroup24.lean
  lean -j1 -s 65536 DenominatorGroup25.lean
  lean -j1 -s 65536 DenominatorGroup26.lean
  lean -j1 -s 65536 DenominatorGroup27.lean
  lean -j1 -s 65536 DenominatorGroup28.lean
  lean -j1 -s 65536 DenominatorGroup29.lean
  lean -j1 -s 65536 DenominatorGroup30.lean
  lean -j1 -s 65536 DenominatorGroup31.lean
  lean -j1 -s 65536 AllHypotenuseCovers.lean
  lean -j1 -s 65536 ModSixteenPrimeDivisors.lean
  lean -j1 -s 65536 QuadraticNormResidues.lean
  lean -j1 -s 65536 HalfDifferenceFactors.lean
  lean -j1 -s 65536 OddNegativeQuartic.lean
  lean -j1 -s 65536 PrimeKernelAssignments.lean
  lean -j1 -s 65536 DiagonalPrimeObstructions.lean
  lean -j1 -s 65536 PrincipalPrimeDescent.lean
  lean -j1 -s 65536 PrimeNineModSixteen.lean
  lean -j1 -s 65536 FiniteDiagonalWeights.lean
  lean -j1 -s 65536 SemiprimeDiagonalPruning.lean
  lean -j1 -s 65536 DistinctDiagonalResidues.lean
  lean -j1 -s 65536 EightSemiprimeAreas.lean
  lean -j1 -s 65536 RemainingTunnellAreas.lean
  lean -j1 -s 65536 ReducedClassFormCounts.lean
  lean -j1 -s 65536 ReducedFormCountBatches.lean
  lean -j1 -s 65536 ReducedClassNumberCensus.lean
  lean -j1 -s 65536 ThreeQuarticCovers.lean
  lean -j1 -s 65536 RecoverQuarticCovers.lean
  lean -j1 -s 65536 QuarticCoverSieve.lean
  lean -j1 -s 65536 CoverBox1601.lean
  lean -j1 -s 65536 CoverBox3889.lean
  lean -j1 -s 65536 CoverBox4049.lean
  lean -j1 -s 65536 CoverBox4801.lean
  lean -j1 -s 65536 CoverBox5153.lean
  lean -j1 -s 65536 CoverBox5233.lean
  lean -j1 -s 65536 CoverBox5441.lean
  lean -j1 -s 65536 CoverBox5569.lean
  lean -j1 -s 65536 CoverBox5857.lean
  lean -j1 -s 65536 CoverBox6337.lean
  lean -j1 -s 65536 CoverBox6529.lean
  lean -j1 -s 65536 CoverBox7121.lean
  lean -j1 -s 65536 CoverBox7841.lean
  lean -j1 -s 65536 CoverBox8209.lean
  lean -j1 -s 65536 CoverBox8353.lean
  lean -j1 -s 65536 CoverBox8369.lean
  lean -j1 -s 65536 CoverBox8513.lean
  lean -j1 -s 65536 CoverBox8609.lean
  lean -j1 -s 65536 CoverBox8641.lean
  lean -j1 -s 65536 CoverBox9137.lean
  lean -j1 -s 65536 CoverBox9473.lean
  lean -j1 -s 65536 CoverBox9521.lean
  lean -j1 -s 65536 CoverBox9601.lean
  lean -j1 -s 65536 PrimeSizedQuarticBoxes.lean
  lean -j1 -s 65536 EvenTwistSymbols.lean
  lean -j1 -s 65536 NormalizedEvenSymbol.lean
  lean -j1 -s 65536 TwistBatch0.lean
  lean -j1 -s 65536 TwistBatch1.lean
  lean -j1 -s 65536 TwistBatch2.lean
  lean -j1 -s 65536 TwistValueBlocks.lean
  lean -j1 -s 65536 CanonicalTwistWalk.lean
  lean -j1 -s 65536 TwistValue1241.lean
  lean -j1 -s 65536 SquareAbscissaDoubling.lean
  lean -j1 -s 65536 ReflectedTwistWalk.lean
  lean -j1 -s 65536 HalfTwistSums.lean
  lean -j1 -s 65536 PrimePrefixInventory.lean
  lean -j1 -s 65536 TwistThetaTable.lean
  lean -j1 -s 65536 TwistGroupDoubling.lean
  lean -j1 -s 65536 EvenTwistTorsion.lean
  lean -j1 -s 65536 PrimitiveJacobiTwists.lean
  lean -j1 -s 65536 JacobiFourierPeriods.lean
  lean -j1 -s 65536 ReflectedTwistLimits.lean
  lean -j1 -s 65536 AbelSquareCutoff.lean
  lean -j1 -s 65536 AbelPacketApproximation.lean
  lean -j1 -s 65536 WeightTwoRadialLimits.lean
  lean -j1 -s 65536 EllipticCoefficientGrowth.lean
  lean -j1 -s 65536 QuadraticEulerBounds.lean
  lean -j1 -s 65536 LocalEllipticEulerBounds.lean
  lean -j1 -s 65536 PrimeIndexedEulerProduct.lean
  lean -j1 -s 65536 RationalCurveEulerGrowth.lean
  lean -j1 -s 65536 ComplexPeriodSymbols.lean
  lean -j1 -s 65536 ComplexCuspPath.lean
  lean -j1 -s 65536 ConditionalTwistAbel.lean
  lean -j1 -s 65536 ConvexAbelWeights.lean
  lean -j1 -s 65536 OddGoodCurveModels.lean
  lean -j1 -s 65536 OddAffineTraces.lean
  lean -j1 -s 65536 IntegralScaleChange.lean
  lean -j1 -s 65536 IntegralShortCurveChange.lean
  lean -j1 -s 65536 OddMinimalReduction.lean
  lean -j1 -s 65536 AffineChangeCardinality.lean
  lean -j1 -s 65536 OddPrimeCurveCoefficients.lean
  lean -j1 -s 65536 CompleteTwistArithmetic.lean
  lean -j1 -s 65536 TunnellModularIdentity.lean
  lean -j1 -s 65536 InertPrimeTwists.lean
  lean -j1 -s 65536 TwoSquareCoefficientSupport.lean
  lean -j1 -s 65536 TwoAdicInvariantObstruction.lean
  lean -j1 -s 65536 EvenCurveCoefficients.lean
  lean -j1 -s 65536 ArithmeticCurveCoefficients.lean
  lean -j1 -s 65536 StrictCurveCoefficientBounds.lean
  lean -j1 -s 65536 QuarticTraceCharacters.lean
  lean -j1 -s 65536 SplitPrimeJacobiTrace.lean
  lean -j1 -s 65536 CurvePrimeHasseBound.lean
  lean -j1 -s 65536 CurveDivisorBound.lean
  lean -j1 -s 65536 TwistAbsoluteHalfPlane.lean
  lean -j1 -s 65536 SplitTraceBinomial.lean
  lean -j1 -s 65536 ExactSplitPrimeTrace.lean
  lean -j1 -s 65536 ExactCoefficientSupport.lean
  lean -j1 -s 65536 OrdinaryDirichletLimit.lean
  lean -j1 -s 65536 QuartetsInPrimeField.lean
  lean -j1 -s 65536 SplitTraceQuartets.lean
  lean -j1 -s 65536 PrimarySplitPrimeSign.lean
  lean -j1 -s 65536 GaussianJacobiCoordinates.lean
  lean -j1 -s 65536 UniqueSplitTraceCoordinate.lean
  lean -j1 -s 65536 GaussianPrimePowerTrace.lean
  lean -j1 -s 65536 GaussianNormShells.lean
  lean -j1 -s 65536 GaussianShellFactors.lean
  lean -j1 -s 65536 GaussianShellRecurrences.lean
  lean -j1 -s 65536 GaussianHeckeIdentity.lean
  lean -j1 -s 65536 WeightedGaussianDisks.lean
  lean -j1 -s 65536 ReflectedGaussianFibers.lean
  lean -j1 -s 65536 PeriodicGaussianWeights.lean
  lean -j1 -s 65536 HalfDiskCentralLimit.lean
  lean -j1 -s 65536 AbelIntegralTail.lean
  lean -j1 -s 65536 QuantitativeTwistLimit.lean
  lean -j1 -s 65536 PeriodicDiskFourier.lean
  lean -j1 -s 65536 DistributionAtCusps.lean
  lean -j1 -s 65536 CuspDistributionLimits.lean
  lean -j1 -s 65536 CuspHeckeOrbit.lean
  lean -j1 -s 65536 QuarterThetaPositivity.lean
  lean -j1 -s 65536 GaussianHeatTrace.lean
  lean -j1 -s 65536 PositiveCentralPeriod.lean
  lean -j1 -s 65536 BaseCuspPositive.lean
  lean -j1 -s 65536 QuarterFricke.lean
  lean -j1 -s 65536 CentralFrickePeriod.lean
  lean -j1 -s 65536 ResidueKernelDecay.lean
  lean -j1 -s 65536 CosetHeatExpansion.lean
  lean -j1 -s 65536 WeightedCosetHeat.lean
  lean -j1 -s 65536 UnconditionalPeriodicLimits.lean
  lean -j1 -s 65536 AllCuspRadialLimits.lean
  lean -j1 -s 65536 RadialHeckeDistribution.lean
  lean -j1 -s 65536 BinaryJacobiFourier.lean
  lean -j1 -s 65536 CosetHeatDuality.lean
  lean -j1 -s 65536 QuarterResidueTransform.lean
  lean -j1 -s 65536 TwistResiduePhases.lean
  lean -j1 -s 65536 ReflectedTwistHeat.lean
  lean -j1 -s 65536 SplitTwistFricke.lean
  lean -j1 -s 65536 AcceleratedTwistPeriod.lean
  lean -j1 -s 65536 OrdinaryFrickeValue.lean
  lean -j1 -s 65536 GeometricTwistTail.lean
  lean -j1 -s 65536 FiniteFrickeTwists.lean
  lean -j1 -s 65536 ProjectiveNormBalance.lean
  lean -j1 -s 65536 ProjectiveNormFourier.lean
  lean -j1 -s 65536 PrimeNormEigenvalue.lean
  lean -j1 -s 65536 CoprimeNormFourier.lean
  lean -j1 -s 65536 SquarefreeNormEigenvalue.lean
  lean -j1 -s 65536 SquarefreeTwistPeriods.lean
  lean -j1 -s 65536 SquarefreeCentralCuts.lean
  lean -j1 -s 65536 NegativeTwistTransform.lean
  lean -j1 -s 65536 NegativeTwistCentralZero.lean
  lean -j1 -s 65536 OddSquarefreeCentralSign.lean
  lean -j1 -s 65536 FastCurveCoefficients.lean
  lean -j1 -s 65536 FixedHornerLower.lean
  lean -j1 -s 65536 FrickeHornerCertificate.lean
  lean -j1 -s 65536 FactoredCurveRecursion.lean
  lean -j1 -s 65536 FactoredHornerCheck.lean
  lean -j1 -s 65536 PositiveTwist41.lean
  lean -j1 -s 65536 RadialBlock73.lean
  lean -j1 -s 65536 RadialBlock89.lean
  lean -j1 -s 65536 RadialBlock137.lean
  lean -j1 -s 65536 RadialBlock233.lean
  lean -j1 -s 65536 RadialBlock241.lean
  lean -j1 -s 65536 RadialBlock281.lean
  lean -j1 -s 65536 RadialBlock313.lean
  lean -j1 -s 65536 RadialBlock353.lean
  lean -j1 -s 65536 RadialBlock401.lean
  lean -j1 -s 65536 FirstTenRadialCerts.lean
  lean -j1 -s 65536 GaussianNormDescent.lean
  lean -j1 -s 65536 GaussianMinimum.lean
' bash "$workspace"
