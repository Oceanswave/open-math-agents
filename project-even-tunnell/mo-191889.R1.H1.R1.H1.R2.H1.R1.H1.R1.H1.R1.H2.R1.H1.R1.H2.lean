import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib
/-! Use multiplicativity of the actual elliptic Euler product. Polynomial coefficient growth only needs to be verified on positive prime powers. Credit: @Oceanswave. -/
namespace PowerfulEuclid.CoefficientGrowth
open ArithmeticFunction WeierstrassCurve

theorem local_multiplicative (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W:WeierstrassCurve K):
    IsMultiplicative (W.localEulerFactor R):=by
  let q:=Nat.card (IsLocalRing.ResidueField R)
  let P:=W.localPowerSeries R
  have h:P.constantCoeff=1:=by simp [P,localPowerSeries]
  change IsMultiplicative (ofPowerSeries q P)
  by_cases big:1<q
  · letI:Finite (IsLocalRing.ResidueField R):=Nat.finite_of_card_ne_zero (by change q≠0;omega)
    letI:=Fintype.ofFinite (IsLocalRing.ResidueField R)
    have prime:IsPrimePow q:=by simpa [q,Nat.card_eq_fintype_card] using FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)
    exact isMultiplicative_ofPowerSeries_of_isPrimePow q prime P h
  · have eq:ofPowerSeries q P=1:=by
      ext n
      simp [ofPowerSeries,big,h]
    rw [eq];exact isMultiplicative_one

theorem curve_multiplicative {K:Type*} [Field K] [NumberField K] (W:WeierstrassCurve K):
    IsMultiplicative W.LFunction:=by
  apply isMultiplicative_eulerProduct
  intro place
  exact local_multiplicative _ _

end PowerfulEuclid.CoefficientGrowth
theorem OMA.solution:OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2:=fun W=>PowerfulEuclid.CoefficientGrowth.curve_multiplicative W
