import IntegralShortCurveChange
namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum

variable (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K:Type*) [Field K] [Algebra R K] [IsFractionRing R K]

theorem base_map {R F:Type*} [CommRing R] [CommRing F] (g:R →+* F):
    (baseCurve R).map g=baseCurve F:=by ext <;> simp [baseCurve,map_ofNat]

theorem odd_minimal_reduction (two:IsUnit (2:R)):
    ∃D:VariableChange (IsLocalRing.ResidueField R),
      D • baseCurve _ = ((baseCurve K).minimal R).reduction R:=by
  let E:=baseCurve K
  let S:=E.minimal R
  let W:=integralModel R S
  let C:VariableChange K:=(E.exists_isMinimal R).choose
  have orig:C • E=W.baseChange K:=(baseChange_integralModel_eq R S).symm
  have good:HasGoodReduction R S:=(base_odd_good R K two).2
  have val: (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K W.Δ)=1:=by
    rw [integralModel_Δ_eq];exact good.goodReduction
  have unit:IsUnit W.Δ:=IsLocalRing.notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp val)
  obtain ⟨D,eq⟩:=integral_base_variable_change two W unit C orig
  have same:D • baseCurve R=W:=by
    apply WeierstrassCurve.map_injective (f:=algebraMap R K) (IsFractionRing.injective R K)
    change (D • baseCurve R).map (algebraMap R K)=W.map (algebraMap R K)
    rw [←map_variableChange,base_map,eq];exact orig
  refine ⟨D.map (IsLocalRing.residue R),?_⟩
  rw [←base_map (IsLocalRing.residue R),map_variableChange,same]
  rfl
#print axioms odd_minimal_reduction
end PowerfulEuclid.CoefficientGrowth

