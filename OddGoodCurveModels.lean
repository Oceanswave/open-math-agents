import RationalCurveEulerGrowth
namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum

variable (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K:Type*) [Field K] [Algebra R K] [IsFractionRing R K]
local notation "v₀" => IsDiscreteValuationRing.maximalIdeal R

theorem good_model_of_unit (W:WeierstrassCurve R) (unit:IsUnit W.Δ):
    (W.baseChange K).HasGoodReduction R ∧ ((W.baseChange K).minimal R).HasGoodReduction R:=by
  let E:=W.baseChange K
  letI integ:E.IsIntegral R:=⟨W,rfl⟩
  have vE:(v₀).valuation K E.Δ=1:=by
    change (v₀).valuation K ((W.map (algebraMap R K)).Δ)=1
    rw [map_Δ,valuation_eq_one_iff_notMem]
    exact IsLocalRing.notMem_maximalIdeal.mpr unit
  have valE:(valuation_Δ_aux R E).val=1:=(valuation_Δ_aux_eq_of_isIntegral R E).trans vE
  let C:VariableChange K:=(E.exists_isMinimal R).choose
  let S:=C • E
  letI mins:IsMinimal R S:=(E.exists_isMinimal R).choose_spec
  have Etop:IsMinimal R E:=by
    refine ⟨⟨by simpa using integ,?_⟩⟩
    intro D _ _
    simp only [one_smul]
    exact (valuation_Δ_aux R (D • E)).property.trans_eq valE.symm
  have lt:S=C • E:=rfl
  have inv:C⁻¹ • S=E:=by rw [lt,inv_smul_smul]
  have bound:valuation_Δ_aux R ((1:VariableChange K) • S)≤valuation_Δ_aux R (C⁻¹ • S):=by
    rw [one_smul,inv]
    exact (valuation_Δ_aux R S).property.trans_eq valE.symm
  have high:=mins.val_Δ_maximal.2 (show IsIntegral R (C⁻¹ • S) from inv ▸ integ) bound
  change valuation_Δ_aux R (C⁻¹ • S) ≤ valuation_Δ_aux R ((1:VariableChange K) • S) at high
  rw [inv,one_smul] at high
  change (valuation_Δ_aux R E).val≤(valuation_Δ_aux R S).val at high
  have eq:(valuation_Δ_aux R S).val=1:=le_antisymm (valuation_Δ_aux R S).property (by simpa only [valE] using high)
  have vS:(v₀).valuation K S.Δ=1:=(valuation_Δ_aux_eq_of_isIntegral R S).symm.trans eq
  letI : IsMinimal R E:=Etop
  exact ⟨HasGoodReduction.mk (W:=E) vE,HasGoodReduction.mk (W:=S) vS⟩

def baseCurve (F:Type*) [CommRing F]:WeierstrassCurve F:=⟨0,0,0,-4,0⟩

theorem base_delta {F:Type*} [CommRing F]:(baseCurve F).Δ=(2:F)^12:=by
  simp only [baseCurve,Δ,b₂,b₄,b₆,b₈]
  ring

theorem base_odd_good (two:IsUnit (2:R)):
    (baseCurve K).HasGoodReduction R ∧ ((baseCurve K).minimal R).HasGoodReduction R:=by
  have b:(baseCurve R).baseChange K=baseCurve K:=by ext <;> simp [baseCurve,baseChange,map_ofNat]
  rw [←b];apply good_model_of_unit
  rw [base_delta];exact two.pow _
#print axioms good_model_of_unit
#print axioms base_delta
#print axioms base_odd_good
end PowerfulEuclid.CoefficientGrowth

