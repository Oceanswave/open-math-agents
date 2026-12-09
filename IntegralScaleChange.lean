import OddGoodCurveModels
namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve

variable {R:Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
variable {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem lift_scale_of_power (u:Kˣ) (d:Rˣ) {n:ℕ} (hn:0<n)
    (power:(u:K)^n=algebraMap R K (d:R)):∃w:Rˣ,Units.map (algebraMap R K) w=u:=by
  obtain ⟨a,A⟩:=IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R:=R) hn (power ▸ isIntegral_algebraMap)
  have inv:((↑u⁻¹:K)^n)=algebraMap R K (↑d⁻¹:R):=by
    have H:Units.map (algebraMap R K) d=u^n:=Units.ext power.symm
    exact congrArg (fun v:Kˣ=>(↑v⁻¹:K)) H.symm |>.trans (by simp)
  obtain ⟨b,B⟩:=IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R:=R) hn (inv ▸ isIntegral_algebraMap)
  have mul:a*b=1:=by
    apply IsFractionRing.injective R K
    rw [map_mul,A,B,map_one,Units.mul_inv]
  exact ⟨⟨a,b,mul,mul_comm a b ▸ mul⟩,Units.ext A⟩

theorem integral_change_scale (W W':WeierstrassCurve R) (u₁:IsUnit W.Δ) (u₂:IsUnit W'.Δ)
    (C:VariableChange K) (eq:C • W.baseChange K=W'.baseChange K):
    ∃w:Rˣ,Units.map (algebraMap R K) w=C.u:=by
  obtain ⟨d₁,d₁eq⟩:=u₁;obtain ⟨d₂,d₂eq⟩:=u₂
  apply lift_scale_of_power C.u (d₁/d₂) (n:=12) (by decide)
  have e:=congrArg WeierstrassCurve.Δ eq
  simp only [variableChange_Δ,baseChange,map_Δ,←d₁eq,←d₂eq] at e
  let E:Kˣ:=Units.map (algebraMap R K).toMonoidHom d₂
  have U:((C.u:K)≠0):=C.u.ne_zero
  have V:(algebraMap R K) (d₂:R)≠0:=E.ne_zero
  change (C.u:K)^12=algebraMap R K ((d₁:R)*((↑d₂⁻¹):R))
  rw [map_mul]
  have back:(algebraMap R K) ((↑d₂⁻¹):R)=((algebraMap R K) (d₂:R))⁻¹:=by simp [←Units.coe_map,RingHom.toMonoidHom_eq_coe]
  rw [back,←div_eq_mul_inv,eq_div_iff V]
  rw [Units.val_inv_eq_inv_val] at e
  field_simp [U] at e
  linear_combination -e
#print axioms lift_scale_of_power
#print axioms integral_change_scale
end PowerfulEuclid.CoefficientGrowth

