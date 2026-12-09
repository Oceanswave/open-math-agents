import IntegralScaleChange
namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve Polynomial

variable {R:Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
variable {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem cubic_lift (r:K) (d:R) (cubic:r^3-4*r=algebraMap R K d):
    ∃x:R,algebraMap R K x=r:=by
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  refine ⟨X^3-(Polynomial.C (4:R)*X+Polynomial.C d),?_,?_⟩
  · exact monic_X_pow_sub ((degree_linear_lt (a:=(4:R)) (b:=d)).trans (by norm_num))
  · simp [map_ofNat];linear_combination cubic

theorem integral_base_variable_change (two:IsUnit (2:R)) (W':WeierstrassCurve R)
    (good:IsUnit W'.Δ) (C:VariableChange K) (eq:C • baseCurve K=W'.baseChange K):
    ∃D:VariableChange R,D.map (algebraMap R K)=C:=by
  have E:(baseCurve R).baseChange K=baseCurve K:=by ext <;> simp [baseCurve,baseChange,map_ofNat]
  obtain ⟨u,hu⟩:=integral_change_scale (baseCurve R) W' (by rw [base_delta];exact two.pow _) good C (E ▸ eq)
  obtain ⟨τ,hτ⟩:=two
  have U:algebraMap R K (u:R)=(C.u:K):=congrArg Units.val hu
  have T:algebraMap R K (τ:R)=(2:K):=by rw [hτ,map_ofNat]
  have Tinv:(algebraMap R K) (↑τ⁻¹:R) * 2=1:=by rw [←T,←map_mul,Units.inv_mul,map_one]
  have coeff₁:=congrArg WeierstrassCurve.a₁ eq
  have coeff₃:=congrArg WeierstrassCurve.a₃ eq
  have coeff₆:=congrArg WeierstrassCurve.a₆ eq
  simp only [variableChange_a₁,variableChange_a₃,variableChange_a₆,baseCurve,baseChange,map_a₁,map_a₃,map_a₆,
    mul_zero,zero_add,add_zero,sub_zero] at coeff₁ coeff₃ coeff₆
  let s:R:=(↑τ⁻¹:R)*u*W'.a₁
  let t:R:=(↑τ⁻¹:R)*(u:R)^3*W'.a₃
  have scale:((C.u:K)*(↑C.u⁻¹:K))=1:=C.u.mul_inv
  have prod (k:ℕ):((C.u:K)^k*(↑C.u⁻¹:K)^k)=1:=by rw [←mul_pow,scale,one_pow]
  have S:algebraMap R K s=C.s:=by
    dsimp only [s];rw [map_mul,map_mul,U,←coeff₁]
    calc
      _ = ((algebraMap R K) (↑τ⁻¹:R)*2)*((C.u:K)*(↑C.u⁻¹:K))*C.s:=by ring
      _ = _:=by rw [Tinv,scale,one_mul,one_mul]
  have B:algebraMap R K t=C.t:=by
    dsimp only [t];rw [map_mul,map_mul,map_pow,U,←coeff₃]
    calc
      _ = ((algebraMap R K) (↑τ⁻¹:R)*2)*((C.u:K)^3*(↑C.u⁻¹:K)^3)*C.t:=by ring
      _ = _:=by rw [Tinv,prod,one_mul,one_mul]
  obtain ⟨r,H⟩:=cubic_lift C.r ((u:R)^6*W'.a₆+t^2) (by
    rw [map_add,map_mul,map_pow,map_pow,U,B,←coeff₆]
    have e:=prod 6
    linear_combination (4*C.r-C.r^3+C.t^2)*e)
  refine ⟨⟨u,r,s,t⟩,?_⟩
  exact VariableChange.ext hu H S B
#print axioms cubic_lift
#print axioms integral_base_variable_change
end PowerfulEuclid.CoefficientGrowth

