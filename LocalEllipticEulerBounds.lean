import QuadraticEulerBounds
namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve

theorem affine_card_le {F:Type*} [Field F] [Finite F] (W:WeierstrassCurve F):
    Nat.card W.toAffine.Point≤(Nat.card F)^2+1:=by
  let f:W.toAffine.Point→Option (F×F)
    | .zero=>none
    | .some x y _=>some (x,y)
  have inj:Function.Injective f:=by
    intro P Q h
    cases P <;> cases Q <;> simp_all [f]
  have H:=Nat.card_le_card_of_injective f inj
  letI:=Fintype.ofFinite F
  simpa [Nat.card_eq_fintype_card,pow_two] using H

theorem local_quadratic (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W:WeierstrassCurve K)
    (big:2≤Nat.card (IsLocalRing.ResidueField R)):
    let q:ℤ:=Nat.card (IsLocalRing.ResidueField R)
    ∃a b:ℤ,|a|≤q^2 ∧ |b|≤q ∧ (W.localPolynomial R:PowerSeries ℤ)=quad a b:=by
  let q:ℤ:=Nat.card (IsLocalRing.ResidueField R)
  let S:=(W.minimal R).reduction R
  let A:ℤ:=q+1-Nat.card S.toAffine.Point
  have Q:2≤q:=by dsimp only [q];exact_mod_cast big
  letI:Finite (IsLocalRing.ResidueField R):=Nat.finite_of_card_ne_zero (by omega)
  have hi:(Nat.card S.toAffine.Point:ℤ)≤q^2+1:=by dsimp only [q];exact_mod_cast affine_card_le S
  have low:0≤(Nat.card S.toAffine.Point:ℤ):=by positivity
  have aBound:|A|≤q^2:=by
    rw [abs_le]
    dsimp only [A]
    constructor <;> nlinarith only [Q,hi,low,sq_nonneg (q-1)]
  dsimp only
  unfold localPolynomial
  split
  · refine ⟨A,q,aBound,abs_of_nonneg (by omega) |>.le,?_⟩
    change (((1-Polynomial.C A*Polynomial.X+Polynomial.C q*Polynomial.X^2 : Polynomial ℤ):PowerSeries ℤ))=quad A q
    simp only [quad,Polynomial.coe_add,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,Polynomial.coe_pow,Polynomial.coe_one]
  · split
    · refine ⟨1,0,?_,by rw [abs_zero];exact (by omega : (0:ℤ)≤q),?_⟩
      · norm_num;nlinarith [sq_nonneg (q-1)]
      · simp [quad]
    · split
      · refine ⟨-1,0,?_,by rw [abs_zero];exact (by omega : (0:ℤ)≤q),?_⟩
        · norm_num;nlinarith [sq_nonneg (q-1)]
        · simp [quad]
      · exact ⟨0,0,by simp [sq_nonneg],by simpa using Q.trans' (by decide : (0:ℤ)≤2),by simp [quad]⟩

theorem local_power_bound (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W:WeierstrassCurve K)
    (big:2≤Nat.card (IsLocalRing.ResidueField R)) (e:ℕ):
    let q:ℤ:=Nat.card (IsLocalRing.ResidueField R)
    |PowerSeries.coeff e (W.localPowerSeries R)|≤(q^e)^3:=by
  obtain ⟨a,b,A,B,eq⟩:=local_quadratic R W big
  unfold localPowerSeries
  rw [eq]
  exact quad_coeff_bound (by exact_mod_cast big) A B e
#print axioms affine_card_le
#print axioms local_quadratic
#print axioms local_power_bound
end PowerfulEuclid.CoefficientGrowth

