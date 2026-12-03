import OMAStatements.S_mo_503383
import Mathlib

-- Credit: @Oceanswave
/-! We factor the exponential commutator curve `t ↦ exp(tX) exp(tY) exp(-tX) exp(-tY)` as the
product `P(t) * Q(t)` where `P(t) = exp(tX) exp(tY)` and `Q(t) = exp(t(-X)) exp(t(-Y))`.
Differentiating `prodExp U V t = exp(tU) exp(tV)` twice at `0` using `hasDerivAt_exp_smul_const`
gives `P(0) = Q(0) = 1`, `P'(0) = X + Y`, `Q'(0) = -X - Y`, and
`P''(0) = Q''(0) = X² + 2XY + Y²`. Applying the product rule twice at `t = 0` yields
`P''(0) + 2 P'(0) Q'(0) + Q''(0) = 2 (XY - YX)`. -/

namespace OMA.RefutB43_mo_503383

private noncomputable def prodExp {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    (U V : A) (t : ℝ) : A :=
  NormedSpace.exp (t • U) * NormedSpace.exp (t • V)

private noncomputable def prodExpDeriv {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    (U V : A) (t : ℝ) : A :=
  NormedSpace.exp (t • U) * U * NormedSpace.exp (t • V) +
    NormedSpace.exp (t • U) * (NormedSpace.exp (t • V) * V)

private lemma prodExp_zero {A : Type} [NormedRing A] [NormedAlgebra ℝ A] (U V : A) :
    prodExp U V 0 = 1 := by
  simp only [prodExp, zero_smul, NormedSpace.exp_zero, mul_one]

private lemma prodExpDeriv_zero {A : Type} [NormedRing A] [NormedAlgebra ℝ A] (U V : A) :
    prodExpDeriv U V 0 = U + V := by
  simp only [prodExpDeriv, zero_smul, NormedSpace.exp_zero, one_mul, mul_one]

private lemma hasDerivAt_prodExp {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (U V : A) (t : ℝ) :
    HasDerivAt (prodExp U V) (prodExpDeriv U V t) t :=
  (hasDerivAt_exp_smul_const U t).mul (hasDerivAt_exp_smul_const V t)

private lemma hasDerivAt_prodExpDeriv_zero
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (U V : A) :
    HasDerivAt (prodExpDeriv U V) (U * U + U * V + (U * V + V * V)) 0 := by
  have h1 := ((hasDerivAt_exp_smul_const U (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) U)).mul
    (hasDerivAt_exp_smul_const V (0 : ℝ))
  have h2 := (hasDerivAt_exp_smul_const U (0 : ℝ)).mul
    ((hasDerivAt_exp_smul_const V (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) V))
  refine (h1.add h2).congr_deriv ?_
  simp only [Pi.mul_apply, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, mul_zero, add_zero]

private lemma iteratedDeriv_two_commutator
    (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (X Y : A) :
    iteratedDeriv 2 (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) *
      NormedSpace.exp ((-t) • X) * NormedSpace.exp ((-t) • Y)) 0 =
      (2 : ℝ) • (X * Y - Y * X) := by
  have hfun : (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) *
      NormedSpace.exp ((-t) • X) * NormedSpace.exp ((-t) • Y)) =
      (fun t : ℝ => prodExp X Y t * prodExp (-X) (-Y) t) := by
    funext t
    simp only [prodExp, neg_smul, smul_neg, mul_assoc]
  have hderiv1 : deriv (fun t : ℝ => prodExp X Y t * prodExp (-X) (-Y) t) =
      (fun t : ℝ => prodExpDeriv X Y t * prodExp (-X) (-Y) t +
        prodExp X Y t * prodExpDeriv (-X) (-Y) t) := by
    funext t
    exact ((hasDerivAt_prodExp X Y t).mul (hasDerivAt_prodExp (-X) (-Y) t)).deriv
  have hderiv2 :
      HasDerivAt (fun t : ℝ => prodExpDeriv X Y t * prodExp (-X) (-Y) t +
        prodExp X Y t * prodExpDeriv (-X) (-Y) t)
        (((X * X + X * Y + (X * Y + Y * Y)) * prodExp (-X) (-Y) 0 +
            prodExpDeriv X Y 0 * prodExpDeriv (-X) (-Y) 0) +
          (prodExpDeriv X Y 0 * prodExpDeriv (-X) (-Y) 0 +
            prodExp X Y 0 * ((-X) * (-X) + (-X) * (-Y) + ((-X) * (-Y) + (-Y) * (-Y))))) 0 :=
    ((hasDerivAt_prodExpDeriv_zero X Y).mul (hasDerivAt_prodExp (-X) (-Y) 0)).add
      ((hasDerivAt_prodExp X Y 0).mul (hasDerivAt_prodExpDeriv_zero (-X) (-Y)))
  rw [hfun, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv1,
    hderiv2.deriv, prodExp_zero X Y, prodExp_zero (-X) (-Y), prodExpDeriv_zero X Y,
    prodExpDeriv_zero (-X) (-Y), two_smul ℝ]
  noncomm_ring

end OMA.RefutB43_mo_503383

theorem OMA.solution : type_of% @OMA.S_mo_503383.main :=
  OMA.RefutB43_mo_503383.iteratedDeriv_two_commutator
