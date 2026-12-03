import OMAStatements.S_arxiv_2104_15128
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2104.15128`: The discriminant of the norm of a based quadratic algebra

Evaluating `normPolynomial b T N` at any `a : A` commutes with `Matrix.det` via `RingHom.map_det`,
giving `(normPolynomial b T N).eval a = Algebra.norm A (a • N + T ^ 2)`. In particular, evaluation
at `0` gives `Algebra.norm A T ^ 2` and evaluation at `-4` gives `Algebra.norm A (T ^ 2 - 4 * N)`.
Evaluating the identity `X * p.divX + C (p.coeff 0) = p` at `-4` yields the claimed identity.
-/

namespace OMA.Sub6B55_NormDiscriminant

open OMA.S_arxiv_2104_15128

private lemma eval_normPolynomial {A B ι : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B) (T N : B) (a : A) :
    (normPolynomial b T N).eval a = Algebra.norm A (a • N + T ^ 2) := by
  unfold normPolynomial
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, Algebra.norm_eq_matrix_det b]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_C, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private lemma main_proof {A B ι : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B) (T N : B) :
    Algebra.norm A T ^ 2 - 4 * ((normPolynomial b T N).divX.eval (-4)) =
      Algebra.norm A (T ^ 2 - 4 * N) := by
  have hdiv : (-4 : A) * (normPolynomial b T N).divX.eval (-4) +
      (normPolynomial b T N).eval 0 = (normPolynomial b T N).eval (-4) := by
    have h := congrArg (Polynomial.eval (-4 : A))
      (Polynomial.X_mul_divX_add (normPolynomial b T N))
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.coeff_zero_eq_eval_zero] at h
    exact h
  have h0 : (normPolynomial b T N).eval 0 = Algebra.norm A T ^ 2 := by
    rw [eval_normPolynomial, zero_smul, zero_add, map_pow]
  have h4 : (normPolynomial b T N).eval (-4) = Algebra.norm A (T ^ 2 - 4 * N) := by
    rw [eval_normPolynomial]
    congr 1
    rw [Algebra.smul_def, map_neg, map_ofNat]
    ring
  rw [h0, h4] at hdiv
  calc Algebra.norm A T ^ 2 - 4 * (normPolynomial b T N).divX.eval (-4)
      = (-4 : A) * (normPolynomial b T N).divX.eval (-4) + Algebra.norm A T ^ 2 := by ring
    _ = Algebra.norm A (T ^ 2 - 4 * N) := hdiv

end OMA.Sub6B55_NormDiscriminant

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_15128.main := by
  intro A B ι _ _ _ _ _ b T N
  exact OMA.Sub6B55_NormDiscriminant.main_proof b T N
