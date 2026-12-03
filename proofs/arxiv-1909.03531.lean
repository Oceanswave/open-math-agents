import OMAStatements.S_arxiv_1909_03531
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-1909.03531`: The total derivative of a hook determinant

Applying the Leibniz determinant expansion and the product rule for `Polynomial.derivative`,
evaluating `(Polynomial.derivative M.det).eval 0` equals the sum over columns `k : Fin n` of the
determinant of the matrix obtained by differentiating column `k` and evaluating all entries at `0`.

- Column `0` is constant in `X`, so its derivative vanishes.
- For column `k` with `k.val = 1` and `k.val ≠ a.val + 1`, we have `exponent a.val 1 = 0`, so its
  derivative again vanishes.
- For every other column `k` with `k.val ≠ a.val + 1` and `2 ≤ k.val`, differentiating column `k`
  scales `x i ^ (exponent a.val k.val - 1)`, which coincides with column `k - 1`, giving a zero
  determinant.
- If `a.val + 1 < n`, the unique surviving term `k = a.val + 1` scales column `a.val + 1` of
  `hookMatrix x θ (a.val + 1)` by `a.val + 1`; otherwise every term vanishes.
-/

namespace OMA.Sub6B55_HookDeterminant

open OMA.S_arxiv_1909_03531

private lemma eval_zero_derivative_det {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Polynomial R)) :
    (Polynomial.derivative M.det).eval 0 =
      ∑ k : Fin n,
        (Matrix.of fun i j : Fin n =>
          if j = k then (Polynomial.derivative (M i j)).eval 0
          else (M i j).eval 0).det := by
  rw [Matrix.det_apply, map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      Polynomial.evalRingHom 0 (Polynomial.derivative (Equiv.Perm.sign σ • ∏ j, M (σ j) j)) =
      ∑ k : Fin n, Equiv.Perm.sign σ •
        ∏ j : Fin n,
          (if j = k then (Polynomial.derivative (M (σ j) j)).eval 0 else (M (σ j) j).eval 0) := by
    intro σ
    rw [Units.smul_def, map_zsmul, map_zsmul, Polynomial.derivative_prod_finset, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Units.smul_def]
    congr 1
    rw [map_mul, map_prod]
    simp only [Polynomial.coe_evalRingHom]
    rw [mul_comm, ← Finset.mul_prod_erase Finset.univ
      (fun j : Fin n => if j = k then (Polynomial.derivative (M (σ j) j)).eval 0
        else (M (σ j) j).eval 0) (Finset.mem_univ k), if_pos rfl]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [if_neg (Finset.mem_erase.mp hj).1]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1

private lemma eval_zero_hookMatrix {R : Type*} [CommRing R] {n : ℕ}
    (x θ : Fin n → R) (a : ℕ) (i j : Fin n) :
    (hookMatrix (fun r => Polynomial.C (x r) + Polynomial.X)
      (fun r => Polynomial.C (θ r)) a i j).eval 0 = hookMatrix x θ a i j := by
  unfold hookMatrix
  by_cases hj : j.val = 0
  · rw [if_pos hj, if_pos hj, Polynomial.eval_C]
  · rw [if_neg hj, if_neg hj, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, add_zero]

private lemma eval_zero_derivative_hookMatrix {R : Type*} [CommRing R] {n : ℕ}
    (x θ : Fin n → R) (a : ℕ) (i j : Fin n) :
    (Polynomial.derivative
      (hookMatrix (fun r => Polynomial.C (x r) + Polynomial.X)
        (fun r => Polynomial.C (θ r)) a i j)).eval 0 =
      if j.val = 0 then 0 else
        (exponent a j.val : R) * x i ^ (exponent a j.val - 1) := by
  unfold hookMatrix
  by_cases hj : j.val = 0
  · rw [if_pos hj, if_pos hj, Polynomial.derivative_C, Polynomial.eval_zero]
  · rw [if_neg hj, if_neg hj, Polynomial.derivative_pow, map_add, Polynomial.derivative_C,
      Polynomial.derivative_X, zero_add, mul_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, add_zero]

private def diffCol {R : Type*} [CommRing R] {n : ℕ}
    (x θ : Fin n → R) (a : ℕ) (k : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if j = k then
      (if j.val = 0 then 0 else (exponent a j.val : R) * x i ^ (exponent a j.val - 1))
    else hookMatrix x θ a i j

private lemma det_diffCol_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (x θ : Fin n → R) (a : ℕ) (k : Fin n) (hkne : k.val ≠ a + 1) :
    (diffCol x θ a k).det = 0 := by
  by_cases hk0 : k.val = 0
  · refine Matrix.det_eq_zero_of_column_eq_zero k fun i => ?_
    unfold diffCol
    rw [Matrix.of_apply, if_pos rfl, if_pos hk0]
  · have hupd : diffCol x θ a k =
        Matrix.updateCol (hookMatrix x θ a) k
          ((exponent a k.val : R) • fun i => x i ^ (exponent a k.val - 1)) := by
      ext i j
      unfold diffCol
      rw [Matrix.of_apply]
      by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl, if_neg hk0, Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul]
      · rw [if_neg hjk, Matrix.updateCol_ne hjk]
    rw [hupd, Matrix.det_updateCol_smul]
    by_cases hk1 : k.val = 1
    · have he : exponent a k.val = 0 := by
        unfold exponent
        rw [if_pos (by omega)]
        omega
      rw [he, Nat.cast_zero, zero_mul]
    · let k' : Fin n := ⟨k.val - 1, by omega⟩
      have hk'ne : k' ≠ k := by
        intro h
        have hv : k'.val = k.val := congrArg Fin.val h
        change k.val - 1 = k.val at hv
        omega
      have hdet :
          (Matrix.updateCol (hookMatrix x θ a) k (fun i => x i ^ (exponent a k.val - 1))).det =
            0 := by
        refine Matrix.det_zero_of_column_eq hk'ne fun i => ?_
        rw [Matrix.updateCol_ne hk'ne, Matrix.updateCol_self]
        unfold hookMatrix
        have hk'0 : k'.val ≠ 0 := by
          change k.val - 1 ≠ 0
          omega
        rw [if_neg hk'0]
        have hexp : exponent a k'.val = exponent a k.val - 1 := by
          unfold exponent
          change (if k.val - 1 ≤ a then k.val - 1 - 1 else k.val - 1) =
            (if k.val ≤ a then k.val - 1 else k.val) - 1
          by_cases hka : k.val ≤ a
          · rw [if_pos hka, if_pos (by omega)]
          · rw [if_neg hka, if_neg (by omega)]
        rw [hexp]
      rw [hdet, mul_zero]

private lemma det_diffCol_succ {R : Type*} [CommRing R] {n : ℕ}
    (x θ : Fin n → R) (a : ℕ) (k : Fin n) (hk : k.val = a + 1) :
    (diffCol x θ a k).det = ((a + 1 : ℕ) : R) * (hookMatrix x θ (a + 1)).det := by
  have hk0 : k.val ≠ 0 := by omega
  have he : exponent a k.val = a + 1 := by
    unfold exponent
    rw [if_neg (by omega)]
    exact hk
  have hupd : diffCol x θ a k =
      Matrix.updateCol (hookMatrix x θ a) k (((a + 1 : ℕ) : R) • fun i => x i ^ a) := by
    ext i j
    unfold diffCol
    rw [Matrix.of_apply]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl, if_neg hk0, he, Nat.add_sub_cancel, Matrix.updateCol_self,
        Pi.smul_apply, smul_eq_mul]
    · rw [if_neg hjk, Matrix.updateCol_ne hjk]
  have hhook : Matrix.updateCol (hookMatrix x θ a) k (fun i => x i ^ a) =
      hookMatrix x θ (a + 1) := by
    ext i j
    by_cases hjk : j = k
    · subst hjk
      rw [Matrix.updateCol_self]
      unfold hookMatrix
      rw [if_neg hk0]
      unfold exponent
      rw [if_pos (by omega), hk, Nat.add_sub_cancel]
    · rw [Matrix.updateCol_ne hjk]
      unfold hookMatrix
      by_cases hj0 : j.val = 0
      · rw [if_pos hj0, if_pos hj0]
      · rw [if_neg hj0, if_neg hj0]
        have hjne : j.val ≠ a + 1 := fun h => hjk (Fin.ext (h.trans hk.symm))
        unfold exponent
        by_cases hja : j.val ≤ a
        · rw [if_pos hja, if_pos (by omega)]
        · rw [if_neg hja, if_neg (by omega)]
  rw [hupd, Matrix.det_updateCol_smul, hhook]

private lemma main_proof : ∀ (n : ℕ) (a : Fin n)
    (x θ : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ),
    let M := hookMatrix (fun i => Polynomial.C (x i) + Polynomial.X)
      (fun i => Polynomial.C (θ i)) a.val
    (Polynomial.derivative M.det).eval 0 =
      if a.val + 1 < n then
        ((a.val + 1 : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) *
          (hookMatrix x θ (a.val + 1)).det
      else 0 := by
  intro n a x θ
  change (Polynomial.derivative
    (hookMatrix (fun i => Polynomial.C (x i) + Polynomial.X)
      (fun i => Polynomial.C (θ i)) a.val).det).eval 0 = _
  rw [eval_zero_derivative_det]
  have hmat : ∀ k : Fin n,
      (Matrix.of fun i j : Fin n =>
        if j = k then
          (Polynomial.derivative
            (hookMatrix (fun r => Polynomial.C (x r) + Polynomial.X)
              (fun r => Polynomial.C (θ r)) a.val i j)).eval 0
        else
          (hookMatrix (fun r => Polynomial.C (x r) + Polynomial.X)
            (fun r => Polynomial.C (θ r)) a.val i j).eval 0) =
      diffCol x θ a.val k := by
    intro k
    ext i j
    unfold diffCol
    rw [Matrix.of_apply, Matrix.of_apply]
    by_cases hjk : j = k
    · rw [if_pos hjk, if_pos hjk, eval_zero_derivative_hookMatrix]
    · rw [if_neg hjk, if_neg hjk, eval_zero_hookMatrix]
  simp_rw [hmat]
  by_cases h : a.val + 1 < n
  · rw [if_pos h]
    let k₀ : Fin n := ⟨a.val + 1, h⟩
    rw [Finset.sum_eq_single k₀]
    · exact det_diffCol_succ x θ a.val k₀ rfl
    · intro k _ hkne
      refine det_diffCol_eq_zero x θ a.val k ?_
      intro hval
      exact hkne (Fin.ext hval)
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ k₀))
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine det_diffCol_eq_zero x θ a.val k ?_
    have hklt := k.isLt
    omega

end OMA.Sub6B55_HookDeterminant

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_03531.main :=
  OMA.Sub6B55_HookDeterminant.main_proof
