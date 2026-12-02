import OMAStatements.S_mo_134972

-- Credit: @Oceanswave

/-!
# Grounded Laplacian realization and signed cycle-cover formula for the inverse

We prove MathOverflow 134972 (`OMA.S_mo_134972.main`):
1. Symmetry of `weights A` follows directly from symmetry of `A`.
2. Evaluating the grounded Laplacian `laplacian (weights A)` on `Option.some` recovers `A` because
   the ground edge weight `∑ k, A i k` cancels the off-diagonal sum `-∑_{k ≠ i} A i k` to leave
   `A i i`.
3. For invertible `A`, multiplying the cycle-cover matrix `adjEntry A` on the right by `A` and
   grouping permutations by `σ i` reproduces the determinant of `A` with column `i` replaced by
   column `m`, yielding `(adjEntry A) * A = A.det • 1` and hence `A⁻¹ = A.det⁻¹ • adjEntry A`.
-/

namespace OMA.P_mo_134972

open Matrix Finset OMA.S_mo_134972

def adjEntry {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (i j : V) : ℝ :=
  ∑ σ ∈ univ.filter (fun σ : Equiv.Perm V => σ i = j),
    Equiv.Perm.sign σ • ∏ k ∈ univ.erase i, A (σ k) k

lemma weights_isSymm {V : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) : (weights A).IsSymm := by
  ext x y
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some _ => rfl
  | some i =>
    cases y with
    | none => rfl
    | some j =>
      simp only [Matrix.transpose_apply, weights]
      by_cases hij : i = j
      · subst hij
        simp
      · rw [if_neg (Ne.symm hij), if_neg hij, hA.apply i j]

lemma laplacian_weights_submatrix {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    (laplacian (weights A)).submatrix Option.some Option.some = A := by
  ext i j
  simp only [Matrix.submatrix_apply, laplacian]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Fintype.sum_option]
    change (∑ k : V, A i k) + ∑ x : V, (if i = x then (0 : ℝ) else -A i x) = A i i
    have hsplit : ∑ x : V, (if i = x then (0 : ℝ) else -A i x) =
        (∑ x : V, -A i x) - (-A i i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add]
      rw [← Finset.add_sum_erase _ (fun x : V => -A i x) (Finset.mem_univ i)]
      have hcong : ∑ x ∈ Finset.univ.erase i, (if i = x then (0 : ℝ) else -A i x) =
          ∑ x ∈ Finset.univ.erase i, -A i x :=
        Finset.sum_congr rfl fun x hx => if_neg (Ne.symm (Finset.ne_of_mem_erase hx))
      rw [hcong]
      ring
    rw [hsplit, Finset.sum_neg_distrib]
    ring
  · rw [if_neg (fun h => hij (Option.some.inj h))]
    change -(if i = j then (0 : ℝ) else -A i j) = A i j
    rw [if_neg hij, neg_neg]

lemma adjEntry_mul {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    Matrix.of (adjEntry A) * A = A.det • (1 : Matrix V V ℝ) := by
  ext i m
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hlhs : ∑ j : V, (Matrix.of (adjEntry A)) i j * A j m =
      (A.updateCol i (fun r => A r m)).det := by
    rw [Matrix.det_apply]
    calc ∑ j : V, (Matrix.of (adjEntry A)) i j * A j m
        = ∑ j : V, ∑ σ ∈ univ.filter (fun σ : Equiv.Perm V => σ i = j),
            Equiv.Perm.sign σ • (A (σ i) m * ∏ k ∈ univ.erase i, A (σ k) k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          change adjEntry A i j * A j m = _
          rw [adjEntry, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ hσ => ?_
          have hσi : σ i = j := (Finset.mem_filter.mp hσ).2
          rw [hσi, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
          ring
      _ = ∑ σ : Equiv.Perm V,
            Equiv.Perm.sign σ • (A (σ i) m * ∏ k ∈ univ.erase i, A (σ k) k) :=
          Finset.sum_fiberwise univ (fun σ : Equiv.Perm V => σ i) _
      _ = ∑ σ : Equiv.Perm V, Equiv.Perm.sign σ •
            ∏ k : V, (A.updateCol i (fun r => A r m)) (σ k) k := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          congr 1
          rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i), Matrix.updateCol_self]
          congr 1
          refine Finset.prod_congr rfl fun k hk => ?_
          rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)]
  rw [hlhs]
  by_cases him : i = m
  · subst him
    have heq : A.updateCol i (fun r => A r i) = A := by
      ext r k
      by_cases hki : k = i
      · subst hki
        exact Matrix.updateCol_self
      · exact Matrix.updateCol_ne hki
    rw [heq, if_pos rfl, mul_one]
  · rw [if_neg him, mul_zero]
    exact Matrix.det_zero_of_column_eq him fun r => by
      rw [Matrix.updateCol_self, Matrix.updateCol_ne (Ne.symm him)]

end OMA.P_mo_134972

open Matrix Finset OMA.S_mo_134972 OMA.P_mo_134972 in
theorem OMA.solution : type_of% @OMA.S_mo_134972.main := by
  intro V _ _ A hSymm _ _
  refine ⟨weights_isSymm hSymm, laplacian_weights_submatrix A, fun hdet => ?_⟩
  have hleft : (A.det⁻¹ • Matrix.of (adjEntry A)) * A = 1 := by
    rw [Matrix.smul_mul, adjEntry_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hinv : A⁻¹ = A.det⁻¹ • Matrix.of (adjEntry A) := Matrix.inv_eq_left_inv hleft
  intro i j
  rw [hinv, Matrix.smul_apply, smul_eq_mul]
  rfl
