import OMAStatements.S_mo_92732

/-!
# Proof of MathOverflow 92732

Take the positive constant vector `v = fun _ => 1`, which satisfies `A *ᵥ v = r • v`. Because
`2 * β * M < α ^ 2` and the negative entries `-β` appear only at `(a, b)` and `(b, a)`, every
entry of `A * A` is nonnegative: the `k = c` term contributes at least `α ^ 2`, the `k = a, b`
terms each contribute at least `-(β * M)`, and all remaining terms are nonnegative. Since every
row sum of `A * A` equals `r ^ 2`, taking a maximum-modulus entry of an eigenvector for any
`μ ∈ spectrum ℝ A` yields `μ ^ 2 ≤ r ^ 2`, hence `|μ| ≤ r`.
-/

-- Credit: @Oceanswave

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_92732.main := by
  intro n a b c A α M β r hab hca hcb _hSymm hα hβ hr hcond hexc hnonexc hrow
  have hM : 0 < M := by
    have hcc : ¬ OMA.S_mo_92732.exceptional a b c c := by
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact hca h
      · exact hcb h
    linarith [(hnonexc c c hcc).1, (hnonexc c c hcc).2]
  have hpair : ∀ x y k : Fin n, -(β * M) ≤ A x k * A k y := by
    intro x y k
    by_cases h1 : OMA.S_mo_92732.exceptional a b x k <;>
      by_cases h2 : OMA.S_mo_92732.exceptional a b k y
    · rw [hexc x k h1, hexc k y h2]; nlinarith only [hβ, hM]
    · rw [hexc x k h1]; nlinarith only [hβ, (hnonexc k y h2).2]
    · rw [hexc k y h2]; nlinarith only [hβ, (hnonexc x k h1).2]
    · nlinarith only [hα, hβ, hM, (hnonexc x k h1).1, (hnonexc k y h2).1]
  have hA2_nonneg : ∀ i j : Fin n, 0 ≤ (A * A) i j := by
    intro i j
    rw [Matrix.mul_apply]
    have hic : ¬ OMA.S_mo_92732.exceptional a b i c := by
      rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact hcb h
      · exact hca h
    have hcj : ¬ OMA.S_mo_92732.exceptional a b c j := by
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact hca h
      · exact hcb h
    have hS : ∑ k ∈ ({a, b, c} : Finset (Fin n)), A i k * A k j =
        A i a * A a j + (A i b * A b j + A i c * A c j) := by
      rw [Finset.sum_insert (by simp [hab, hca.symm]),
        Finset.sum_insert (by simp [hcb.symm]), Finset.sum_singleton]
    have hsub : ∑ k ∈ ({a, b, c} : Finset (Fin n)), A i k * A k j ≤
        ∑ k : Fin n, A i k * A k j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ hk => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hik : ¬ OMA.S_mo_92732.exceptional a b i k := by
        rintro (⟨_, h⟩ | ⟨_, h⟩)
        · exact hk.2.1 h
        · exact hk.1 h
      have hkj : ¬ OMA.S_mo_92732.exceptional a b k j := by
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hk.1 h
        · exact hk.2.1 h
      nlinarith only [hα, (hnonexc i k hik).1, (hnonexc k j hkj).1]
    have hcc_prod : α ^ 2 ≤ A i c * A c j := by
      nlinarith only [hα, (hnonexc i c hic).1, (hnonexc c j hcj).1]
    have hcond' : 2 * (β * M) < α ^ 2 := by
      rw [← mul_assoc]
      exact hcond
    linarith [hpair i j a, hpair i j b, hcond']
  have hA2_row : ∀ i : Fin n, ∑ j : Fin n, (A * A) i j = r ^ 2 := by
    intro i
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow, ← Finset.sum_mul, hrow, sq]
  refine ⟨fun _ => 1, fun _ => zero_lt_one, ?_, ?_⟩
  · ext i
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
    exact hrow i
  · intro μ hμ
    have hnu : ¬ IsUnit (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) μ - A) := hμ
    have hdet : (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) μ - A).det = 0 := by
      rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnu
    obtain ⟨w, hw0, hBw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hw : A *ᵥ w = μ • w := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, sub_eq_zero] at hBw
      exact hBw.symm
    have hA2w : (A * A) *ᵥ w = (μ ^ 2) • w := by
      rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul, hw, smul_smul, sq]
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |w j|) ⟨a, Finset.mem_univ a⟩
    have hwi_pos : 0 < |w i| := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
      exact lt_of_lt_of_le (abs_pos.mpr hj) (hi j (Finset.mem_univ j))
    have hle : μ ^ 2 * |w i| ≤ r ^ 2 * |w i| :=
      calc μ ^ 2 * |w i| = |μ ^ 2 * w i| := by rw [abs_mul, abs_of_nonneg (sq_nonneg μ)]
        _ = |((A * A) *ᵥ w) i| := by rw [hA2w, Pi.smul_apply, smul_eq_mul]
        _ = |∑ j, (A * A) i j * w j| := rfl
        _ ≤ ∑ j, |(A * A) i j * w j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, (A * A) i j * |w j| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (hA2_nonneg i j)]
        _ ≤ ∑ j, (A * A) i j * |w i| :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (hA2_nonneg i j)
        _ = (∑ j, (A * A) i j) * |w i| := (Finset.sum_mul _ _ _).symm
        _ = r ^ 2 * |w i| := by rw [hA2_row i]
    have hsq : μ ^ 2 ≤ r ^ 2 := le_of_mul_le_mul_right hle hwi_pos
    nlinarith only [hsq, hr, sq_abs μ, abs_nonneg μ]
