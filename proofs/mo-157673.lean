import OMAStatements.S_mo_157673
import Mathlib

-- Credit: @Oceanswave

/-!
With `B > 0` fixed, the box `{x : Fin n → ℤ | ∀ i, |(x i : ℝ)| ≤ 2 * B}` is finite, so
`count F X B` is uniformly bounded in `X` by the cardinality of that box. Taking `n = 1`,
`F = MvPolynomial.X 0` (total degree `1`), and `B = 1`, the proposed lower bound
`c * X ^ (1 / 1) = c * X` grows without bound as `X → ∞`, refuting the statement.
-/

namespace OMA.P_mo_157673

open OMA.S_mo_157673

private lemma refute :
    ¬ (∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (B : ℝ),
      0 < n → 0 < F.totalDegree → 0 < B →
      ∃ (c C X₀ : ℝ), 0 < c ∧ 0 < C ∧
        ∀ X ≥ X₀, c * X ^ ((n : ℝ) / (F.totalDegree : ℝ)) ≤ count F X B ∧
          (count F X B : ℝ) ≤ C * X ^ ((n : ℝ) / (F.totalDegree : ℝ))) := by
  intro hmain
  let F : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0
  have hdeg : F.totalDegree = 1 := MvPolynomial.totalDegree_X 0
  obtain ⟨c, _, X₀, hc, _, hX⟩ :=
    hmain 1 F (1 : ℝ) Nat.one_pos (by rw [hdeg]; exact Nat.one_pos) one_pos
  let T : Finset (Fin 1 → ℤ) := Fintype.piFinset fun _ : Fin 1 => Finset.Icc (-2 : ℤ) 2
  let X : ℝ := max X₀ (((T.card : ℝ) + 1) / c)
  have hle : c * X ^ (((1 : ℕ) : ℝ) / (F.totalDegree : ℝ)) ≤ (count F X 1 : ℝ) :=
    (hX X (le_max_left _ _)).1
  have hpow : X ^ (((1 : ℕ) : ℝ) / (F.totalDegree : ℝ)) = X := by
    rw [hdeg]
    simp [Real.rpow_one]
  have hcount : count F X 1 ≤ T.card := by
    have hsub : {x : Fin 1 → ℤ | -(X) ≤ (MvPolynomial.eval x F : ℤ) ∧
        (MvPolynomial.eval x F : ℤ) ≤ X ∧
        (∃ i, (1 : ℝ) < |(x i : ℝ)|) ∧ (∀ i, |(x i : ℝ)| ≤ 2 * 1)} ⊆ (T : Set (Fin 1 → ℤ)) := by
      intro x hx
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      have hbi : |(x i : ℝ)| ≤ 2 := by simpa using hx.2.2.2 i
      have habs := abs_le.mp hbi
      have h1 : (-2 : ℤ) ≤ x i := by exact_mod_cast habs.1
      have h2 : x i ≤ (2 : ℤ) := by exact_mod_cast habs.2
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    exact (Set.ncard_le_ncard hsub T.finite_toSet).trans_eq (Set.ncard_coe_finset T)
  have hcountR : (count F X 1 : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hcount
  have hbig : (T.card : ℝ) + 1 ≤ c * X := by
    calc (T.card : ℝ) + 1 = ((T.card : ℝ) + 1) / c * c := (div_mul_cancel₀ _ hc.ne').symm
      _ = c * (((T.card : ℝ) + 1) / c) := mul_comm _ _
      _ ≤ c * X := mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
  rw [hpow] at hle
  linarith

end OMA.P_mo_157673

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157673.main) :=
  OMA.P_mo_157673.refute
