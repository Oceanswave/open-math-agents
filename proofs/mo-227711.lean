import OMAStatements.S_mo_227711
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-227711` (Entropy of `M v` for a singular `±1` matrix)

We first prove that for any `n × n` integer matrix `M` whose map `M.mulVec` is injective on the
set `signs n = {-1, 1}^n` of cardinality `2 ^ n`, each value in the image has probability
`1 / 2 ^ n`, so the Shannon entropy in bits equals `n`.

For the first part, if `M.det ≠ 0`, multiplying `M *ᵥ (v - w) = 0` on the left by `M.adjugate`
gives `M.det • (v - w) = 0`, whence `v = w`, so `M.mulVec` is injective on `signs n`.

For the second part, we construct the `5 × 5` sign matrix `M5` with rows
`(1, 1, -1, -1, -1)`, `(1, -1, 1, -1, -1)`, `(1, -1, -1, 1, -1)`, `(1, -1, -1, -1, 1)`, and
`(1, 1, -1, -1, -1)`. Rows `0` and `4` coincide, so `M5.det = 0`. Yet if `v, w ∈ {-1, 1}^5`
satisfy `M5 *ᵥ v = M5 *ᵥ w`, rows `0` through `3` force `v 1 - w 1 = v 2 - w 2 = v 3 - w 3 = v 4 - w 4`
and `v 0 - w 0 = 2 * (v 1 - w 1)`; since `v i, w i ∈ {-1, 1}` we cannot have `|v 0 - w 0| = 4`,
so `v = w`. Hence `M5.mulVec` is injective on `signs 5` and `entropy M5 = 5`.
-/

namespace OMA.S_mo_227711.ProofAux

open OMA.S_mo_227711

private lemma signs_card (n : ℕ) : (signs n).card = 2 ^ n := by
  unfold signs
  rw [Fintype.card_piFinset]
  have h2 : ({(-1 : ℤ), (1 : ℤ)} : Finset ℤ).card = 2 := by decide
  simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma entropy_of_injOn {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hinj : Set.InjOn M.mulVec (signs n)) :
    entropy M = (n : ℝ) := by
  have hprob : ∀ y ∈ (signs n).image M.mulVec, prob M y = (1 : ℝ) / (2 : ℝ) ^ n := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨v₀, hv₀, rfl⟩
    unfold prob
    have hfilt : (signs n).filter (fun v => M.mulVec v = M.mulVec v₀) = {v₀} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hmv⟩
        exact hinj hv hv₀ hmv
      · rintro rfl
        exact ⟨hv₀, rfl⟩
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  have hlog : Real.logb 2 ((1 : ℝ) / (2 : ℝ) ^ n) = -(n : ℝ) := by
    rw [one_div, Real.logb_inv, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hsum : ∑ y ∈ (signs n).image M.mulVec, prob M y * Real.logb 2 (prob M y) =
      ∑ _y ∈ (signs n).image M.mulVec, ((1 : ℝ) / (2 : ℝ) ^ n) * (-(n : ℝ)) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hprob y hy, hlog]
  have hcard : ((signs n).image M.mulVec).card = 2 ^ n := by
    rw [Finset.card_image_of_injOn hinj, signs_card]
  have h2ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  unfold entropy
  rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc -((2 : ℝ) ^ n * (1 / (2 : ℝ) ^ n * -(n : ℝ)))
      = ((2 : ℝ) ^ n / (2 : ℝ) ^ n) * (n : ℝ) := by ring
    _ = 1 * (n : ℝ) := by rw [div_self h2ne]
    _ = (n : ℝ) := one_mul _

private lemma injOn_of_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hdet : M.det ≠ 0) :
    Set.InjOn M.mulVec (signs n) := by
  intro v _ w _ hvw
  have hdiff : M.mulVec (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  have hadj : (M.adjugate * M).mulVec (v - w) = 0 := by
    rw [← Matrix.mulVec_mulVec, hdiff, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  ext i
  have hi : M.det * (v i - w i) = 0 := by
    simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hadj i
  have hsub : v i - w i = 0 := (mul_eq_zero.mp hi).resolve_left hdet
  exact sub_eq_zero.mp hsub

private def M5 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j =>
    if j = 0 then 1
    else if i.val + 1 = j.val then 1
    else if i = 4 ∧ j = 1 then 1
    else -1

private lemma M5_isSign : IsSign M5 := by
  intro i j
  unfold M5
  simp only [Matrix.of_apply]
  split_ifs <;> simp

private lemma M5_det : M5.det = 0 :=
  Matrix.det_zero_of_row_eq (by decide : (0 : Fin 5) ≠ 4) (by ext j; fin_cases j <;> rfl)

private lemma sum_fin5 (f : Fin 5 → ℤ) :
    ∑ j : Fin 5, f j = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0)))) = f 0 + f 1 + f 2 + f 3 + f 4
  ring

private lemma M5_mulVec_0 (u : Fin 5 → ℤ) :
    M5.mulVec u 0 = u 0 + u 1 - u 2 - u 3 - u 4 := by
  simp only [Matrix.mulVec, dotProduct, sum_fin5]
  rw [show M5 0 0 = 1 by decide, show M5 0 1 = 1 by decide, show M5 0 2 = -1 by decide,
    show M5 0 3 = -1 by decide, show M5 0 4 = -1 by decide]
  ring

private lemma M5_mulVec_1 (u : Fin 5 → ℤ) :
    M5.mulVec u 1 = u 0 - u 1 + u 2 - u 3 - u 4 := by
  simp only [Matrix.mulVec, dotProduct, sum_fin5]
  rw [show M5 1 0 = 1 by decide, show M5 1 1 = -1 by decide, show M5 1 2 = 1 by decide,
    show M5 1 3 = -1 by decide, show M5 1 4 = -1 by decide]
  ring

private lemma M5_mulVec_2 (u : Fin 5 → ℤ) :
    M5.mulVec u 2 = u 0 - u 1 - u 2 + u 3 - u 4 := by
  simp only [Matrix.mulVec, dotProduct, sum_fin5]
  rw [show M5 2 0 = 1 by decide, show M5 2 1 = -1 by decide, show M5 2 2 = -1 by decide,
    show M5 2 3 = 1 by decide, show M5 2 4 = -1 by decide]
  ring

private lemma M5_mulVec_3 (u : Fin 5 → ℤ) :
    M5.mulVec u 3 = u 0 - u 1 - u 2 - u 3 + u 4 := by
  simp only [Matrix.mulVec, dotProduct, sum_fin5]
  rw [show M5 3 0 = 1 by decide, show M5 3 1 = -1 by decide, show M5 3 2 = -1 by decide,
    show M5 3 3 = -1 by decide, show M5 3 4 = 1 by decide]
  ring

private lemma injOn_M5 : Set.InjOn M5.mulVec (signs 5) := by
  intro v hv w hw hvw
  have hmem : ∀ u ∈ signs 5, ∀ j : Fin 5, u j = -1 ∨ u j = 1 := by
    intro u hu j
    have hj := Fintype.mem_piFinset.mp hu j
    simpa [Finset.mem_insert, Finset.mem_singleton] using hj
  have hv0 := hmem v hv 0
  have hw0 := hmem w hw 0
  have hv1 := hmem v hv 1
  have hw1 := hmem w hw 1
  have h0 : M5.mulVec v 0 = M5.mulVec w 0 := congr_fun hvw 0
  have h1 : M5.mulVec v 1 = M5.mulVec w 1 := congr_fun hvw 1
  have h2 : M5.mulVec v 2 = M5.mulVec w 2 := congr_fun hvw 2
  have h3 : M5.mulVec v 3 = M5.mulVec w 3 := congr_fun hvw 3
  rw [M5_mulVec_0, M5_mulVec_0] at h0
  rw [M5_mulVec_1, M5_mulVec_1] at h1
  rw [M5_mulVec_2, M5_mulVec_2] at h2
  rw [M5_mulVec_3, M5_mulVec_3] at h3
  have heq12 : v 1 - w 1 = v 2 - w 2 := by omega
  have heq13 : v 1 - w 1 = v 3 - w 3 := by omega
  have heq14 : v 1 - w 1 = v 4 - w 4 := by omega
  have heq01 : v 0 - w 0 = 2 * (v 1 - w 1) := by omega
  have hv0_bd : -1 ≤ v 0 ∧ v 0 ≤ 1 := by rcases hv0 with h | h <;> omega
  have hw0_bd : -1 ≤ w 0 ∧ w 0 ≤ 1 := by rcases hw0 with h | h <;> omega
  clear hv0 hw0
  have h1_eq : v 1 = w 1 := by
    rcases hv1 with h | h <;> rcases hw1 with h' | h' <;> omega
  clear hv1 hw1
  ext j
  fin_cases j
  · change v 0 = w 0; omega
  · change v 1 = w 1; omega
  · change v 2 = w 2; omega
  · change v 3 = w 3; omega
  · change v 4 = w 4; omega

lemma main_proof :
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), IsSign M → M.det ≠ 0 → entropy M = n) ∧
    ∃ M : Matrix (Fin 5) (Fin 5) ℤ, IsSign M ∧ M.det = 0 ∧ entropy M = 5 := by
  refine ⟨?_, ?_⟩
  · intro n M _ hdet
    exact entropy_of_injOn M (injOn_of_det_ne_zero M hdet)
  · refine ⟨M5, M5_isSign, M5_det, ?_⟩
    simpa using entropy_of_injOn M5 injOn_M5

end OMA.S_mo_227711.ProofAux

theorem OMA.solution : type_of% @OMA.S_mo_227711.main :=
  OMA.S_mo_227711.ProofAux.main_proof
