import OMAStatements.S_mo_377343
import Mathlib

-- Credit: @Oceanswave

/-!
Deduction rules for a `0`/`1` linear equation `∑ c_i x_i = r` over `ℚ`. Each summand obeys
`c_i x_i ≤ if 0 < c_i then c_i else 0`, so matching the sum of positive coefficients forces
termwise equality and yields rule (1). Nonnegativity of `c_i x_i` when `c_i ≥ 0` yields rule (3),
and negating `c` and `r` yields rules (2) and (4).
-/

private lemma pos_rule {n : ℕ} {c x : Fin n → ℚ} {r : ℚ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) (hsum : ∑ i, c i * x i = r)
    (hr : r = ∑ i ∈ Finset.univ.filter (fun i => 0 < c i), c i) :
    (∀ i, 0 < c i → x i = 1) ∧ (∀ i, c i < 0 → x i = 0) := by
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (if 0 < c i then c i else 0) - c i * x i := by
    intro i _
    rcases hx i with h | h
    · rw [h, mul_zero, sub_zero]
      split_ifs <;> linarith
    · rw [h, mul_one]
      split_ifs <;> linarith
  have hzero : ∑ i : Fin n, ((if 0 < c i then c i else 0) - c i * x i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hsum, hr, sub_self]
  have heq := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h := heq i (Finset.mem_univ i)
    rcases hx i with hx0 | hx1
    · exfalso
      simp only [if_pos hi, hx0, mul_zero, sub_zero] at h
      linarith
    · exact hx1
  · have h := heq i (Finset.mem_univ i)
    rcases hx i with hx0 | hx1
    · exact hx0
    · exfalso
      have hnot : ¬ (0 < c i) := by linarith
      simp only [if_neg hnot, hx1, mul_one, zero_sub] at h
      linarith

private lemma nonneg_zero_rule {n : ℕ} {c x : Fin n → ℚ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) (hsum : ∑ i, c i * x i = 0) (hc : ∀ i, 0 ≤ c i) :
    ∀ i, 0 < c i → x i = 0 := by
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ c i * x i := by
    intro i _
    rcases hx i with h | h
    · rw [h, mul_zero]
    · rw [h, mul_one]
      exact hc i
  have heq := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
  intro i hi
  have h := heq i (Finset.mem_univ i)
  rcases hx i with hx0 | hx1
  · exact hx0
  · exfalso
    rw [hx1, mul_one] at h
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_377343.main := by
  intro _ c x r hx hsum
  refine ⟨fun hr => pos_rule hx hsum hr, fun hr => ?_, fun hr hc => ?_, fun hr hc => ?_⟩
  · have hsum' : ∑ i, (-c i) * x i = -r := by
      simp only [neg_mul, Finset.sum_neg_distrib, hsum]
    have hr' : -r = ∑ i ∈ Finset.univ.filter (fun i => 0 < -c i), (-c i) := by
      rw [hr, Finset.sum_neg_distrib]
      refine congrArg Neg.neg (Finset.sum_congr ?_ fun _ _ => rfl)
      ext
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_pos]
    have h := pos_rule hx hsum' hr'
    exact ⟨fun i hi => h.1 i (neg_pos.mpr hi), fun i hi => h.2 i (neg_lt_zero.mpr hi)⟩
  · exact nonneg_zero_rule hx (hr ▸ hsum) hc
  · have hsum' : ∑ i, (-c i) * x i = 0 := by
      simp only [neg_mul, Finset.sum_neg_distrib, hsum, hr, neg_zero]
    exact fun i hi =>
      nonneg_zero_rule hx hsum' (fun j => neg_nonneg.mpr (hc j)) i (neg_pos.mpr hi)
