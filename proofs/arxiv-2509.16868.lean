import OMAStatements.S_arxiv_2509_16868
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2509.16868`: Generalized log-concavity inequality

By symmetry in `k` (`k` vs `-k`), it suffices to show `a (i - n) * a (i + n) ≤ a i ^ 2` for
every `n : ℕ` and `i : ℤ`. If `a (i - n) = 0` or `a (i + n) = 0`, the left-hand side is zero
and the inequality is immediate.

Otherwise the no-internal-zeros hypothesis and nonnegativity force `a u > 0` for all integers
`u ∈ [i - n, i + n]`. Log-concavity implies that consecutive ratios `a (j + 1) / a j` are
nonincreasing on this interval (`ratio_anti`), and induction on `n` gives
`a (q + n) / a q ≤ a (p + n) / a p` whenever `p ≤ q` (`step_le`). Applying this to
`p = i - n` and `q = i` yields `a (i + n) / a i ≤ a i / a (i - n)`, i.e.,
`a (i - n) * a (i + n) ≤ a i ^ 2`.
-/

namespace OMA.S_arxiv_2509_16868.ProofAux

private lemma ratio_step {a : ℤ → ℝ} (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2)
    {j : ℤ} (h0 : 0 < a j) (h1 : 0 < a (j + 1)) :
    a (j + 2) / a (j + 1) ≤ a (j + 1) / a j := by
  rw [div_le_div_iff₀ h1 h0]
  have h := hlc (j + 1)
  have hsub : j + 1 - 1 = j := by omega
  have hadd : j + 1 + 1 = j + 2 := by omega
  rw [hsub, hadd, sq] at h
  rw [mul_comm]
  exact h

private lemma ratio_anti {a : ℤ → ℝ} (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2) :
    ∀ (d : ℕ) (p : ℤ), (∀ u : ℤ, p ≤ u → u ≤ p + d + 1 → 0 < a u) →
      a (p + d + 1) / a (p + d) ≤ a (p + 1) / a p := by
  intro d
  induction d with
  | zero =>
    intro p _
    exact le_of_eq (by rw [Nat.cast_zero, add_zero])
  | succ m ih =>
    intro p hpos
    have heq1 : p + ((m + 1 : ℕ) : ℤ) + 1 = p + m + 2 := by push_cast; omega
    have heq2 : p + ((m + 1 : ℕ) : ℤ) = p + m + 1 := by push_cast; omega
    have hih : a (p + m + 1) / a (p + m) ≤ a (p + 1) / a p :=
      ih p fun u hu1 hu2 => hpos u hu1 (by rw [heq1]; omega)
    have hstep : a (p + m + 2) / a (p + m + 1) ≤ a (p + m + 1) / a (p + m) :=
      ratio_step hlc (hpos (p + m) (by omega) (by rw [heq1]; omega))
        (hpos (p + m + 1) (by omega) (by rw [heq1]; omega))
    rw [heq1, heq2]
    exact le_trans hstep hih

private lemma step_le {a : ℤ → ℝ} (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2) :
    ∀ (n : ℕ) (p q : ℤ), p ≤ q → (∀ u : ℤ, p ≤ u → u ≤ q + n → 0 < a u) →
      a (q + n) / a q ≤ a (p + n) / a p := by
  intro n
  induction n with
  | zero =>
    intro p q hpq hpos
    exact le_of_eq (by
      rw [Nat.cast_zero, add_zero, add_zero,
        div_self (hpos q hpq (le_of_eq (by rw [Nat.cast_zero, add_zero]))).ne',
        div_self (hpos p le_rfl (by rw [Nat.cast_zero, add_zero]; exact hpq)).ne'])
  | succ m ih =>
    intro p q hpq hpos
    have heq_q : q + ((m + 1 : ℕ) : ℤ) = q + m + 1 := by push_cast; omega
    have heq_p : p + ((m + 1 : ℕ) : ℤ) = p + m + 1 := by push_cast; omega
    have hto : ((q - p).toNat : ℤ) = q - p := Int.toNat_of_nonneg (sub_nonneg.2 hpq)
    have hd_eq : p + m + ((q - p).toNat : ℤ) = q + m := by rw [hto]; omega
    have hih : a (q + m) / a q ≤ a (p + m) / a p :=
      ih p q hpq fun u hu1 hu2 => hpos u hu1 (by rw [heq_q]; omega)
    have hrat : a (q + m + 1) / a (q + m) ≤ a (p + m + 1) / a (p + m) := by
      have h := ratio_anti hlc (q - p).toNat (p + m) fun u hu1 hu2 =>
        hpos u (by omega) (by rw [heq_q]; rw [hd_eq] at hu2; exact hu2)
      rwa [hd_eq] at h
    have hp0 : 0 < a p := hpos p le_rfl (by rw [heq_q]; omega)
    have hqm : 0 < a (q + m) := hpos (q + m) (by omega) (by rw [heq_q]; omega)
    have hpm : 0 < a (p + m) := hpos (p + m) (by omega) (by rw [heq_q]; omega)
    have hqm1 : 0 < a (q + m + 1) := hpos (q + m + 1) (by omega) (le_of_eq heq_q.symm)
    have hmul : (a (q + m) / a q) * (a (q + m + 1) / a (q + m)) ≤
        (a (p + m) / a p) * (a (p + m + 1) / a (p + m)) :=
      mul_le_mul hih hrat (div_pos hqm1 hqm).le (div_pos hpm hp0).le
    have hcancel_q : (a (q + m) / a q) * (a (q + m + 1) / a (q + m)) = a (q + m + 1) / a q := by
      rw [div_mul_div_comm, mul_comm (a (q + m)) (a (q + m + 1)),
        mul_div_mul_right _ _ hqm.ne']
    have hcancel_p : (a (p + m) / a p) * (a (p + m + 1) / a (p + m)) = a (p + m + 1) / a p := by
      rw [div_mul_div_comm, mul_comm (a (p + m)) (a (p + m + 1)),
        mul_div_mul_right _ _ hpm.ne']
    rw [heq_q, heq_p]
    rwa [hcancel_q, hcancel_p] at hmul

private lemma main_nat {a : ℤ → ℝ} (hnn : ∀ i, 0 ≤ a i)
    (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2)
    (hnozero : ∀ i j k : ℤ, i < j → j < k → a i ≠ 0 → a k ≠ 0 → a j ≠ 0)
    (i : ℤ) (n : ℕ) : a (i - n) * a (i + n) ≤ a i ^ 2 := by
  by_cases hl : a (i - n) = 0
  · rw [hl, zero_mul]
    exact sq_nonneg (a i)
  by_cases hr : a (i + n) = 0
  · rw [hr, mul_zero]
    exact sq_nonneg (a i)
  have hpos : ∀ u : ℤ, i - n ≤ u → u ≤ i + n → 0 < a u := by
    intro u hu1 hu2
    rcases eq_or_lt_of_le hu1 with rfl | hlt1
    · exact lt_of_le_of_ne (hnn _) (Ne.symm hl)
    rcases eq_or_lt_of_le hu2 with rfl | hlt2
    · exact lt_of_le_of_ne (hnn _) (Ne.symm hr)
    exact lt_of_le_of_ne (hnn u) (Ne.symm (hnozero (i - n) u (i + n) hlt1 hlt2 hl hr))
  have hstep : a (i + n) / a i ≤ a (i - n + n) / a (i - n) :=
    step_le hlc n (i - n) i (by omega) hpos
  rw [sub_add_cancel] at hstep
  have hmul : a (i + n) * a (i - n) ≤ a i * a i :=
    (div_le_div_iff₀ (hpos i (by omega) (by omega)) (hpos (i - n) le_rfl (by omega))).1 hstep
  rw [mul_comm, ← sq] at hmul
  exact hmul

private lemma main_proof : ∀ a : ℤ → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2) →
    (∀ i j k : ℤ, i < j → j < k → a i ≠ 0 → a k ≠ 0 → a j ≠ 0) →
    ∀ i k : ℤ, a (i - k) * a (i + k) ≤ a i ^ 2 := by
  intro a hnn hlc hnozero i k
  rcases Int.natAbs_eq k with hk | hk
  · rw [hk]
    exact main_nat hnn hlc hnozero i k.natAbs
  · rw [hk, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
    exact main_nat hnn hlc hnozero i k.natAbs

end OMA.S_arxiv_2509_16868.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_16868.main :=
  OMA.S_arxiv_2509_16868.ProofAux.main_proof
