import PascalAt199
import PascalFractionalMass

namespace PascalFractionalRows
open MeasureTheory ProbabilityTheory PascalFlux OMA.S_mo_479618 Filter

theorem cell_cap (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) : cell c n j ≤ 2^n := by
  induction n generalizing j with
  | zero =>
    by_cases hn : j < 0
    · simp [cell_neg _ _ _ hn]
    by_cases hz : j = 0
    · subst j; simp [cell,row]
    rw [cell_above _ _ _ (by omega)]
    omega
  | succ n ih =>
    rw [padded.1,pow_succ]
    have h := ih (j-1)
    have h' := ih j
    unfold combine
    split
    · omega
    · simp only [Nat.dist]; omega

noncomputable def powerSum (s : ℝ) (c : ℕ × ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (cell c n j : ℝ) ^ s

theorem row_chord {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (c : ℕ × ℕ → Bool) (n : ℕ) :
    ((2:ℝ)^(s-1))^n * ((row c n).sum : ℝ) ≤ powerSum s c n := by
  have he : ((2:ℝ)^(s-1))^n = ((2:ℝ)^n)^(s-1) := by
    rw [← Real.rpow_mul_natCast (by norm_num),mul_comm,Real.rpow_natCast_mul (by norm_num)]
  have hsum := padded.2 c n 0 (n+1) (by omega)
  simp only [Nat.cast_zero,sub_zero] at hsum
  rw [he,← hsum,Nat.cast_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => PascalFractionalMass.chord hs hs' (by positivity)
    (by exact_mod_cast cell_cap c n i)

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ × ℕ → Ω → Bool)

theorem integrable_sum (hm : ∀ i, Measurable (C i)) (s : ℝ) (n : ℕ) :
    Integrable (fun ω => powerSum s (fun i => C i ω) n) μ :=
  PascalExpectation.row_test μ C hm n (fun x => ∑ j ∈ Finset.range (n+1), (x j:ℝ)^s)

theorem expected_power_sum (p : ℝ) (hp : 199/1000 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) {s : ℝ} (hs : 0<s)
    (hs' : s≤1) (n : ℕ) :
    (1999998/3144394:ℝ) * ((10001/10000:ℝ) * (2:ℝ)^(s-1))^n ≤
       ∫ ω, powerSum s (fun i => C i ω) n ∂μ := by
  let b : ℝ := (2:ℝ)^(s-1)
  have hb : 0 ≤ b^n := pow_nonneg (Real.rpow_nonneg (by norm_num) _) _
  have hmass := RandomizedPascal199.expected_row_mass μ p C hp hp' hm hi h n
  have hint := integral_mono ((PascalFinish.mass_test μ C hm n).const_mul (b^n))
    (integrable_sum μ C hm s n) (fun ω => row_chord hs hs' (fun i => C i ω) n)
  rw [integral_const_mul] at hint
  change (1999998/3144394:ℝ)*((10001/10000:ℝ)*b)^n ≤ _
  rw [mul_pow]
  linarith only [hint,mul_le_mul_of_nonneg_left hmass hb]

noncomputable def prefixMean (s : ℝ) (c : ℕ × ℕ → Bool) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range N, powerSum s c n) / ((N:ℝ)*(N+1)/2)

/-- Growth of the last row already exceeds the polynomial prefix normalization. -/
theorem expected_prefix_diverges (p : ℝ) (hp : 199/1000 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) {s : ℝ} (hs : 0<s)
    (hs' : s≤1) (hgain : 1 < (10001/10000:ℝ)*(2:ℝ)^(s-1)) :
    Tendsto (fun N => ∫ ω, prefixMean s (fun i => C i ω) N ∂μ) atTop atTop := by
  let r : ℝ := (10001/10000:ℝ)*(2:ℝ)^(s-1)
  change 1 < r at hgain
  let S := fun n : ℕ => ∫ ω, powerSum s (fun i => C i ω) n ∂μ
  have hS (n : ℕ) : r^n ≤ 2*S n := by
    have h0 := expected_power_sum μ C p hp hp' hm hi h hs hs' n
    change (1999998/3144394:ℝ)*r^n ≤ S n at h0
    have hn := pow_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1) hgain.le) n
    change 0 ≤ r^n at hn
    linarith
  have hint (N : ℕ) : (∫ ω, prefixMean s (fun i => C i ω) N ∂μ) =
       (∑ n ∈ Finset.range N, S n)/((N:ℝ)*(N+1)/2) := by
    simp only [prefixMean,integral_div,integral_finsetSum _ (fun n _ => integrable_sum μ C hm s n),S]
  have he := (tendsto_pow_const_div_const_pow_of_one_lt 3 hgain).eventually_lt_const
    (by norm_num : (0:ℝ)<1/12)
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  apply tendsto_atTop_mono' atTop _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max k 2+1)] with N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hn : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hsmall := (div_lt_div_iff₀ (pow_pos (by linarith : 0 < r) _) (by norm_num : (0:ℝ)<12)).mp
    (hk n (by omega))
  have hsum : 0 ≤ ∑ j ∈ Finset.range n, S j := Finset.sum_nonneg fun j _ =>
    integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [hint,Finset.sum_range_succ]
  apply (le_div_iff₀ (by positivity)).mpr
  push_cast
  have hden : ((n:ℝ)+1)*(((n:ℝ)+1)*((n:ℝ)+1+1)/2) ≤ 6*(n:ℝ)^3 := by
    have hquad : (n:ℝ)^2 ≥ 2*n := by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n) (sub_nonneg.mpr hn)]
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr hn)]
  nlinarith only [hden,hsmall,hS n,hsum]

#print axioms expected_prefix_diverges
#print axioms expected_power_sum
end PascalFractionalRows
