import OMAReductions.R_Erdos252_erdos_252_R1

/-! Proof of H1. -/

open scoped Nat

private lemma sigma_le_pow (k n : ℕ) :
    (ArithmeticFunction.sigma k n : ℝ) ≤ (n : ℝ) ^ (k + 1) := by
  by_cases hn0 : n = 0
  · simp [hn0]
  have h1 : ArithmeticFunction.sigma k n = ∑ d ∈ n.divisors, d ^ k := by
    simp [ArithmeticFunction.sigma_apply]
  rw [h1]
  have hsum : ∑ d ∈ n.divisors, d ^ k ≤ ∑ _d ∈ n.divisors, n ^ k := by
    apply Finset.sum_le_sum
    intro d hd
    exact Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) k
  rw [Finset.sum_const, smul_eq_mul] at hsum
  have hcard : n.divisors.card ≤ n := by
    have hsub : n.divisors ⊆ Finset.Icc 1 n := by
      intro d hd
      rw [Finset.mem_Icc]
      exact ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega),
        Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
    have := Finset.card_le_card hsub
    simpa using this
  have hnat : ∑ d ∈ n.divisors, d ^ k ≤ n ^ (k + 1) := by
    calc ∑ d ∈ n.divisors, d ^ k ≤ n.divisors.card * n ^ k := hsum
      _ ≤ n * n ^ k := Nat.mul_le_mul_right _ hcard
      _ = n ^ (k + 1) := by rw [pow_succ']
  exact_mod_cast hnat

private lemma summable_sigma_div_fac (k : ℕ) :
    Summable (fun n : ℕ => (ArithmeticFunction.sigma k n : ℝ) / (n ! : ℝ)) := by
  have hdom : Summable (fun n : ℕ => (((k + 1)! : ℝ)) * (Real.exp 1) ^ n / (n ! : ℝ)) := by
    have h1 := Real.summable_pow_div_factorial (Real.exp 1)
    simpa [mul_div_assoc] using h1.mul_left (((k + 1)! : ℝ))
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hpow : (n : ℝ) ^ (k + 1) / ((k + 1)! : ℝ) ≤ Real.exp (n : ℝ) :=
    Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) (k + 1)
  have hfac_pos : (0 : ℝ) < ((k + 1)! : ℝ) := by positivity
  have hpow' : (n : ℝ) ^ (k + 1) ≤ ((k + 1)! : ℝ) * Real.exp (n : ℝ) :=
    (div_le_iff₀ hfac_pos).mp hpow |>.trans_eq (mul_comm _ _)
  have hexp : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at hpow'
  exact le_trans (sigma_le_pow k n) hpow'

theorem OMA.solution : OMA.R_Erdos252_erdos_252_R1.H1 := by
  intro h2 k hk hrat
  rcases hrat with ⟨r, hr⟩
  have hq1 : 1 ≤ r.den := r.pos
  obtain ⟨N, hNq, htail_ne⟩ := h2 k hk r.den hq1
  have hsumm := summable_sigma_div_fac k
  have hsplit := hsumm.sum_add_tsum_nat_add (N + 1)
  have hscale : (N ! : ℝ) * Erdos252.erdos_252_sum k =
      ((∑ n ∈ Finset.range (N + 1), (N ! / n !) * ArithmeticFunction.sigma k n : ℕ) : ℝ) +
      ∑' m : ℕ, ((N ! * ∑ d ∈ (N + 1 + m).divisors, d ^ k : ℕ) : ℝ) / ((N + 1 + m) ! : ℝ) := by
    unfold Erdos252.erdos_252_sum
    rw [← hsplit, mul_add, Finset.mul_sum, ← tsum_mul_left]
    congr 1
    · rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hdvd : n ! ∣ N ! := Nat.factorial_dvd_factorial hnN
      have hfac_ne : (n ! : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul, Nat.cast_div hdvd hfac_ne]
      ring
    · apply tsum_congr
      intro m
      rw [add_comm m (N + 1), ArithmeticFunction.sigma_apply, Nat.cast_mul, mul_div_assoc]
  have hrat_int : (N ! : ℝ) * Erdos252.erdos_252_sum k = ((r.num * (N ! / r.den : ℕ) : ℤ) : ℝ) := by
    rw [← hr]
    have hdvd : r.den ∣ N ! := Nat.dvd_factorial r.pos hNq
    have hden_ne : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
    have hcast : ((r : ℝ)) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
    rw [hcast, Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne]
    field_simp
  set P : ℕ := ∑ n ∈ Finset.range (N + 1), (N ! / n !) * ArithmeticFunction.sigma k n
  have hscale' : (N ! : ℝ) * Erdos252.erdos_252_sum k = (P : ℝ) +
      ∑' m : ℕ, ((N ! * ∑ d ∈ (N + 1 + m).divisors, d ^ k : ℕ) : ℝ) / ((N + 1 + m) ! : ℝ) := hscale
  have hM : ∑' m : ℕ, ((N ! * ∑ d ∈ (N + 1 + m).divisors, d ^ k : ℕ) : ℝ) / ((N + 1 + m) ! : ℝ) =
      (((r.num * (N ! / r.den : ℕ) - (P : ℤ) : ℤ)) : ℝ) := by
    have hcomb : (P : ℝ) +
        ∑' m : ℕ, ((N ! * ∑ d ∈ (N + 1 + m).divisors, d ^ k : ℕ) : ℝ) / ((N + 1 + m) ! : ℝ) =
        ((r.num * (N ! / r.den : ℕ) : ℤ) : ℝ) := hscale'.symm.trans hrat_int
    rw [Int.cast_sub, Int.cast_natCast]
    linarith
  exact htail_ne (r.num * (N ! / r.den : ℕ) - (P : ℤ)) hM
