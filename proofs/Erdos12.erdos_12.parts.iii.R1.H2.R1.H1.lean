import OMAReductions.R_Erdos12_erdos_12_parts_iii_R1_H2_R1

-- Credit: @Oceanswave
/-! Proves `Erdos12.erdos_12.parts.iii.R1.H2.R1.H1`: bridges `Erdos12.IsGood` to strictly ordered
non-divisibility `a < b < c → ¬ a ∣ b + c` and lifts the pure-`ℕ` cleared-denominator partial-sum
bound via `summable_of_sum_range_le`. -/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos12_erdos_12_parts_iii_R1_H2_R1.H1 := by
  intro h2 A hgood
  have hno : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c → ¬ a ∣ b + c := by
    intro a ha b hb c hc hab hbc hdvd
    have heq := hgood.2 a ha b hb c hc hdvd hab (lt_trans hab hbc)
    omega
  obtain ⟨M, hM⟩ := h2 A hno
  refine summable_of_sum_range_le (c := (M : ℝ)) (fun k => by positivity) (fun K => ?_)
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hcast :
      ((∑ k ∈ Finset.range K,
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)).card * 2 ^ (K - k) : ℕ) : ℝ) ≤
      ((M * 2 ^ K : ℕ) : ℝ) := by exact_mod_cast hM K
  have hsum_eq :
      (∑ k ∈ Finset.range K,
        (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)).card : ℝ) / (2 ^ k : ℝ)) *
      (2 : ℝ) ^ K =
      ((∑ k ∈ Finset.range K,
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)).card * 2 ^ (K - k) : ℕ) : ℝ) := by
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkK : k ≤ K := (Finset.mem_range.mp hk).le
    have h2k_ne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ k * (2 : ℝ) ^ (K - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkK]
    push_cast
    rw [hpow]
    field_simp [h2k_ne]
  have hmul :
      (∑ k ∈ Finset.range K,
        (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)).card : ℝ) / (2 ^ k : ℝ)) *
      (2 : ℝ) ^ K ≤ (M : ℝ) * (2 : ℝ) ^ K := by
    rw [hsum_eq]
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast
  exact le_of_mul_le_mul_right hmul h2K_pos
