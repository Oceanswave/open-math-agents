import OMAReductions.R_Erdos18_erdos_18b_R1_H2_R1

-- Credit: @Oceanswave
/-! Proves `Erdos18.erdos_18b.R1.H2.R1.H1`: discharges `1 ≤ m ≤ n`, `m = n! / 2`, and `m = n!`
as singletons, and reflects `n! / 2 < m < n!` to `m - n! / 2 < n! / 2` by inserting `n! / 2`
while absorbing `card + 1` via exponent shift `k + 1`. -/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos18_erdos_18b_R1_H2_R1.H1 := by
  intro h2 k hk
  obtain ⟨N, hN⟩ := h2 (k + 1) (by omega)
  refine ⟨max (max N 4) (2 ^ (k * (k + 1))), fun n hn m hm1 hmf => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 4) (le_trans (le_max_left _ _) hn)
  have hn4 : 4 ≤ n := le_trans (le_max_right N 4) (le_trans (le_max_left _ _) hn)
  have hnPow : 2 ^ (k * (k + 1)) ≤ n := le_trans (le_max_right _ _) hn
  have h2dvd : 2 ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hhalf_dvd : n.factorial / 2 ∣ n.factorial := Nat.div_dvd_of_dvd h2dvd
  have hhalf_mul : 2 * (n.factorial / 2) = n.factorial := Nat.mul_div_cancel' h2dvd
  have hlt_half : ∀ m' : ℕ, 1 ≤ m' → m' < n.factorial / 2 →
      ∃ B : Finset ℕ, (∀ d ∈ B, d ∣ n.factorial ∧ d < n.factorial / 2) ∧
        ∑ d ∈ B, d = m' ∧ B.card ^ (k + 1) < n := by
    intro m' hm'1 hm'lt
    by_cases hle : m' ≤ n
    · refine ⟨{m'}, ?_, by simp, ?_⟩
      · intro d hd
        rw [Finset.mem_singleton] at hd
        subst hd
        exact ⟨Nat.dvd_factorial hm'1 hle, hm'lt⟩
      · simp; omega
    · exact hN n hnN m' (by omega) hm'lt
  by_cases hm_eq_f : m = n.factorial
  · subst hm_eq_f
    refine ⟨{n.factorial}, fun d hd => by rw [Finset.mem_singleton.mp hd], by simp, ?_⟩
    simp; omega
  · by_cases hm_eq_half : m = n.factorial / 2
    · subst hm_eq_half
      refine ⟨{n.factorial / 2}, fun d hd => by rw [Finset.mem_singleton.mp hd]; exact hhalf_dvd,
        by simp, ?_⟩
      simp; omega
    · by_cases hm_lt : m < n.factorial / 2
      · obtain ⟨B, hBdvd, hBsum, hBcard⟩ := hlt_half m hm1 hm_lt
        refine ⟨B, fun d hd => (hBdvd d hd).1, hBsum, ?_⟩
        have h1 : B.card ^ k ≤ B.card ^ (k + 1) := by
          by_cases h0 : B.card = 0
          · rw [h0, zero_pow (by omega), zero_pow (by omega)]
          · exact Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
        omega
      · set m' := m - n.factorial / 2 with hm'_def
        have hm'1 : 1 ≤ m' := by omega
        have hm'lt : m' < n.factorial / 2 := by omega
        obtain ⟨B, hBdvd, hBsum, hBcard⟩ := hlt_half m' hm'1 hm'lt
        have hnotmem : n.factorial / 2 ∉ B := fun hmem => lt_irrefl _ (hBdvd _ hmem).2
        have hBpos : 1 ≤ B.card := by
          by_contra h0
          have hBe : B = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [hBe, Finset.sum_empty] at hBsum
          omega
        refine ⟨insert (n.factorial / 2) B, ?_, ?_, ?_⟩
        · intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hdB
          · exact hhalf_dvd
          · exact (hBdvd d hdB).1
        · rw [Finset.sum_insert hnotmem, hBsum]
          omega
        · rw [Finset.card_insert_of_notMem hnotmem]
          have hpow_lt : ((B.card + 1) ^ k) ^ (k + 1) < n ^ (k + 1) := by
            have hle2 : B.card + 1 ≤ 2 * B.card := by omega
            have hstep1 : (B.card + 1) ^ k ≤ 2 ^ k * B.card ^ k := by
              calc (B.card + 1) ^ k ≤ (2 * B.card) ^ k := Nat.pow_le_pow_left hle2 k
                _ = 2 ^ k * B.card ^ k := Nat.mul_pow 2 B.card k
            have hstep2 : ((B.card + 1) ^ k) ^ (k + 1) ≤
                2 ^ (k * (k + 1)) * (B.card ^ (k + 1)) ^ k := by
              calc ((B.card + 1) ^ k) ^ (k + 1)
                  ≤ (2 ^ k * B.card ^ k) ^ (k + 1) := Nat.pow_le_pow_left hstep1 (k + 1)
                _ = (2 ^ k) ^ (k + 1) * (B.card ^ k) ^ (k + 1) := Nat.mul_pow _ _ _
                _ = 2 ^ (k * (k + 1)) * (B.card ^ (k + 1)) ^ k := by
                    rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm k (k + 1)]
            have hstep3 : (B.card ^ (k + 1)) ^ k < n ^ k :=
              Nat.pow_lt_pow_left hBcard (by omega)
            have h2pos : 0 < 2 ^ (k * (k + 1)) := pow_pos (by omega) _
            calc ((B.card + 1) ^ k) ^ (k + 1)
                ≤ 2 ^ (k * (k + 1)) * (B.card ^ (k + 1)) ^ k := hstep2
              _ < 2 ^ (k * (k + 1)) * n ^ k := Nat.mul_lt_mul_of_pos_left hstep3 h2pos
              _ ≤ n * n ^ k := Nat.mul_le_mul_right (n ^ k) hnPow
              _ = n ^ (k + 1) := by rw [pow_succ']
          exact (Nat.pow_lt_pow_iff_left (by omega : k + 1 ≠ 0)).mp hpow_lt
