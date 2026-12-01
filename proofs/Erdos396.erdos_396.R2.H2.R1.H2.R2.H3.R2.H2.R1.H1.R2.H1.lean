import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R2
-- Credit: @Oceanswave
/-! By induction on `j`, a base-`p` carry `p ^ j ≤ 2 * (m % p ^ j)` yields an upper-half digit `p ≤ 2 * (m / p ^ r % p)`. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R2.H1 := by
  intro p m j
  by_cases hp : p = 0
  · subst hp; intro _; exact ⟨0, by omega⟩
  induction j with
  | zero => intro h; simp only [pow_zero, Nat.mod_one, mul_zero] at h; omega
  | succ j ih =>
    intro h
    by_cases hd : p ≤ 2 * (m / p ^ j % p)
    · exact ⟨j, hd⟩
    · apply ih
      have hr : m % p ^ j < p ^ j := Nat.mod_lt m (Nat.pos_of_ne_zero (pow_ne_zero j hp))
      have hlt : m % p ^ j + p ^ j * (m / p ^ j % p) < p ^ (j + 1) := by
        have hm_lt : m / p ^ j % p + 1 ≤ p := Nat.mod_lt (m / p ^ j) (Nat.pos_of_ne_zero hp)
        have h1 := Nat.mul_le_mul_left (p ^ j) hm_lt
        rw [mul_add, mul_one] at h1; rw [pow_succ]; omega
      have hm : m = p ^ (j + 1) * (m / p ^ j / p) + (m % p ^ j + p ^ j * (m / p ^ j % p)) :=
        calc m = p ^ j * (m / p ^ j) + m % p ^ j := (Nat.div_add_mod m (p ^ j)).symm
          _ = p ^ j * (p * (m / p ^ j / p) + m / p ^ j % p) + m % p ^ j := by rw [Nat.div_add_mod (m / p ^ j) p]
          _ = p ^ (j + 1) * (m / p ^ j / p) + (m % p ^ j + p ^ j * (m / p ^ j % p)) := by rw [pow_succ]; ring
      have hmod : m % p ^ (j + 1) = m % p ^ j + p ^ j * (m / p ^ j % p) := by
        calc m % p ^ (j + 1) = (p ^ (j + 1) * (m / p ^ j / p) + (m % p ^ j + p ^ j * (m / p ^ j % p))) % p ^ (j + 1) := by rw [← hm]
          _ = m % p ^ j + p ^ j * (m / p ^ j % p) := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hmul : 2 * (p ^ j * (m / p ^ j % p)) + p ^ j ≤ p ^ j * p :=
        calc 2 * (p ^ j * (m / p ^ j % p)) + p ^ j = p ^ j * (2 * (m / p ^ j % p) + 1) := by ring
          _ ≤ p ^ j * p := Nat.mul_le_mul_left (p ^ j) (by omega)
      rw [hmod, pow_succ] at h; omega
