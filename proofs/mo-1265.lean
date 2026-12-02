import OMAStatements.S_mo_1265
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  intro k hk ⟨m, hm⟩
  by_cases hle : m ≤ 2 * k + 1
  · have hsq : m ^ 2 ≤ (2 * k + 1) ^ 2 := Nat.pow_le_pow_left hle 2
    nlinarith
  · have hge : 2 * k + 2 ≤ m := by omega
    have hsq : (2 * k + 2) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hge 2
    nlinarith
