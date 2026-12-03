import OMAStatements.S_mo_260813
import Mathlib

-- Credit: @Oceanswave

/-!
Disproof of `mo-260813`: no `m` with `1 ≤ m < 1213` satisfies both `245 * (245 * m % 1213) ≤ 1213`
and `245 * (1188 * m % 1213) ≤ 1213`. Since `27 * 245 + 22 * 1188 = 1213 * 27`, the remainders
`x = 245 * m % 1213 ≤ 4` and `y = 1188 * m % 1213 ≤ 4` satisfy `1213 ∣ 27 * x + 22 * y` while
`27 * x + 22 * y ≤ 196 < 1213`, forcing `x = 0`. Using `245 * 708 = 1213 * 143 + 1`, this yields
`1213 ∣ m`, contradicting `1 ≤ m < 1213`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260813.main) := by
  rintro ⟨m, hm1, hm2, hx, hy⟩
  set x := 245 * m % 1213
  set y := 1188 * m % 1213
  set qx := 245 * m / 1213
  set qy := 1188 * m / 1213
  have h1 : 1213 * qx + x = 245 * m := Nat.div_add_mod (245 * m) 1213
  have h2 : 1213 * qy + y = 1188 * m := Nat.div_add_mod (1188 * m) 1213
  set Q := 27 * qx + 22 * qy
  have hlin : 27 * x + 22 * y + 1213 * Q = 1213 * (27 * m) := by omega
  have hxy : 27 * x + 22 * y < 1213 := by omega
  have hQ : Q = 27 * m := by omega
  have hx0 : x = 0 := by omega
  have hq : 1213 * qx = 245 * m := by omega
  have hbez : 1213 * (708 * qx) = 1213 * (143 * m) + m := by omega
  omega
