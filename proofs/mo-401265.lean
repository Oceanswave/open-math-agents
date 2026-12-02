import OMAStatements.S_mo_401265
import Mathlib

-- Credit: @Oceanswave

/-!
# Non-extendability of the Hasse derivative to `k⸨X⸩(X^{1/p})` (MO 401265)

Over a field `k` of characteristic `p`, adjoining a `p`-th root `a` of `x = HahnSeries.single 1 1`
in `AlgebraicClosure k⸨X⸩` gives an extension `L = k⸨X⸩(a)` of characteristic `p`. Any derivation
`D : Derivation ℤ L L` satisfies `D (a ^ p) = p • (a ^ (p - 1) • D a) = 0`, whereas
`LaurentSeries.hasseDeriv k 1 x = 1`.
-/

open scoped LaurentSeries

theorem OMA.solution : type_of% @OMA.S_mo_401265.main := by
  intro k _ _ p hp _
  dsimp only
  let K := k⸨X⸩
  let x : K := HahnSeries.single 1 1
  let c : AlgebraicClosure K := algebraMap K (AlgebraicClosure K) x
  let f : Polynomial (AlgebraicClosure K) := Polynomial.X ^ p - Polynomial.C c
  have hpos : (0 : WithBot ℕ) < (p : WithBot ℕ) := WithBot.coe_lt_coe.mpr hp.out.pos
  have hf_deg : f.degree ≠ 0 := by
    have hlt : (Polynomial.C c).degree <
        (Polynomial.X ^ p : Polynomial (AlgebraicClosure K)).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le hpos
    rw [show f = Polynomial.X ^ p - Polynomial.C c from rfl,
      Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    exact ne_of_gt hpos
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f hf_deg
  have ha_pow : a ^ p = c := by
    rw [Polynomial.IsRoot.def, show f = Polynomial.X ^ p - Polynomial.C c from rfl,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at ha
    exact ha
  refine ⟨a, ha_pow, ?_⟩
  rintro ⟨D, hD⟩
  let L := IntermediateField.adjoin K ({a} : Set (AlgebraicClosure K))
  let a' : L := ⟨a, IntermediateField.subset_adjoin K {a} (Set.mem_singleton a)⟩
  have ha'_pow : a' ^ p = algebraMap K L x := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow, IntermediateField.coe_algebraMap_apply]
    exact ha_pow
  have hpK : (p : K) = 0 := by
    rw [← HahnSeries.single_zero_natCast (Γ := ℤ) (R := k) p, CharP.cast_eq_zero k p,
      HahnSeries.single_eq_zero]
  have hpL : (p : L) = 0 := by
    rw [← map_natCast (algebraMap K L), hpK, map_zero]
  have h1 : D (a' ^ p) = 0 := by
    rw [D.leibniz_pow a' p, nsmul_eq_mul, hpL, zero_mul]
  have hx_deriv : LaurentSeries.hasseDeriv k 1 x = 1 := by
    change LaurentSeries.hasseDeriv k 1 (HahnSeries.single (1 : ℤ) (1 : k)) = 1
    rw [LaurentSeries.hasseDeriv_single, Ring.choose_one_right, one_zsmul]
    simp only [Nat.cast_one, sub_self, HahnSeries.single_zero_one]
  have h2 : D (a' ^ p) = 1 := by
    rw [ha'_pow, hD x, hx_deriv, map_one]
  exact zero_ne_one (h1.symm.trans h2)
