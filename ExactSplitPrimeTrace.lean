import SplitTraceBinomial
import Mathlib.Data.ZMod.ValMinAbs
namespace PowerfulEuclid.CoefficientGrowth

theorem split_trace_centered {p m:ℕ} [Fact p.Prime] (form:p=4*m+1):
    arithmeticTrace p=(((2*m).choose m:ZMod p)).valMinAbs:=by
  apply Eq.symm
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨(split_trace_binomial form).symm,?_⟩
  have hp:p.Prime:=Fact.out
  have mp:0 < m:=by have:=hp.two_le;omega
  by_cases small:p≤16
  · have choices:m=1 ∨ m=2 ∨ m=3:=by omega
    rcases choices with rfl|rfl|rfl <;> subst p
    · change -((5:ℕ):ℤ)<arithmeticTrace 5*2 ∧ arithmeticTrace 5*2≤5
      rw [show arithmeticTrace 5=2 by decide +kernel];decide
    · exact False.elim ((by decide : ¬Nat.Prime 9) hp)
    · change -((13:ℕ):ℤ)<arithmeticTrace 13*2 ∧ arithmeticTrace 13*2≤13
      rw [show arithmeticTrace 13= -6 by decide +kernel];decide
  have large:(16:ℝ)<p:=by exact_mod_cast (show 16<p by omega)
  have positive:0≤Real.sqrt p:=Real.sqrt_nonneg _
  have sq:=Real.sq_sqrt (Nat.cast_nonneg p)
  have rt:4<Real.sqrt p:=by nlinarith
  have lt:4*Real.sqrt p < p:=by nlinarith only [sq,mul_pos (sub_pos.mpr rt) (lt_trans (by norm_num) rt : 0<Real.sqrt p)]
  have B:=arithmetic_hasse p hp (by omega)
  rw [Complex.norm_intCast] at B
  obtain ⟨l,u⟩:=abs_le.mp B
  constructor
  · exact_mod_cast (show -(p:ℝ)<(arithmeticTrace p:ℝ)*2 by linarith)
  · exact_mod_cast (show (arithmeticTrace p:ℝ)*2 ≤ (p:ℝ) by linarith)

theorem curve_split_centered {p m:ℕ} (hp:p.Prime) (form:p=4*m+1):
    (baseCurve ℚ).LFunction p=(((2*m).choose m:ZMod p)).valMinAbs:=by
  letI : Fact p.Prime:=⟨hp⟩
  have odd:p≠2:=by omega
  have eq:=powers_arithmetic p hp 1
  simp [tracePower,odd] at eq
  exact eq.trans (split_trace_centered form)
#print axioms split_trace_centered
#print axioms curve_split_centered
end PowerfulEuclid.CoefficientGrowth
