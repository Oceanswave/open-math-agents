import QuarticShellRecurrence
import Mathlib.RingTheory.PowerSeries.Basic
namespace PowerfulEuclid.EqualityCase
open PowerSeries
open scoped PowerSeries

noncomputable def quarticSeries (p:ℕ):PowerSeries ℤ:=PowerSeries.mk (exactCountZ p)
noncomputable def primitiveSeries (p:ℕ):PowerSeries ℤ:=
  quarticSeries p-(C ((p:ℤ)^6)*quarticSeries p)*X^4

theorem primitive_coeff_high {p:ℕ} (hp:p.Prime) (e:ℕ):
    coeff (e+4) (primitiveSeries p)=(nonsingularRoots p:ℤ)*(p:ℤ)^(e+4)*((p:ℤ)-1)^2:=by
  simp only [primitiveSeries,map_sub,coeff_mul_X_pow,coeff_C_mul,quarticSeries,coeff_mk,shell_step hp]
  ring

theorem primitive_coeff_low (p e:ℕ) (h:e<4):coeff e (primitiveSeries p)=exactCountZ p e:=by
  simp only [primitiveSeries,map_sub,coeff_mul_X_pow',if_neg (by omega : ¬4≤e),sub_zero,quarticSeries,coeff_mk]

theorem odd_coeff_pos {p:ℕ} (hp:p.Prime) (odd:p≠2) (e:ℕ):
    coeff (e+1) (primitiveSeries p)=(nonsingularRoots p:ℤ)*(p:ℤ)^(e+1)*((p:ℤ)-1)^2:=by
  by_cases h:e<3
  · exact (primitive_coeff_low p (e+1) (by omega)).trans ((odd_shell_initial hp odd).2 e h)
  · simpa only [show e-3+4=e+1 by omega] using primitive_coeff_high hp (e-3)

theorem linear_coeff (a b:ℤ) (n:ℕ):coeff n (C a+C b*X)=(if n=0 then a else 0)+(if n=1 then b else 0):=by
  have k:=PowerSeries.coeff_C_mul_X_pow b 1 n
  simp only [pow_one] at k
  rw [map_add,coeff_C,k]

theorem odd_quartic_series {p:ℕ} (hp:p.Prime) (odd:p≠2):
    quarticSeries p*(1-C ((p:ℤ)^6)*X^4)*(1-C (p:ℤ)*X)=
      C (exactCountZ p 0)+C ((nonsingularRoots p:ℤ)*(p:ℤ)*((p:ℤ)-1)^2-(p:ℤ)*exactCountZ p 0)*X:=by
  have reduce:quarticSeries p*(1-C ((p:ℤ)^6)*X^4)=primitiveSeries p:=by unfold primitiveSeries;ring
  rw [reduce,mul_sub,mul_one,show primitiveSeries p*(C (p:ℤ)*X)=C (p:ℤ)*primitiveSeries p*X^1 by ring]
  ext n
  rw [linear_coeff]
  cases n with
  | zero=>
    simp only [map_sub,map_add,coeff_mul_X_pow' _ 1 0,if_neg (by decide : ¬1≤0),sub_zero,
      primitive_coeff_low p 0 (by decide)]
    simp
  | succ n=>
    rw [map_sub,coeff_mul_X_pow,coeff_C_mul,odd_coeff_pos hp odd]
    cases n with
    | zero=>
      rw [primitive_coeff_low p 0 (by decide)]
      simp
    | succ n=>
      rw [odd_coeff_pos hp odd]
      simp only [Nat.succ_ne_zero, Nat.succ.injEq, Nat.add_eq_zero, Nat.reduceEqDiff, if_false, zero_add, pow_succ]
      ring

theorem two_quartic_series:
    quarticSeries 2*(1-C (64:ℤ)*X^4)=C (2:ℤ)+C (4:ℤ)*X:=by
  have reduce:quarticSeries 2*(1-C (64:ℤ)*X^4)=primitiveSeries 2:=by unfold primitiveSeries;norm_num;ring
  rw [reduce]
  ext n
  rw [linear_coeff]
  by_cases h:n<4
  · rw [primitive_coeff_low 2 n h]
    obtain ⟨a,b,c,d⟩:=two_shell_initial
    interval_cases n <;> simp [a,b,c,d]
  · have Z:=primitive_coeff_high (by decide : (2:ℕ).Prime) (n-4)
    rw [show n-4+4=n by omega] at Z
    have ne:n≠0:=by omega
    have ne':n≠1:=by omega
    simpa [nonsingularRoots,coeff_C,coeff_X,ne,ne'] using Z

#print axioms odd_quartic_series
#print axioms two_quartic_series
end PowerfulEuclid.EqualityCase

