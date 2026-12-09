import CurveDivisorBound
import Mathlib.NumberTheory.LSeries.Convolution
namespace PowerfulEuclid.CoefficientGrowth
open Complex Finset LSeries
open scoped LSeries.notation
theorem divisor_convolution (n:ℕ):
    ((fun _:ℕ=>(1:ℂ)) ⍟ (fun _:ℕ=>(1:ℂ))) n=n.divisors.card:=by
  rw [LSeries.convolution_def]
  simpa using (Nat.sum_divisorsAntidiagonal (n:=n) (fun _ _=>(1:ℂ)))

theorem twist_absolute (s:ℂ) (hs:3/2<s.re) (b:ℕ):
    LSeriesSummable (fun n:ℕ=>(jacobiSym (n:ℤ) b:ℂ)*((baseCurve ℚ).LFunction n:ℂ)) s:=by
  let O:=fun _:ℕ=>(1:ℂ)
  let t:=s-(1/2:ℂ)
  have half:t.re=s.re-1/2:=by simp [t,sub_re]
  have one:LSeriesSummable O t:=LSeriesSummable_of_bounded_of_one_lt_re (m:=1) (by simp [O]) (by rw [half];linarith)
  have major:=one.convolution one
  let A:=fun n:ℕ=>(jacobiSym (n:ℤ) b:ℂ)*((baseCurve ℚ).LFunction n:ℂ)
  change Summable (LSeries.term A s)
  apply Summable.of_norm
  apply major.norm.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro n
  rw [LSeries.norm_term_eq,LSeries.norm_term_eq]
  by_cases zero:n=0
  · simp [zero]
  simp only [if_neg zero]
  change ‖A n‖/(n:ℝ)^s.re≤‖(O ⍟ O) n‖/(n:ℝ)^t.re
  rw [show (O ⍟ O) n=(n.divisors.card:ℂ) from divisor_convolution n,Complex.norm_natCast,half]
  have char:‖(jacobiSym (n:ℤ) b:ℂ)‖≤1:=by
    rcases jacobiSym.trichotomy (n:ℤ) b with h|h|h <;> rw [h] <;> norm_num
  have size:‖A n‖≤(n.divisors.card:ℝ)*Real.sqrt n:=by
    dsimp only [A];rw [norm_mul]
    simpa using mul_le_mul char (curve_divisor_bound n) (norm_nonneg _) zero_le_one
  have positive:(0:ℝ)<n:=by exact_mod_cast Nat.pos_of_ne_zero zero
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos positive _) (Real.rpow_pos_of_pos positive _)).mpr
  calc
    _ ≤ ((n.divisors.card:ℝ)*Real.sqrt n)*(n:ℝ)^(s.re-1/2):=mul_le_mul_of_nonneg_right size (Real.rpow_nonneg positive.le _)
    _ = _:=by rw [Real.sqrt_eq_rpow,mul_assoc,←Real.rpow_add positive];congr 2;ring
#print axioms divisor_convolution
#print axioms twist_absolute
end PowerfulEuclid.CoefficientGrowth
