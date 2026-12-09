import OMAReductions.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R5
import Mathlib
/-! Prove the explicit logarithmic upper bound for every positive integer denominator. Credit: @Oceanswave. -/
namespace GoldenCollision
open Real Set
private theorem exists_fib_depth (q:ℕ):∃d:ℕ,q≤Nat.fib (d+2):=
  ⟨q+5,(show q≤q+5+2 by omega).trans (Nat.le_fib_self (by omega))⟩

def firstFibDepth (q:ℕ):ℕ:=Nat.find (exists_fib_depth q)
def massBits (q:ℕ):ℕ:=2*(Nat.log 2 q+1)-firstFibDepth q
def ageFromBits (L:ℕ):ℕ:=L+2*(Nat.log 2 (L+4)+1)+4
def fibonacciAge (q:ℕ):ℕ:=ageFromBits (massBits q)

private theorem fib_le_golden (N:ℕ):(Nat.fib (N+2):ℝ) ≤ Real.goldenRatio^(N+1):=by
  have id:=Real.goldenRatio_mul_fib_succ_add_fib (N+1)
  apply le_of_mul_le_mul_left (a:=Real.goldenRatio) _ Real.goldenRatio_pos
  have h:(0:ℝ) ≤ Nat.fib (N+1):=Nat.cast_nonneg _
  rw [pow_succ, mul_comm (Real.goldenRatio^(N+1))] at id
  linarith only [id,h]

noncomputable def goldenCoefficient:ℝ:=2/log 2-1/log goldenRatio

theorem golden_coefficient_pos:0<goldenCoefficient:=by
  have L:0<log (2:ℝ):=log_pos (by norm_num)
  have H:0<log goldenRatio:=log_pos one_lt_goldenRatio
  have lt:(2:ℝ)<goldenRatio^2:=by rw [goldenRatio_sq];linarith only [one_lt_goldenRatio]
  have E:=log_lt_log (by norm_num : (0:ℝ)<2) lt
  rw [log_pow] at E
  norm_num only [Nat.cast_ofNat] at E
  unfold goldenCoefficient
  apply sub_pos.mpr
  exact (div_lt_div_iff₀ H L).mpr (by linarith only [E])

private theorem real_log_bits (q:ℕ) (qp:0<q): (Nat.log 2 q:ℝ)≤log q/log 2:=by
  have lo:((2:ℝ)^Nat.log 2 q)≤q:=by exact_mod_cast Nat.pow_log_le_self 2 qp.ne'
  have E:=log_le_log (by positivity : 0<(2:ℝ)^Nat.log 2 q) lo
  rw [log_pow] at E
  norm_num only [Nat.cast_ofNat] at E
  exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr E

theorem golden_mass_bits (q:ℕ) (qp:0<q):
    (massBits q:ℝ) ≤ goldenCoefficient*log q+3:=by
  let D:=firstFibDepth q
  have H:q≤Nat.fib (D+2):=by exact Nat.find_spec (p:=fun d:ℕ=>q≤Nat.fib (d+2)) (exists_fib_depth q)
  have F:(q:ℝ)≤goldenRatio^(D+1):=(Nat.cast_le.mpr H).trans (fib_le_golden D)
  have lo:=log_le_log (by exact_mod_cast qp : (0:ℝ)<q) F
  rw [log_pow,Nat.cast_add,Nat.cast_one] at lo
  have depth:log q/log goldenRatio≤(D:ℝ)+1:=
    (div_le_iff₀ (log_pos one_lt_goldenRatio)).mpr lo
  have ell:=real_log_bits q qp
  by_cases small:D≤2*(Nat.log 2 q+1)
  · unfold massBits
    rw [Nat.cast_sub small]
    push_cast
    dsimp only [goldenCoefficient]
    dsimp only [D] at depth
    calc
      _ ≤ 2*(log q/log 2+1)-(log q/log goldenRatio-1) := by linarith only [ell,depth]
      _ = _ := by ring
  · have z:massBits q=0:=Nat.sub_eq_zero_of_le (le_of_not_ge small)
    rw [z,Nat.cast_zero]
    have g:=mul_nonneg golden_coefficient_pos.le (log_nonneg (show (1:ℝ)≤q by exact_mod_cast (show 1≤q by omega)))
    linarith

noncomputable def extremalCost (q:ℕ):ℝ:=
  goldenCoefficient*log q+2*(log (goldenCoefficient*log q+7)/log 2)+13

theorem golden_age_cost (q:ℕ) (qp:0<q): (fibonacciAge q:ℝ)+4≤extremalCost q:=by
  let m:=massBits q
  have M:(m:ℝ)≤goldenCoefficient*log q+3:=golden_mass_bits q qp
  have L:=real_log_bits (m+4) (by omega)
  rw [Nat.cast_add,Nat.cast_ofNat] at L
  have upper:=log_le_log (by positivity : 0<(m:ℝ)+4) (by linarith only [M] : (m:ℝ)+4≤goldenCoefficient*log q+7)
  have b:=div_le_div_of_nonneg_right upper (log_pos (by norm_num : (1:ℝ)<2)).le
  unfold extremalCost fibonacciAge ageFromBits
  change ((m+2*(Nat.log 2 (m+4)+1)+4:ℕ):ℝ)+4≤_
  push_cast
  linarith only [M,L,b]

end GoldenCollision
theorem OMA.solution:OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R5.H2:=fun q pos=>GoldenCollision.golden_age_cost q pos
