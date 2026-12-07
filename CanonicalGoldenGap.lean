import AllDyadicGaps
import Mathlib.NumberTheory.Real.GoldenRatio
import ArithmeticOrbitRate
open private MinkowskiLocalSlopes.Mesh.Orbit.fib_rate from ArithmeticOrbitRate
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820
def dyadicFactor (N:ℕ):ℕ:=17+2*N+Nat.log 2 (N+1)
private theorem fib_le_golden (N:ℕ):(Nat.fib (N+2):ℝ) ≤ Real.goldenRatio^(N+1):=by
  have id:=Real.goldenRatio_mul_fib_succ_add_fib (N+1)
  apply le_of_mul_le_mul_left (a:=Real.goldenRatio) _ Real.goldenRatio_pos
  have h:(0:ℝ) ≤ Nat.fib (N+1):=Nat.cast_nonneg _
  rw [pow_succ, mul_comm (Real.goldenRatio^(N+1))] at id
  linarith only [id,h]

theorem golden_dyadic_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fx:f x=x)
    (hx:∀ n,x∈bracket n) {N:ℕ} (large:16 ≤ N) (k:ℕ):
    1/((dyadicFactor N:ℝ)*Real.goldenRatio^(2*(N+1))) ≤ |x-(k:ℝ)/2^N|:=by
  apply le_trans _ (all_dyadic_gap hf fx hx large k)
  have p:0 < dyadicFactor N:=by dsimp [dyadicFactor];omega
  have fp:0 < Nat.fib (N+2):=Nat.fib_pos.mpr (by omega)
  have pos:0 < dyadicCost N:=Nat.mul_pos p (Nat.pow_pos fp)
  apply one_div_le_one_div_of_le (by exact_mod_cast pos)
  change ((dyadicFactor N*(Nat.fib (N+2))^2:ℕ):ℝ) ≤ _
  push_cast
  rw [Nat.mul_comm 2 (N+1),pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (fib_le_golden N) 2) (Nat.cast_nonneg _)

theorem finite_dyadic_run {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fx:f x=x)
    (hx:∀ n,x∈bracket n) {N k t:ℕ} (large:16 ≤ N)
    (near:|x-(k:ℝ)/2^N| ≤ 1/2^(N+t)):
    5*t < 2*N+5*(Nat.log 2 (dyadicFactor N)+1)+3:=by
  have pos:0 < dyadicCost N:=by
    have fp:0 < Nat.fib (N+2):=Nat.fib_pos.mpr (by omega)
    unfold dyadicCost;positivity
  have bound:1/(dyadicCost N:ℝ) ≤ 1/2^(N+t):=(all_dyadic_gap hf fx hx large k).trans near
  have b:(2:ℝ)^(N+t) ≤ dyadicCost N:=(one_div_le_one_div (by exact_mod_cast pos) (by positivity)).mp bound
  have h:2^(N+t) ≤ dyadicCost N:=by exact_mod_cast b
  have hi:=Nat.pow_le_pow_left h 5
  change (2^(N+t))^5 ≤ (dyadicFactor N*(Nat.fib (N+2))^2)^5 at hi
  rw [mul_pow,←pow_mul,←pow_mul] at hi
  have c:=Nat.lt_pow_succ_log_self (by decide : 1 < 2) (dyadicFactor N)
  have scaled:=Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left c (by decide : 5≠0)) (Nat.two_pow_pos (7*N+3))
  have res:2^((N+t)*5) < 2^((Nat.log 2 (dyadicFactor N)+1)*5+(7*N+3)):=by
    rw [pow_add,pow_mul (2:ℕ) (Nat.log 2 (dyadicFactor N)+1) 5]
    apply lt_of_le_of_lt hi
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (MinkowskiLocalSlopes.Mesh.Orbit.fib_rate N)) scaled
  have ex:= (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp res
  omega

#print axioms golden_dyadic_gap
#print axioms finite_dyadic_run
end MinkowskiSeparation.Bisection

