import UniformExtremalDenominator
import RunLengthArea
import FibonacciFanBudget
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem all_prefix_height {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (outer:LeftOuter f x ∨ RightOuter f x)
    {n:ℕ} (late:16≤n):2^n≤4*maxDen (bit x) n^2:=by
  rw [maxDen,pair_address (by linarith [win.1]) (by linarith [win.2])]
  exact outer_height_uniform hf win fx outer late

theorem extremal_run_allowance {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (outer:LeftOuter f x ∨ RightOuter f x)
    {n t:ℕ} (late:16≤n+t) {v:Bool} (run:∀ j<t,bit x (n+j)=v):
    2^(n+t)≤4*maxDen (bit x) n^2*(t+1)^2:=by
  have h:=all_prefix_height hf win fx outer late
  have P:=Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (maxDen_run (bit x) n t v run) 2)
  exact (h.trans P).trans_eq (by ring)

private theorem run_forbidden {t:ℕ} (large:9≤t):4*(t+1)^2<2^t:=by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le large
  clear large
  induction s with
  | zero=>decide
  | succ s ih=>
    rw [←Nat.add_assoc,pow_succ 2 (9+s)]
    have z:(9+s+1+1)^2≤2*(9+s+1)^2:=by nlinarith only [Nat.zero_le s,Nat.zero_le (s^2)]
    nlinarith only [z,ih]

theorem low_mass_run_limit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (outer:LeftOuter f x ∨ RightOuter f x)
    {n t:ℕ} (late:16≤n+t) (low:maxDen (bit x) n^2≤2^n)
    {v:Bool} (run:∀ j<t,bit x (n+j)=v):t≤8:=by
  by_contra! bad
  have a:=extremal_run_allowance hf win fx outer late run
  have c:2^(n+t)≤2^n*(4*(t+1)^2):=calc
    _ ≤ 4*maxDen (bit x) n^2*(t+1)^2:=a
    _ ≤ 4*2^n*(t+1)^2:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 low)
    _ = _:=by ring
  rw [pow_add] at c
  exact (not_lt_of_ge (Nat.le_of_mul_le_mul_left c (Nat.two_pow_pos _))) (run_forbidden (by omega))

#print axioms all_prefix_height
#print axioms extremal_run_allowance
#print axioms low_mass_run_limit
end MinkowskiSeparation.MixedGrowth

