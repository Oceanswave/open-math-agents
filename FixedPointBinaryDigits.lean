import NontrivialFixedIrrational
import TwoMillionPrefix
namespace MinkowskiMidpoints.Batch.Cached
open MinkowskiMidpoints.IndexRecovery MinkowskiLocalSlopes.Mesh.Orbit OMA.S_oeis_a048820 Set

/-- The binary prefix is the integer obtained by scaling and taking the floor. -/
theorem fixed_prefix_from_cell {n j : ℕ} {r : Residual} (single : rowsR n=[r]) (valid_ : valid n j r=true)
    {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Ioo (0:ℝ) (1/2))
    (fx : f x=x) : ⌊(2:ℝ)^(n+5)*x⌋₊ = 13*2^n+j := by
  let J:=13*2^n+j
  obtain ⟨lo,hi⟩:=fixed_cell single valid_ hf hx fx
  apply (Nat.floor_eq_iff (mul_nonneg (by positivity) hx.1.le)).mpr
  refine ⟨lo,lt_of_le_of_ne hi ?_⟩
  intro eq
  apply no_left_dyadic hf hx fx (n+5) (J+1)
  apply (eq_div_iff (by positivity : (2:ℝ)^(n+5)≠0)).mpr
  simpa only [J,Nat.cast_add,Nat.cast_one,mul_comm x] using eq

theorem lower_half_binary_digits {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) (1/2)) (fx : f x=x) :
    ⌊(2:ℝ)^2000005*x⌋₊ = 13*2^2000000+indexTwoMillion :=
  fixed_prefix_from_cell row2000000 certified_index hf hx fx

#print axioms lower_half_binary_digits
end MinkowskiMidpoints.Batch.Cached
