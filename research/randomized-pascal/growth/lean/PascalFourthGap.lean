import PascalFourthMoment

namespace PascalFourthMoment

/-- The conjugate product is a nonzero integer on every occupied pair. -/
theorem critical_integer_gap {a b : ℕ} (h : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ (2*update critical a b-((a:ℝ)^4+(b:ℝ)^4)) *
      (((a:ℝ)^2+(b:ℝ)^2)+Real.sqrt 10*a*b)^2 := by
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  let u := (a:ℝ)^2 + (b:ℝ)^2
  let v := Real.sqrt 10*a*b
  have defect : 2*update critical a b-((a:ℝ)^4+(b:ℝ)^4)=(u-v)^2 := by
    rw [update,abs_pow_four]
    unfold u v critical
    linear_combination -(a:ℝ)^2*(b:ℝ)^2*rt
  have strict := critical_pair h
  have huv : 0 < u+v := by
    rcases h with ha|hb
    · have : (0:ℝ)<a := by exact_mod_cast Nat.pos_of_ne_zero ha
      dsimp [u,v]
      positivity
    · have : (0:ℝ)<b := by exact_mod_cast Nat.pos_of_ne_zero hb
      dsimp [u,v]
      positivity
  let z : ℤ := ((a:ℤ)^2+(b:ℤ)^2)^2 - 10*(a:ℤ)^2*(b:ℤ)^2
  have conjugate : (u-v)*(u+v)=(z:ℝ) := by
    dsimp [u,v,z]
    push_cast
    linear_combination -(a:ℝ)^2*(b:ℝ)^2*rt
  have nz : z ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero] at conjugate
    rcases mul_eq_zero.mp conjugate with e|e
    · rw [e,zero_pow (by decide : 2≠0)] at defect
      linarith
    · exact huv.ne' e
  have hz : (1:ℤ) ≤ z^2 := by
    have := sq_pos_of_ne_zero nz
    omega
  rw [defect,← mul_pow,conjugate]
  exact_mod_cast hz

/-- Reciprocal lower bound on the fourth-moment gain, with a rational constant. -/
theorem critical_gap_mass {a b : ℕ} (h : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ (2*update critical a b-((a:ℝ)^4+(b:ℝ)^4)) *
      (14*((a:ℝ)^4+(b:ℝ)^4)) := by
  let u := (a:ℝ)^2+(b:ℝ)^2
  let v := Real.sqrt 10*a*b
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  have bound : Real.sqrt 10 ≤ 16/5 := by nlinarith [Real.sqrt_nonneg 10]
  have first : u+v ≤ (13/5)*u := by
    dsimp [u,v]
    nlinarith [mul_nonneg (sub_nonneg.mpr bound) (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)),
      sq_nonneg ((a:ℝ)-b)]
  have second := pow_le_pow_left₀ (by dsimp [u,v]; positivity : 0 ≤ u+v) first 2
  have fourth : (u+v)^2 ≤ 14*((a:ℝ)^4+(b:ℝ)^4) := by
    dsimp [u] at second ⊢
    nlinarith only [second,sq_nonneg ((a:ℝ)^2-(b:ℝ)^2),sq_nonneg ((a:ℝ)^2),sq_nonneg ((b:ℝ)^2)]
  exact (critical_integer_gap h).trans
    (mul_le_mul_of_nonneg_left fourth (sub_nonneg.mpr (critical_pair h).le))

#print axioms critical_integer_gap
#print axioms critical_gap_mass
end PascalFourthMoment
