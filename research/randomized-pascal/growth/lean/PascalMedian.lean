import Mathlib

namespace PascalMedian

/-- A weighted absolute-deviation minimum. The first interval is at least
as long as the second, and the zero offset is a weighted median. -/
theorem median (d A B w u v h : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hh : 0 ≤ h) (huv : u ≤ v) (hvw : v ≤ w) (hhw : h ≤ w) :
    u*A+v*B+h*(A-B) ≤ w*|d|+u*|d+A|+v*|d-B|+h*|d+A-B| := by
  have s := add_le_add (mul_le_mul_of_nonneg_left (le_abs_self (d+A)) hu)
    (mul_le_mul_of_nonneg_left (neg_le_abs (d-B)) hv)
  have v₁ := mul_le_mul_of_nonneg_left (le_abs_self (d+A-B)) hh
  have z : 0 ≤ w*|d|+(u-v+h)*d := by
    by_cases hd : 0 ≤ d
    · rw [abs_of_nonneg hd,←add_mul]
      exact mul_nonneg (by linarith) hd
    · rw [abs_of_neg (lt_of_not_ge hd)]
      have := mul_nonneg (show 0 ≤ w-(u-v+h) by linarith) (neg_nonneg.mpr (le_of_not_ge hd))
      linarith
  linarith only [s,v₁,z]

private theorem rational_bound (o A B p q : ℝ) (ho : 0<o) (hb : 0 ≤ B)
    (hab : B ≤ A) (hp : 0<p) (hpq : p ≤ q) :
    q*(p+q)*(A+B)/((p+q)*o+q*A+p*B)  ≤ 
      q*A/(o+A)+q*B/(o+B)+p*(A-B)/(o+A+B) := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hab
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le hpq
  field_simp
  rw [←sub_nonneg]
  ring_nf
  positivity

/-- The normalized contribution of two adjacent Bernoulli children.
The offset o is the expected mass when both chosen coins are tails. -/
theorem pair_bound (o A B d p q : ℝ) (ho : 0<o) (hb : 0 ≤ B) (hab : B ≤ A)
    (hp : 0<p) (hpq : p ≤ q) (hs : p+q=1) :
    p*q*(A+B)/(o+q*A+p*B) ≤ q^2/o*|d| + p*q/(o+A)*|d+A| +
      p*q/(o+B)*|d-B| + p^2/(o+A+B)*|d+A-B| := by
  have ha := hb.trans hab
  have hq := hp.trans_le hpq
  have ww : p*q/(o+B) ≤ q^2/o := by
    apply (div_le_div_iff₀ (by positivity) ho).mpr
    calc p*q*o ≤ q*q*o := by gcongr
         _ ≤ q^2*(o+B) := by rw [pow_two];gcongr;linarith
  have u : p*q/(o+A) ≤ p*q/(o+B) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hh : p^2/(o+A+B) ≤ q^2/o := by
    apply div_le_div₀ (by positivity) (by gcongr) ho (by linarith)
  have m := median d A B (q^2/o) (p*q/(o+A)) (p*q/(o+B)) (p^2/(o+A+B))
    (by positivity) (by positivity) (by positivity) u ww hh
  apply le_trans _ m
  have h := rational_bound o A B p q ho hb hab hp hpq
  rw [hs,mul_one,one_mul] at h
  convert mul_le_mul_of_nonneg_left h hp.le using 1 <;> ring

private theorem exp_taylor (x : ℝ) :
    Real.exp x ≤ 1+x+x^2/2*Real.exp (max 0 x) := by
  by_cases hx : 0=x
  · subst x; simp
  have hu := uniqueDiffOn_uIcc hx
  have hd := (Real.hasDerivAt_exp 0).hasDerivWithinAt.derivWithin
    (hu 0 (Set.left_mem_uIcc))
  obtain ⟨z,hz,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.exp) (n := 1) hx Real.contDiff_exp.contDiffOn
  simp [taylorWithinEval_succ, iteratedDerivWithin_one, hd, iteratedDeriv_eq_iterate,
    Real.iter_deriv_exp, Nat.factorial, smul_eq_mul] at h
  have he : Real.exp z ≤ Real.exp (max 0 x) := Real.exp_le_exp.mpr hz.2.le
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr he)]

/-- A pointwise second-order bound for the conditional Laplace transform. -/
theorem exp_neg_step (s y : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hy : y ≤ 2) :
    Real.exp (-s*y) ≤ 1-s*y + s^2/2*(4+8*Real.exp (-y)) := by
  have h := exp_taylor (-s*y)
  have k : y^2 * Real.exp (max 0 (-s*y)) ≤ 4 + 8*Real.exp (-y) := by
    by_cases hpos : 0 ≤ y
    · rw [max_eq_left (by nlinarith),Real.exp_zero,mul_one]
      nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 2+y by linarith), Real.exp_pos (-y)]
    · have ht : 0 ≤  -y/2 := by linarith
      have h₂ := Real.pow_div_factorial_le_exp _ ht 2
      norm_num [Nat.factorial] at h₂
      have h₃ : Real.exp (-s*y) ≤ Real.exp (-y/2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤  -y by linarith)]
      rw [max_eq_right (by nlinarith)]
      calc y^2 * Real.exp (-s*y) ≤ (8*Real.exp (-y/2))*Real.exp (-y/2) :=
             mul_le_mul (by nlinarith) h₃ (Real.exp_pos _).le (by positivity)
           _ ≤ _ := by rw [mul_assoc,←Real.exp_add];ring_nf; linarith
  nlinarith only [h,mul_nonneg (sq_nonneg s) (sub_nonneg.mpr k)]

#print axioms pair_bound
#print axioms exp_neg_step

end PascalMedian
