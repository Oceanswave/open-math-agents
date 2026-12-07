import RegisterDenominatorBalance
namespace MinkowskiSeparation.Bisection
theorem guaranteed_thin (n k:ℕ)
    (large:(2:ℤ)^(17+n+k) < (registers n).1*(registers n).2.1):
    (2:ℤ)^k*margin (registers n) < min (registers n).1 (registers n).2.1:=by
  let s:=registers n
  obtain ⟨bp,dp⟩:=den_positive n
  have low:s.1*margin s+s.2.1*margin s ≤ (2:ℤ)^(17+n):=by
    rw [←weights_exact n]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) bp.le)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) dp.le)
  have grow:=(mul_le_mul_of_nonneg_left low (pow_nonneg (by norm_num : (0:ℤ) ≤ 2) k))
  change (2:ℤ)^(17+n+k) < s.1*s.2.1 at large
  rw [pow_add] at large
  change (2:ℤ)^k*margin s < min s.1 s.2.1
  have positive:0 < s.1+s.2.1:=add_pos bp dp
  apply lt_min
  · apply lt_of_mul_lt_mul_right (a:=s.1+s.2.1) _ positive.le
    nlinarith only [grow,large,sq_nonneg s.1]
  · apply lt_of_mul_lt_mul_right (a:=s.1+s.2.1) _ positive.le
    nlinarith only [grow,large,sq_nonneg s.2.1]
#print axioms guaranteed_thin
end MinkowskiSeparation.Bisection

