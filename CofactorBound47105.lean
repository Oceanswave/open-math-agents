import CofactorBound45057
import Sixth45057to47105
namespace PowerfulCofactorCharts
theorem lower47105 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 47105≤k ∧ b≤1116502832 := by
  obtain ⟨before,_⟩:=lower45057 start primes cop eq limit
  have more : 47105≤k := by
    by_contra! bad
    exact Sixth.exclude45057to47105 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 1116502833≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤1116502833^3*47105^2) bound)) limit
end PowerfulCofactorCharts
