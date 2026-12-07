import CofactorBound18433
import Fifth18433to20481
namespace PowerfulCofactorCharts
theorem lower20481 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 20481≤k ∧ b≤1945376786 := by
  obtain ⟨before,_⟩:=lower18433 start primes cop eq limit
  have more : 20481≤k := by
    by_contra! bad
    exact Fifth.exclude18433to20481 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 1945376787≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤1945376787^3*20481^2) bound)) limit
end PowerfulCofactorCharts
