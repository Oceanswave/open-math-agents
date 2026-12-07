import FusedBound53249
import FusedRange53249to55297
namespace PowerfulCofactorCharts
theorem fusedLower55297 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 55297≤k ∧ b≤1003313804 := by
  obtain ⟨before,_⟩:=fusedLower53249 start primes cop eq limit
  have more : 55297≤k := by
    by_contra! bad
    exact Fused.joined53249to55297 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 1003313805≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤1003313805^3*55297^2) bound)) limit
end PowerfulCofactorCharts
