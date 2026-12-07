import CofactorBound22529
import Fifth22529to24577
namespace PowerfulCofactorCharts
theorem lower24577 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 24577≤k ∧ b≤1722735440 := by
  obtain ⟨before,_⟩:=lower22529 start primes cop eq limit
  have more : 24577≤k := by
    by_contra! bad
    exact Fifth.exclude22529to24577 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 1722735441≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤1722735441^3*24577^2) bound)) limit
end PowerfulCofactorCharts
