import CofactorBound8193
import Fourth8193to9377
namespace PowerfulCofactorCharts
theorem lower9377 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 9377≤k ∧ b≤3274878739 := by
  obtain ⟨before,_⟩:=lower8193 start primes cop eq limit
  have more : 9377≤k := by
    by_contra! bad
    exact Fourth.exclude8193to9377 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 3274878740≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤3274878740^3*9377^2) bound)) limit
end PowerfulCofactorCharts
