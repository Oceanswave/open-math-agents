import FusedBound61441
import FusedRange61441to63489
namespace PowerfulCofactorCharts
theorem fusedLower63489 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 63489≤k ∧ b≤915037396 := by
  obtain ⟨before,_⟩:=fusedLower61441 start primes cop eq limit
  have more : 63489≤k := by
    by_contra! bad
    exact Fused.joined61441to63489 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 915037397≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤915037397^3*63489^2) bound)) limit
end PowerfulCofactorCharts
