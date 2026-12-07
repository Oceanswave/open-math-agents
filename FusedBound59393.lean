import FusedBound57345
import FusedRange57345to59393
namespace PowerfulCofactorCharts
theorem fusedLower59393 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 59393≤k ∧ b≤956638069 := by
  obtain ⟨before,_⟩:=fusedLower57345 start primes cop eq limit
  have more : 59393≤k := by
    by_contra! bad
    exact Fused.joined57345to59393 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 956638070≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤956638070^3*59393^2) bound)) limit
end PowerfulCofactorCharts
