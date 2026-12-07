import CofactorBound13953
import Fourth13953to15105
namespace PowerfulCofactorCharts
theorem lower15105 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 15105≤k ∧ b≤2383182757 := by
  obtain ⟨before,_⟩:=lower13953 start primes cop eq limit
  have more : 15105≤k := by
    by_contra! bad
    exact Fourth.exclude13953to15105 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 2383182758≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤2383182758^3*15105^2) bound)) limit
end PowerfulCofactorCharts
