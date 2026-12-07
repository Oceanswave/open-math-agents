import CofactorBound26625
import Fifth26625to28673
namespace PowerfulCofactorCharts
theorem lower28673 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 28673≤k ∧ b≤1554494099 := by
  obtain ⟨before,_⟩:=lower26625 start primes cop eq limit
  have more : 28673≤k := by
    by_contra! bad
    exact Fifth.exclude26625to28673 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 1554494100≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤1554494100^3*28673^2) bound)) limit
end PowerfulCofactorCharts
