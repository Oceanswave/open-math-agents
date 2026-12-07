import CofactorBound38913
import Sixth38913to40961
namespace PowerfulCofactorCharts
theorem lower40961 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 40961≤k ∧ b≤1225530527 := by
  obtain ⟨before,_⟩:=lower38913 start primes cop eq limit
  have more : 40961≤k := by
    by_contra! bad
    exact Sixth.exclude38913to40961 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 1225530528≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤1225530528^3*40961^2) bound)) limit
end PowerfulCofactorCharts
