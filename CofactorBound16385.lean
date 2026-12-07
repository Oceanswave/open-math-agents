import CofactorBound15105
import Fourth15105to16385
namespace PowerfulCofactorCharts
theorem lower16385 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 16385≤k ∧ b≤2257391423 := by
  obtain ⟨before,_⟩:=lower15105 start primes cop eq limit
  have more : 16385≤k := by
    by_contra! bad
    exact Fourth.exclude15105to16385 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 2257391424≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤2257391424^3*16385^2) bound)) limit
end PowerfulCofactorCharts
