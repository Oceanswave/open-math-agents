import CofactorBound30721
import Fifth30721to32769
namespace PowerfulCofactorCharts
theorem lower32769 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 32769≤k ∧ b≤1422096416 := by
  obtain ⟨before,_⟩:=lower30721 start primes cop eq limit
  have more : 32769≤k := by
    by_contra! bad
    exact Fifth.exclude30721to32769 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 1422096417≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤1422096417^3*32769^2) bound)) limit
end PowerfulCofactorCharts
