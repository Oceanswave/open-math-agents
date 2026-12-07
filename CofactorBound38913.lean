import CofactorBound36865
import Sixth36865to38913
namespace PowerfulCofactorCharts
theorem lower38913 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 38913≤k ∧ b≤1268161871 := by
  obtain ⟨before,_⟩:=lower36865 start primes cop eq limit
  have more : 38913≤k := by
    by_contra! bad
    exact Sixth.exclude36865to38913 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 1268161872≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤1268161872^3*38913^2) bound)) limit
end PowerfulCofactorCharts
