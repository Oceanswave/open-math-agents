import CofactorBound34817
import Sixth34817to36865
namespace PowerfulCofactorCharts
theorem lower36865 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 36865≤k ∧ b≤1314705083 := by
  obtain ⟨before,_⟩:=lower34817 start primes cop eq limit
  have more : 36865≤k := by
    by_contra! bad
    exact Sixth.exclude34817to36865 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 1314705084≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤1314705084^3*36865^2) bound)) limit
end PowerfulCofactorCharts
