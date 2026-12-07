import FusedBound51201
import FusedRange51201to53249
namespace PowerfulCofactorCharts
theorem fusedLower53249 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 53249≤k ∧ b≤1028877169 := by
  obtain ⟨before,_⟩:=fusedLower51201 start primes cop eq limit
  have more : 53249≤k := by
    by_contra! bad
    exact Fused.joined51201to53249 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 1028877170≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤1028877170^3*53249^2) bound)) limit
end PowerfulCofactorCharts
