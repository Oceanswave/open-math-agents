import FusedBound55297
import FusedRange55297to57345
namespace PowerfulCofactorCharts
theorem fusedLower57345 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 57345≤k ∧ b≤979281303 := by
  obtain ⟨before,_⟩:=fusedLower55297 start primes cop eq limit
  have more : 57345≤k := by
    by_contra! bad
    exact Fused.joined55297to57345 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 979281304≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤979281304^3*57345^2) bound)) limit
end PowerfulCofactorCharts
