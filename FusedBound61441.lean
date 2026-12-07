import FusedBound59393
import FusedRange59393to61441
namespace PowerfulCofactorCharts
theorem fusedLower61441 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 61441≤k ∧ b≤935259907 := by
  obtain ⟨before,_⟩:=fusedLower59393 start primes cop eq limit
  have more : 61441≤k := by
    by_contra! bad
    exact Fused.joined59393to61441 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 935259908≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤935259908^3*61441^2) bound)) limit
end PowerfulCofactorCharts
