import FusedBound63489
import FusedRange63489to65537
namespace PowerfulCofactorCharts
theorem fusedLower65537 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 65537≤k ∧ b≤895873718 := by
  obtain ⟨before,_⟩:=fusedLower63489 start primes cop eq limit
  have more : 65537≤k := by
    by_contra! bad
    exact Fused.joined63489to65537 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 895873719≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤895873719^3*65537^2) bound)) limit
end PowerfulCofactorCharts
