import FusedBound49153
import FusedRange49153to51201
namespace PowerfulCofactorCharts
theorem fusedLower51201 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 51201≤k ∧ b≤1056133631 := by
  obtain ⟨before,_⟩:=fusedLower49153 start primes cop eq limit
  have more : 51201≤k := by
    by_contra! bad
    exact Fused.joined49153to51201 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 1056133632≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤1056133632^3*51201^2) bound)) limit
end PowerfulCofactorCharts
