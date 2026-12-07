import CofactorBound47105
import FusedRange47105to49153
namespace PowerfulCofactorCharts
theorem fusedLower49153 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 49153≤k ∧ b≤1085270041 := by
  obtain ⟨before,_⟩:=lower47105 start primes cop eq limit
  have more : 49153≤k := by
    by_contra! bad
    exact Fused.joined47105to49153 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 1085270042≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤1085270042^3*49153^2) bound)) limit
end PowerfulCofactorCharts
