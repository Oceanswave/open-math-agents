import CofactorBound40961
import Sixth40961to43009
namespace PowerfulCofactorCharts
theorem lower43009 {b k x y : ℕ} (start : 337≤k) (primes : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 43009≤k ∧ b≤1186310218 := by
  obtain ⟨before,_⟩:=lower40961 start primes cop eq limit
  have more : 43009≤k := by
    by_contra! bad
    exact Sixth.exclude40961to43009 before bad primes cop eq limit
  refine ⟨more,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 1186310219≤b by omega) 3) (Nat.pow_le_pow_left more 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤1186310219^3*43009^2) bound)) limit
end PowerfulCofactorCharts
