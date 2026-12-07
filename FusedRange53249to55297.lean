import FusedCofactorBlock53249
import FusedCofactorBlock53505
import FusedCofactorBlock53761
import FusedCofactorBlock54017
import FusedCofactorBlock54273
import FusedCofactorBlock54529
import FusedCofactorBlock54785
import FusedCofactorBlock55041
namespace PowerfulCofactorCharts.Fused
theorem joined53249to55297 {b k x y:ℕ} (lo:53249≤k) (hi:k<55297) (primes:∀ q∈k.primeFactors,q%8=1) (cop:x.Coprime y) (eq:x^4+y^4=b^3*k^2) (limit:b^3*k^2<3088257489493360278725196965477359217) : False:=by
  by_cases small53249:k<53505
  · exact exclude53249to53505 (by omega) (by omega) primes cop eq limit
  by_cases small53505:k<53761
  · exact exclude53505to53761 (by omega) (by omega) primes cop eq limit
  by_cases small53761:k<54017
  · exact exclude53761to54017 (by omega) (by omega) primes cop eq limit
  by_cases small54017:k<54273
  · exact exclude54017to54273 (by omega) (by omega) primes cop eq limit
  by_cases small54273:k<54529
  · exact exclude54273to54529 (by omega) (by omega) primes cop eq limit
  by_cases small54529:k<54785
  · exact exclude54529to54785 (by omega) (by omega) primes cop eq limit
  by_cases small54785:k<55041
  · exact exclude54785to55041 (by omega) (by omega) primes cop eq limit
  exact exclude55041to55297 (by omega) (by omega) primes cop eq limit
end PowerfulCofactorCharts.Fused
