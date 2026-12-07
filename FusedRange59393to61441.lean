import FusedCofactorBlock59393
import FusedCofactorBlock59649
import FusedCofactorBlock59905
import FusedCofactorBlock60161
import FusedCofactorBlock60417
import FusedCofactorBlock60673
import FusedCofactorBlock60929
import FusedCofactorBlock61185
namespace PowerfulCofactorCharts.Fused
theorem joined59393to61441 {b k x y:ℕ} (lo:59393≤k) (hi:k<61441) (primes:∀ q∈k.primeFactors,q%8=1) (cop:x.Coprime y) (eq:x^4+y^4=b^3*k^2) (limit:b^3*k^2<3088257489493360278725196965477359217) : False:=by
  by_cases small59393:k<59649
  · exact exclude59393to59649 (by omega) (by omega) primes cop eq limit
  by_cases small59649:k<59905
  · exact exclude59649to59905 (by omega) (by omega) primes cop eq limit
  by_cases small59905:k<60161
  · exact exclude59905to60161 (by omega) (by omega) primes cop eq limit
  by_cases small60161:k<60417
  · exact exclude60161to60417 (by omega) (by omega) primes cop eq limit
  by_cases small60417:k<60673
  · exact exclude60417to60673 (by omega) (by omega) primes cop eq limit
  by_cases small60673:k<60929
  · exact exclude60673to60929 (by omega) (by omega) primes cop eq limit
  by_cases small60929:k<61185
  · exact exclude60929to61185 (by omega) (by omega) primes cop eq limit
  exact exclude61185to61441 (by omega) (by omega) primes cop eq limit
end PowerfulCofactorCharts.Fused
