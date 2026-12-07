import FusedCofactorBlock63489
import FusedCofactorBlock63745
import FusedCofactorBlock64001
import FusedCofactorBlock64257
import FusedCofactorBlock64513
import FusedCofactorBlock64769
import FusedCofactorBlock65025
import FusedCofactorBlock65281
namespace PowerfulCofactorCharts.Fused
theorem joined63489to65537 {b k x y:ℕ} (lo:63489≤k) (hi:k<65537) (primes:∀ q∈k.primeFactors,q%8=1) (cop:x.Coprime y) (eq:x^4+y^4=b^3*k^2) (limit:b^3*k^2<3088257489493360278725196965477359217) : False:=by
  by_cases small63489:k<63745
  · exact exclude63489to63745 (by omega) (by omega) primes cop eq limit
  by_cases small63745:k<64001
  · exact exclude63745to64001 (by omega) (by omega) primes cop eq limit
  by_cases small64001:k<64257
  · exact exclude64001to64257 (by omega) (by omega) primes cop eq limit
  by_cases small64257:k<64513
  · exact exclude64257to64513 (by omega) (by omega) primes cop eq limit
  by_cases small64513:k<64769
  · exact exclude64513to64769 (by omega) (by omega) primes cop eq limit
  by_cases small64769:k<65025
  · exact exclude64769to65025 (by omega) (by omega) primes cop eq limit
  by_cases small65025:k<65281
  · exact exclude65025to65281 (by omega) (by omega) primes cop eq limit
  exact exclude65281to65537 (by omega) (by omega) primes cop eq limit
end PowerfulCofactorCharts.Fused
