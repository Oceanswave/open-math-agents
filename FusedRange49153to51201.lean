import FusedCofactorBlock49153
import FusedCofactorBlock49409
import FusedCofactorBlock49665
import FusedCofactorBlock49921
import FusedCofactorBlock50177
import FusedCofactorBlock50433
import FusedCofactorBlock50689
import FusedCofactorBlock50945
namespace PowerfulCofactorCharts.Fused
theorem joined49153to51201 {b k x y:ℕ} (lo:49153≤k) (hi:k<51201) (primes:∀ q∈k.primeFactors,q%8=1) (cop:x.Coprime y) (eq:x^4+y^4=b^3*k^2) (limit:b^3*k^2<3088257489493360278725196965477359217) : False:=by
  by_cases small49153:k<49409
  · exact exclude49153to49409 (by omega) (by omega) primes cop eq limit
  by_cases small49409:k<49665
  · exact exclude49409to49665 (by omega) (by omega) primes cop eq limit
  by_cases small49665:k<49921
  · exact exclude49665to49921 (by omega) (by omega) primes cop eq limit
  by_cases small49921:k<50177
  · exact exclude49921to50177 (by omega) (by omega) primes cop eq limit
  by_cases small50177:k<50433
  · exact exclude50177to50433 (by omega) (by omega) primes cop eq limit
  by_cases small50433:k<50689
  · exact exclude50433to50689 (by omega) (by omega) primes cop eq limit
  by_cases small50689:k<50945
  · exact exclude50689to50945 (by omega) (by omega) primes cop eq limit
  exact exclude50945to51201 (by omega) (by omega) primes cop eq limit
end PowerfulCofactorCharts.Fused
