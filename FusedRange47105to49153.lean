import FusedCofactorBlock47105
import FusedCofactorBlock47361
import FusedCofactorBlock47617
import FusedCofactorBlock47873
import FusedCofactorBlock48129
import FusedCofactorBlock48385
import FusedCofactorBlock48641
import FusedCofactorBlock48897
namespace PowerfulCofactorCharts.Fused
theorem joined47105to49153 {b k x y:ℕ} (lo:47105≤k) (hi:k<49153) (primes:∀ q∈k.primeFactors,q%8=1) (cop:x.Coprime y) (eq:x^4+y^4=b^3*k^2) (limit:b^3*k^2<3088257489493360278725196965477359217) : False:=by
  by_cases small47105:k<47361
  · exact exclude47105to47361 (by omega) (by omega) primes cop eq limit
  by_cases small47361:k<47617
  · exact exclude47361to47617 (by omega) (by omega) primes cop eq limit
  by_cases small47617:k<47873
  · exact exclude47617to47873 (by omega) (by omega) primes cop eq limit
  by_cases small47873:k<48129
  · exact exclude47873to48129 (by omega) (by omega) primes cop eq limit
  by_cases small48129:k<48385
  · exact exclude48129to48385 (by omega) (by omega) primes cop eq limit
  by_cases small48385:k<48641
  · exact exclude48385to48641 (by omega) (by omega) primes cop eq limit
  by_cases small48641:k<48897
  · exact exclude48641to48897 (by omega) (by omega) primes cop eq limit
  exact exclude48897to49153 (by omega) (by omega) primes cop eq limit
end PowerfulCofactorCharts.Fused
