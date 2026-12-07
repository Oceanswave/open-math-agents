import FusedCofactorBlock55297
import FusedCofactorBlock55553
import FusedCofactorBlock55809
import FusedCofactorBlock56065
import FusedCofactorBlock56321
import FusedCofactorBlock56577
import FusedCofactorBlock56833
import FusedCofactorBlock57089
namespace PowerfulCofactorCharts.Fused
theorem joined55297to57345 {b k x y:ℕ} (lo:55297≤k) (hi:k<57345) (primes:∀ q∈k.primeFactors,q%8=1) (cop:x.Coprime y) (eq:x^4+y^4=b^3*k^2) (limit:b^3*k^2<3088257489493360278725196965477359217) : False:=by
  by_cases small55297:k<55553
  · exact exclude55297to55553 (by omega) (by omega) primes cop eq limit
  by_cases small55553:k<55809
  · exact exclude55553to55809 (by omega) (by omega) primes cop eq limit
  by_cases small55809:k<56065
  · exact exclude55809to56065 (by omega) (by omega) primes cop eq limit
  by_cases small56065:k<56321
  · exact exclude56065to56321 (by omega) (by omega) primes cop eq limit
  by_cases small56321:k<56577
  · exact exclude56321to56577 (by omega) (by omega) primes cop eq limit
  by_cases small56577:k<56833
  · exact exclude56577to56833 (by omega) (by omega) primes cop eq limit
  by_cases small56833:k<57089
  · exact exclude56833to57089 (by omega) (by omega) primes cop eq limit
  exact exclude57089to57345 (by omega) (by omega) primes cop eq limit
end PowerfulCofactorCharts.Fused
