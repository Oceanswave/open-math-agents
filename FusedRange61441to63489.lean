import FusedCofactorBlock61441
import FusedCofactorBlock61697
import FusedCofactorBlock61953
import FusedCofactorBlock62209
import FusedCofactorBlock62465
import FusedCofactorBlock62721
import FusedCofactorBlock62977
import FusedCofactorBlock63233
namespace PowerfulCofactorCharts.Fused
theorem joined61441to63489 {b k x y:ℕ} (lo:61441≤k) (hi:k<63489) (primes:∀ q∈k.primeFactors,q%8=1) (cop:x.Coprime y) (eq:x^4+y^4=b^3*k^2) (limit:b^3*k^2<3088257489493360278725196965477359217) : False:=by
  by_cases small61441:k<61697
  · exact exclude61441to61697 (by omega) (by omega) primes cop eq limit
  by_cases small61697:k<61953
  · exact exclude61697to61953 (by omega) (by omega) primes cop eq limit
  by_cases small61953:k<62209
  · exact exclude61953to62209 (by omega) (by omega) primes cop eq limit
  by_cases small62209:k<62465
  · exact exclude62209to62465 (by omega) (by omega) primes cop eq limit
  by_cases small62465:k<62721
  · exact exclude62465to62721 (by omega) (by omega) primes cop eq limit
  by_cases small62721:k<62977
  · exact exclude62721to62977 (by omega) (by omega) primes cop eq limit
  by_cases small62977:k<63233
  · exact exclude62977to63233 (by omega) (by omega) primes cop eq limit
  exact exclude63233to63489 (by omega) (by omega) primes cop eq limit
end PowerfulCofactorCharts.Fused
