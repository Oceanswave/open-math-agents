import FusedCofactorBlock57345
import FusedCofactorBlock57601
import FusedCofactorBlock57857
import FusedCofactorBlock58113
import FusedCofactorBlock58369
import FusedCofactorBlock58625
import FusedCofactorBlock58881
import FusedCofactorBlock59137
namespace PowerfulCofactorCharts.Fused
theorem joined57345to59393 {b k x y:ℕ} (lo:57345≤k) (hi:k<59393) (primes:∀ q∈k.primeFactors,q%8=1) (cop:x.Coprime y) (eq:x^4+y^4=b^3*k^2) (limit:b^3*k^2<3088257489493360278725196965477359217) : False:=by
  by_cases small57345:k<57601
  · exact exclude57345to57601 (by omega) (by omega) primes cop eq limit
  by_cases small57601:k<57857
  · exact exclude57601to57857 (by omega) (by omega) primes cop eq limit
  by_cases small57857:k<58113
  · exact exclude57857to58113 (by omega) (by omega) primes cop eq limit
  by_cases small58113:k<58369
  · exact exclude58113to58369 (by omega) (by omega) primes cop eq limit
  by_cases small58369:k<58625
  · exact exclude58369to58625 (by omega) (by omega) primes cop eq limit
  by_cases small58625:k<58881
  · exact exclude58625to58881 (by omega) (by omega) primes cop eq limit
  by_cases small58881:k<59137
  · exact exclude58881to59137 (by omega) (by omega) primes cop eq limit
  exact exclude59137to59393 (by omega) (by omega) primes cop eq limit
end PowerfulCofactorCharts.Fused
