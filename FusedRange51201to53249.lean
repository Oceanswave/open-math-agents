import FusedCofactorBlock51201
import FusedCofactorBlock51457
import FusedCofactorBlock51713
import FusedCofactorBlock51969
import FusedCofactorBlock52225
import FusedCofactorBlock52481
import FusedCofactorBlock52737
import FusedCofactorBlock52993
namespace PowerfulCofactorCharts.Fused
theorem joined51201to53249 {b k x y:ℕ} (lo:51201≤k) (hi:k<53249) (primes:∀ q∈k.primeFactors,q%8=1) (cop:x.Coprime y) (eq:x^4+y^4=b^3*k^2) (limit:b^3*k^2<3088257489493360278725196965477359217) : False:=by
  by_cases small51201:k<51457
  · exact exclude51201to51457 (by omega) (by omega) primes cop eq limit
  by_cases small51457:k<51713
  · exact exclude51457to51713 (by omega) (by omega) primes cop eq limit
  by_cases small51713:k<51969
  · exact exclude51713to51969 (by omega) (by omega) primes cop eq limit
  by_cases small51969:k<52225
  · exact exclude51969to52225 (by omega) (by omega) primes cop eq limit
  by_cases small52225:k<52481
  · exact exclude52225to52481 (by omega) (by omega) primes cop eq limit
  by_cases small52481:k<52737
  · exact exclude52481to52737 (by omega) (by omega) primes cop eq limit
  by_cases small52737:k<52993
  · exact exclude52737to52993 (by omega) (by omega) primes cop eq limit
  exact exclude52993to53249 (by omega) (by omega) primes cop eq limit
end PowerfulCofactorCharts.Fused
