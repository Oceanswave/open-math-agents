import ComplementBand41x7500
import ComplementBand41x8524
import ComplementBand41x9548
import ComplementBand41x10572
import ComplementBand41x11596
import ComplementBand41x12620
import ComplementBand41x13644
import ComplementBand41x14668
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to125536 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 60001≤q) (hi : q<125537) : ExcludesPrime (41*q) := by
  by_cases l60001 : q<68193
  · exact exclusion41x7500 prime mod (by omega) l60001
  by_cases l68193 : q<76385
  · exact exclusion41x8524 prime mod (by omega) l68193
  by_cases l76385 : q<84577
  · exact exclusion41x9548 prime mod (by omega) l76385
  by_cases l84577 : q<92769
  · exact exclusion41x10572 prime mod (by omega) l84577
  by_cases l92769 : q<100961
  · exact exclusion41x11596 prime mod (by omega) l92769
  by_cases l100961 : q<109153
  · exact exclusion41x12620 prime mod (by omega) l100961
  by_cases l109153 : q<117345
  · exact exclusion41x13644 prime mod (by omega) l109153
  exact exclusion41x14668 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
