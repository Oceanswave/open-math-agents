import ComplementBand41x32076
import ComplementBand41x33100
import ComplementBand41x34124
import ComplementBand41x35148
import ComplementBand41x36172
import ComplementBand41x37196
import ComplementBand41x38220
import ComplementBand41x39244
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to322144 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 256609≤q) (hi : q<322145) : ExcludesPrime (41*q) := by
  by_cases l256609 : q<264801
  · exact exclusion41x32076 prime mod (by omega) l256609
  by_cases l264801 : q<272993
  · exact exclusion41x33100 prime mod (by omega) l264801
  by_cases l272993 : q<281185
  · exact exclusion41x34124 prime mod (by omega) l272993
  by_cases l281185 : q<289377
  · exact exclusion41x35148 prime mod (by omega) l281185
  by_cases l289377 : q<297569
  · exact exclusion41x36172 prime mod (by omega) l289377
  by_cases l297569 : q<305761
  · exact exclusion41x37196 prime mod (by omega) l297569
  by_cases l305761 : q<313953
  · exact exclusion41x38220 prime mod (by omega) l305761
  exact exclusion41x39244 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
