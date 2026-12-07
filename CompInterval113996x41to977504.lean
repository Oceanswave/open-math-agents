import ComplementBand41x113996
import ComplementBand41x115020
import ComplementBand41x116044
import ComplementBand41x117068
import ComplementBand41x118092
import ComplementBand41x119116
import ComplementBand41x120140
import ComplementBand41x121164
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to977504 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 911969≤q) (hi : q<977505) : ExcludesPrime (41*q) := by
  by_cases l911969 : q<920161
  · exact exclusion41x113996 prime mod (by omega) l911969
  by_cases l920161 : q<928353
  · exact exclusion41x115020 prime mod (by omega) l920161
  by_cases l928353 : q<936545
  · exact exclusion41x116044 prime mod (by omega) l928353
  by_cases l936545 : q<944737
  · exact exclusion41x117068 prime mod (by omega) l936545
  by_cases l944737 : q<952929
  · exact exclusion41x118092 prime mod (by omega) l944737
  by_cases l952929 : q<961121
  · exact exclusion41x119116 prime mod (by omega) l952929
  by_cases l961121 : q<969313
  · exact exclusion41x120140 prime mod (by omega) l961121
  exact exclusion41x121164 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
