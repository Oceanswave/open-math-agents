import ComplementBand17x20947
import ComplementBand17x21971
import ComplementBand17x22995
import ComplementBand17x24019
import ComplementBand17x25043
import ComplementBand17x26067
import ComplementBand17x27091
import ComplementBand17x28115
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to233112 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 167577≤q) (hi : q<233113) : ExcludesPrime (17*q) := by
  by_cases l167577 : q<175769
  · exact exclusion17x20947 prime mod (by omega) l167577
  by_cases l175769 : q<183961
  · exact exclusion17x21971 prime mod (by omega) l175769
  by_cases l183961 : q<192153
  · exact exclusion17x22995 prime mod (by omega) l183961
  by_cases l192153 : q<200345
  · exact exclusion17x24019 prime mod (by omega) l192153
  by_cases l200345 : q<208537
  · exact exclusion17x25043 prime mod (by omega) l200345
  by_cases l208537 : q<216729
  · exact exclusion17x26067 prime mod (by omega) l208537
  by_cases l216729 : q<224921
  · exact exclusion17x27091 prime mod (by omega) l216729
  exact exclusion17x28115 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
