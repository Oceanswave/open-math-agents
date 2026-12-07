import ComplementBand17x61907
import ComplementBand17x62931
import ComplementBand17x63955
import ComplementBand17x64979
import ComplementBand17x66003
import ComplementBand17x67027
import ComplementBand17x68051
import ComplementBand17x69075
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to560792 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 495257≤q) (hi : q<560793) : ExcludesPrime (17*q) := by
  by_cases l495257 : q<503449
  · exact exclusion17x61907 prime mod (by omega) l495257
  by_cases l503449 : q<511641
  · exact exclusion17x62931 prime mod (by omega) l503449
  by_cases l511641 : q<519833
  · exact exclusion17x63955 prime mod (by omega) l511641
  by_cases l519833 : q<528025
  · exact exclusion17x64979 prime mod (by omega) l519833
  by_cases l528025 : q<536217
  · exact exclusion17x66003 prime mod (by omega) l528025
  by_cases l536217 : q<544409
  · exact exclusion17x67027 prime mod (by omega) l536217
  by_cases l544409 : q<552601
  · exact exclusion17x68051 prime mod (by omega) l544409
  exact exclusion17x69075 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
