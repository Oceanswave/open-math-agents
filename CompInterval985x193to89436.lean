import ComplementBand193x985
import ComplementBand193x2009
import ComplementBand193x3033
import ComplementBand193x4057
import ComplementBand193x5081
import ComplementBand193x6105
import ComplementBand193x7129
import ComplementBand193x8153
import ComplementBand193x9177
import ComplementBand193x10201
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through193to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7881≤q) (hi : q<89441) : ExcludesPrime (193*q) := by
  by_cases l7881 : q<16073
  · exact exclusion193x985 prime mod (by omega) l7881
  by_cases l16073 : q<24265
  · exact exclusion193x2009 prime mod (by omega) l16073
  by_cases l24265 : q<32457
  · exact exclusion193x3033 prime mod (by omega) l24265
  by_cases l32457 : q<40649
  · exact exclusion193x4057 prime mod (by omega) l32457
  by_cases l40649 : q<48841
  · exact exclusion193x5081 prime mod (by omega) l40649
  by_cases l48841 : q<57033
  · exact exclusion193x6105 prime mod (by omega) l48841
  by_cases l57033 : q<65225
  · exact exclusion193x7129 prime mod (by omega) l57033
  by_cases l65225 : q<73417
  · exact exclusion193x8153 prime mod (by omega) l65225
  by_cases l73417 : q<81609
  · exact exclusion193x9177 prime mod (by omega) l73417
  exact exclusion193x10201 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
