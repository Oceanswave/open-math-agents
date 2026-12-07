import ComplementBand257x740
import ComplementBand257x1764
import ComplementBand257x2788
import ComplementBand257x3812
import ComplementBand257x4836
import ComplementBand257x5860
import ComplementBand257x6884
import ComplementBand257x7908
import ComplementBand257x8932
import ComplementBand257x9956
import ComplementBand257x10980
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through257to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5921≤q) (hi : q<89441) : ExcludesPrime (257*q) := by
  by_cases l5921 : q<14113
  · exact exclusion257x740 prime mod (by omega) l5921
  by_cases l14113 : q<22305
  · exact exclusion257x1764 prime mod (by omega) l14113
  by_cases l22305 : q<30497
  · exact exclusion257x2788 prime mod (by omega) l22305
  by_cases l30497 : q<38689
  · exact exclusion257x3812 prime mod (by omega) l30497
  by_cases l38689 : q<46881
  · exact exclusion257x4836 prime mod (by omega) l38689
  by_cases l46881 : q<55073
  · exact exclusion257x5860 prime mod (by omega) l46881
  by_cases l55073 : q<63265
  · exact exclusion257x6884 prime mod (by omega) l55073
  by_cases l63265 : q<71457
  · exact exclusion257x7908 prime mod (by omega) l63265
  by_cases l71457 : q<79649
  · exact exclusion257x8932 prime mod (by omega) l71457
  by_cases l79649 : q<87841
  · exact exclusion257x9956 prime mod (by omega) l79649
  exact exclusion257x10980 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
