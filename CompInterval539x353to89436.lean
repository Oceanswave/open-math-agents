import ComplementBand353x539
import ComplementBand353x1563
import ComplementBand353x2587
import ComplementBand353x3611
import ComplementBand353x4635
import ComplementBand353x5659
import ComplementBand353x6683
import ComplementBand353x7707
import ComplementBand353x8731
import ComplementBand353x9755
import ComplementBand353x10779
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through353to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4313≤q) (hi : q<89441) : ExcludesPrime (353*q) := by
  by_cases l4313 : q<12505
  · exact exclusion353x539 prime mod (by omega) l4313
  by_cases l12505 : q<20697
  · exact exclusion353x1563 prime mod (by omega) l12505
  by_cases l20697 : q<28889
  · exact exclusion353x2587 prime mod (by omega) l20697
  by_cases l28889 : q<37081
  · exact exclusion353x3611 prime mod (by omega) l28889
  by_cases l37081 : q<45273
  · exact exclusion353x4635 prime mod (by omega) l37081
  by_cases l45273 : q<53465
  · exact exclusion353x5659 prime mod (by omega) l45273
  by_cases l53465 : q<61657
  · exact exclusion353x6683 prime mod (by omega) l53465
  by_cases l61657 : q<69849
  · exact exclusion353x7707 prime mod (by omega) l61657
  by_cases l69849 : q<78041
  · exact exclusion353x8731 prime mod (by omega) l69849
  by_cases l78041 : q<86233
  · exact exclusion353x9755 prime mod (by omega) l78041
  exact exclusion353x10779 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
