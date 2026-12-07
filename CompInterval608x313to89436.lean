import ComplementBand313x608
import ComplementBand313x1632
import ComplementBand313x2656
import ComplementBand313x3680
import ComplementBand313x4704
import ComplementBand313x5728
import ComplementBand313x6752
import ComplementBand313x7776
import ComplementBand313x8800
import ComplementBand313x9824
import ComplementBand313x10848
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through313to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4865≤q) (hi : q<89441) : ExcludesPrime (313*q) := by
  by_cases l4865 : q<13057
  · exact exclusion313x608 prime mod (by omega) l4865
  by_cases l13057 : q<21249
  · exact exclusion313x1632 prime mod (by omega) l13057
  by_cases l21249 : q<29441
  · exact exclusion313x2656 prime mod (by omega) l21249
  by_cases l29441 : q<37633
  · exact exclusion313x3680 prime mod (by omega) l29441
  by_cases l37633 : q<45825
  · exact exclusion313x4704 prime mod (by omega) l37633
  by_cases l45825 : q<54017
  · exact exclusion313x5728 prime mod (by omega) l45825
  by_cases l54017 : q<62209
  · exact exclusion313x6752 prime mod (by omega) l54017
  by_cases l62209 : q<70401
  · exact exclusion313x7776 prime mod (by omega) l62209
  by_cases l70401 : q<78593
  · exact exclusion313x8800 prime mod (by omega) l70401
  by_cases l78593 : q<86785
  · exact exclusion313x9824 prime mod (by omega) l78593
  exact exclusion313x10848 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
