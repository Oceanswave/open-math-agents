import ComplementBand337x564
import ComplementBand337x1588
import ComplementBand337x2612
import ComplementBand337x3636
import ComplementBand337x4660
import ComplementBand337x5684
import ComplementBand337x6708
import ComplementBand337x7732
import ComplementBand337x8756
import ComplementBand337x9780
import ComplementBand337x10804
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through337to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4513≤q) (hi : q<89441) : ExcludesPrime (337*q) := by
  by_cases l4513 : q<12705
  · exact exclusion337x564 prime mod (by omega) l4513
  by_cases l12705 : q<20897
  · exact exclusion337x1588 prime mod (by omega) l12705
  by_cases l20897 : q<29089
  · exact exclusion337x2612 prime mod (by omega) l20897
  by_cases l29089 : q<37281
  · exact exclusion337x3636 prime mod (by omega) l29089
  by_cases l37281 : q<45473
  · exact exclusion337x4660 prime mod (by omega) l37281
  by_cases l45473 : q<53665
  · exact exclusion337x5684 prime mod (by omega) l45473
  by_cases l53665 : q<61857
  · exact exclusion337x6708 prime mod (by omega) l53665
  by_cases l61857 : q<70049
  · exact exclusion337x7732 prime mod (by omega) l61857
  by_cases l70049 : q<78241
  · exact exclusion337x8756 prime mod (by omega) l70049
  by_cases l78241 : q<86433
  · exact exclusion337x9780 prime mod (by omega) l78241
  exact exclusion337x10804 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
