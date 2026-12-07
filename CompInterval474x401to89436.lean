import ComplementBand401x474
import ComplementBand401x1498
import ComplementBand401x2522
import ComplementBand401x3546
import ComplementBand401x4570
import ComplementBand401x5594
import ComplementBand401x6618
import ComplementBand401x7642
import ComplementBand401x8666
import ComplementBand401x9690
import ComplementBand401x10714
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through401to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 3793≤q) (hi : q<89441) : ExcludesPrime (401*q) := by
  by_cases l3793 : q<11985
  · exact exclusion401x474 prime mod (by omega) l3793
  by_cases l11985 : q<20177
  · exact exclusion401x1498 prime mod (by omega) l11985
  by_cases l20177 : q<28369
  · exact exclusion401x2522 prime mod (by omega) l20177
  by_cases l28369 : q<36561
  · exact exclusion401x3546 prime mod (by omega) l28369
  by_cases l36561 : q<44753
  · exact exclusion401x4570 prime mod (by omega) l36561
  by_cases l44753 : q<52945
  · exact exclusion401x5594 prime mod (by omega) l44753
  by_cases l52945 : q<61137
  · exact exclusion401x6618 prime mod (by omega) l52945
  by_cases l61137 : q<69329
  · exact exclusion401x7642 prime mod (by omega) l61137
  by_cases l69329 : q<77521
  · exact exclusion401x8666 prime mod (by omega) l69329
  by_cases l77521 : q<85713
  · exact exclusion401x9690 prime mod (by omega) l77521
  exact exclusion401x10714 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
