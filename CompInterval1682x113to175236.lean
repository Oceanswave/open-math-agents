import ComplementBand113x1682
import ComplementBand113x2706
import ComplementBand113x3730
import ComplementBand113x4754
import ComplementBand113x5778
import ComplementBand113x6802
import ComplementBand113x7826
import ComplementBand113x8850
import ComplementBand113x9874
import ComplementBand113x10898
import ComplementBand113x11922
import ComplementBand113x12946
import ComplementBand113x13970
import ComplementBand113x14994
import ComplementBand113x16018
import ComplementBand113x17042
import ComplementBand113x18066
import ComplementBand113x19090
import ComplementBand113x20114
import ComplementBand113x21138
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through113to175236 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 13457≤q) (hi : q<175241) : ExcludesPrime (113*q) := by
  by_cases l13457 : q<21649
  · exact exclusion113x1682 prime mod (by omega) l13457
  by_cases l21649 : q<29841
  · exact exclusion113x2706 prime mod (by omega) l21649
  by_cases l29841 : q<38033
  · exact exclusion113x3730 prime mod (by omega) l29841
  by_cases l38033 : q<46225
  · exact exclusion113x4754 prime mod (by omega) l38033
  by_cases l46225 : q<54417
  · exact exclusion113x5778 prime mod (by omega) l46225
  by_cases l54417 : q<62609
  · exact exclusion113x6802 prime mod (by omega) l54417
  by_cases l62609 : q<70801
  · exact exclusion113x7826 prime mod (by omega) l62609
  by_cases l70801 : q<78993
  · exact exclusion113x8850 prime mod (by omega) l70801
  by_cases l78993 : q<87185
  · exact exclusion113x9874 prime mod (by omega) l78993
  by_cases l87185 : q<95377
  · exact exclusion113x10898 prime mod (by omega) l87185
  by_cases l95377 : q<103569
  · exact exclusion113x11922 prime mod (by omega) l95377
  by_cases l103569 : q<111761
  · exact exclusion113x12946 prime mod (by omega) l103569
  by_cases l111761 : q<119953
  · exact exclusion113x13970 prime mod (by omega) l111761
  by_cases l119953 : q<128145
  · exact exclusion113x14994 prime mod (by omega) l119953
  by_cases l128145 : q<136337
  · exact exclusion113x16018 prime mod (by omega) l128145
  by_cases l136337 : q<144529
  · exact exclusion113x17042 prime mod (by omega) l136337
  by_cases l144529 : q<152721
  · exact exclusion113x18066 prime mod (by omega) l144529
  by_cases l152721 : q<160913
  · exact exclusion113x19090 prime mod (by omega) l152721
  by_cases l160913 : q<169105
  · exact exclusion113x20114 prime mod (by omega) l160913
  exact exclusion113x21138 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
