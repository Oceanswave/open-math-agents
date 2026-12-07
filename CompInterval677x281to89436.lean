import ComplementBand281x677
import ComplementBand281x1701
import ComplementBand281x2725
import ComplementBand281x3749
import ComplementBand281x4773
import ComplementBand281x5797
import ComplementBand281x6821
import ComplementBand281x7845
import ComplementBand281x8869
import ComplementBand281x9893
import ComplementBand281x10917
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through281to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5417≤q) (hi : q<89441) : ExcludesPrime (281*q) := by
  by_cases l5417 : q<13609
  · exact exclusion281x677 prime mod (by omega) l5417
  by_cases l13609 : q<21801
  · exact exclusion281x1701 prime mod (by omega) l13609
  by_cases l21801 : q<29993
  · exact exclusion281x2725 prime mod (by omega) l21801
  by_cases l29993 : q<38185
  · exact exclusion281x3749 prime mod (by omega) l29993
  by_cases l38185 : q<46377
  · exact exclusion281x4773 prime mod (by omega) l38185
  by_cases l46377 : q<54569
  · exact exclusion281x5797 prime mod (by omega) l46377
  by_cases l54569 : q<62761
  · exact exclusion281x6821 prime mod (by omega) l54569
  by_cases l62761 : q<70953
  · exact exclusion281x7845 prime mod (by omega) l62761
  by_cases l70953 : q<79145
  · exact exclusion281x8869 prime mod (by omega) l70953
  by_cases l79145 : q<87337
  · exact exclusion281x9893 prime mod (by omega) l79145
  exact exclusion281x10917 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
