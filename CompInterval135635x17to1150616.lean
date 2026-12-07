import ComplementBand17x135635
import ComplementBand17x136659
import ComplementBand17x137683
import ComplementBand17x138707
import ComplementBand17x139731
import ComplementBand17x140755
import ComplementBand17x141779
import ComplementBand17x142803
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to1150616 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1085081≤q) (hi : q<1150617) : ExcludesPrime (17*q) := by
  by_cases l1085081 : q<1093273
  · exact exclusion17x135635 prime mod (by omega) l1085081
  by_cases l1093273 : q<1101465
  · exact exclusion17x136659 prime mod (by omega) l1093273
  by_cases l1101465 : q<1109657
  · exact exclusion17x137683 prime mod (by omega) l1101465
  by_cases l1109657 : q<1117849
  · exact exclusion17x138707 prime mod (by omega) l1109657
  by_cases l1117849 : q<1126041
  · exact exclusion17x139731 prime mod (by omega) l1117849
  by_cases l1126041 : q<1134233
  · exact exclusion17x140755 prime mod (by omega) l1126041
  by_cases l1134233 : q<1142425
  · exact exclusion17x141779 prime mod (by omega) l1134233
  exact exclusion17x142803 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
