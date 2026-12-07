import ComplementBand17x127443
import ComplementBand17x128467
import ComplementBand17x129491
import ComplementBand17x130515
import ComplementBand17x131539
import ComplementBand17x132563
import ComplementBand17x133587
import ComplementBand17x134611
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to1085080 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1019545≤q) (hi : q<1085081) : ExcludesPrime (17*q) := by
  by_cases l1019545 : q<1027737
  · exact exclusion17x127443 prime mod (by omega) l1019545
  by_cases l1027737 : q<1035929
  · exact exclusion17x128467 prime mod (by omega) l1027737
  by_cases l1035929 : q<1044121
  · exact exclusion17x129491 prime mod (by omega) l1035929
  by_cases l1044121 : q<1052313
  · exact exclusion17x130515 prime mod (by omega) l1044121
  by_cases l1052313 : q<1060505
  · exact exclusion17x131539 prime mod (by omega) l1052313
  by_cases l1060505 : q<1068697
  · exact exclusion17x132563 prime mod (by omega) l1060505
  by_cases l1068697 : q<1076889
  · exact exclusion17x133587 prime mod (by omega) l1068697
  exact exclusion17x134611 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
