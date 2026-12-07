import ComplementBand17x12755
import ComplementBand17x13779
import ComplementBand17x14803
import ComplementBand17x15827
import ComplementBand17x16851
import ComplementBand17x17875
import ComplementBand17x18899
import ComplementBand17x19923
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to167576 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 102041≤q) (hi : q<167577) : ExcludesPrime (17*q) := by
  by_cases l102041 : q<110233
  · exact exclusion17x12755 prime mod (by omega) l102041
  by_cases l110233 : q<118425
  · exact exclusion17x13779 prime mod (by omega) l110233
  by_cases l118425 : q<126617
  · exact exclusion17x14803 prime mod (by omega) l118425
  by_cases l126617 : q<134809
  · exact exclusion17x15827 prime mod (by omega) l126617
  by_cases l134809 : q<143001
  · exact exclusion17x16851 prime mod (by omega) l134809
  by_cases l143001 : q<151193
  · exact exclusion17x17875 prime mod (by omega) l143001
  by_cases l151193 : q<159385
  · exact exclusion17x18899 prime mod (by omega) l151193
  exact exclusion17x19923 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
