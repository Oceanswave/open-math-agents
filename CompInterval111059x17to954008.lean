import ComplementBand17x111059
import ComplementBand17x112083
import ComplementBand17x113107
import ComplementBand17x114131
import ComplementBand17x115155
import ComplementBand17x116179
import ComplementBand17x117203
import ComplementBand17x118227
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to954008 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 888473≤q) (hi : q<954009) : ExcludesPrime (17*q) := by
  by_cases l888473 : q<896665
  · exact exclusion17x111059 prime mod (by omega) l888473
  by_cases l896665 : q<904857
  · exact exclusion17x112083 prime mod (by omega) l896665
  by_cases l904857 : q<913049
  · exact exclusion17x113107 prime mod (by omega) l904857
  by_cases l913049 : q<921241
  · exact exclusion17x114131 prime mod (by omega) l913049
  by_cases l921241 : q<929433
  · exact exclusion17x115155 prime mod (by omega) l921241
  by_cases l929433 : q<937625
  · exact exclusion17x116179 prime mod (by omega) l929433
  by_cases l937625 : q<945817
  · exact exclusion17x117203 prime mod (by omega) l937625
  exact exclusion17x118227 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
