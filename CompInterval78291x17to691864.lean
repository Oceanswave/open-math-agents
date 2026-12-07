import ComplementBand17x78291
import ComplementBand17x79315
import ComplementBand17x80339
import ComplementBand17x81363
import ComplementBand17x82387
import ComplementBand17x83411
import ComplementBand17x84435
import ComplementBand17x85459
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to691864 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 626329≤q) (hi : q<691865) : ExcludesPrime (17*q) := by
  by_cases l626329 : q<634521
  · exact exclusion17x78291 prime mod (by omega) l626329
  by_cases l634521 : q<642713
  · exact exclusion17x79315 prime mod (by omega) l634521
  by_cases l642713 : q<650905
  · exact exclusion17x80339 prime mod (by omega) l642713
  by_cases l650905 : q<659097
  · exact exclusion17x81363 prime mod (by omega) l650905
  by_cases l659097 : q<667289
  · exact exclusion17x82387 prime mod (by omega) l659097
  by_cases l667289 : q<675481
  · exact exclusion17x83411 prime mod (by omega) l667289
  by_cases l675481 : q<683673
  · exact exclusion17x84435 prime mod (by omega) l675481
  exact exclusion17x85459 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
