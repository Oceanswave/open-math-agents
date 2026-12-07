import ComplementBand1753x220
import ComplementBand1753x1244
import ComplementBand1753x2268
import ComplementBand1753x3292
import ComplementBand1753x4316
import ComplementBand1753x5340
import ComplementBand1753x6364
import ComplementBand1753x7388
import ComplementBand1753x8412
import ComplementBand1753x9436
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1753to75748 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1761≤q) (hi : q<75753) : ExcludesPrime (1753*q) := by
  by_cases l1761 : q<9953
  · exact exclusion1753x220 prime mod (by omega) l1761
  by_cases l9953 : q<18145
  · exact exclusion1753x1244 prime mod (by omega) l9953
  by_cases l18145 : q<26337
  · exact exclusion1753x2268 prime mod (by omega) l18145
  by_cases l26337 : q<34529
  · exact exclusion1753x3292 prime mod (by omega) l26337
  by_cases l34529 : q<42721
  · exact exclusion1753x4316 prime mod (by omega) l34529
  by_cases l42721 : q<50913
  · exact exclusion1753x5340 prime mod (by omega) l42721
  by_cases l50913 : q<59105
  · exact exclusion1753x6364 prime mod (by omega) l50913
  by_cases l59105 : q<67297
  · exact exclusion1753x7388 prime mod (by omega) l59105
  by_cases l67297 : q<75489
  · exact exclusion1753x8412 prime mod (by omega) l67297
  exact exclusion1753x9436 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
