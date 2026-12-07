import ComplementBand593x321
import ComplementBand593x1345
import ComplementBand593x2369
import ComplementBand593x3393
import ComplementBand593x4417
import ComplementBand593x5441
import ComplementBand593x6465
import ComplementBand593x7489
import ComplementBand593x8513
import ComplementBand593x9537
import ComplementBand593x10561
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through593to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 2569≤q) (hi : q<89441) : ExcludesPrime (593*q) := by
  by_cases l2569 : q<10761
  · exact exclusion593x321 prime mod (by omega) l2569
  by_cases l10761 : q<18953
  · exact exclusion593x1345 prime mod (by omega) l10761
  by_cases l18953 : q<27145
  · exact exclusion593x2369 prime mod (by omega) l18953
  by_cases l27145 : q<35337
  · exact exclusion593x3393 prime mod (by omega) l27145
  by_cases l35337 : q<43529
  · exact exclusion593x4417 prime mod (by omega) l35337
  by_cases l43529 : q<51721
  · exact exclusion593x5441 prime mod (by omega) l43529
  by_cases l51721 : q<59913
  · exact exclusion593x6465 prime mod (by omega) l51721
  by_cases l59913 : q<68105
  · exact exclusion593x7489 prime mod (by omega) l59913
  by_cases l68105 : q<76297
  · exact exclusion593x8513 prime mod (by omega) l68105
  by_cases l76297 : q<84489
  · exact exclusion593x9537 prime mod (by omega) l76297
  exact exclusion593x10561 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
