import ComplementBand601x317
import ComplementBand601x1341
import ComplementBand601x2365
import ComplementBand601x3389
import ComplementBand601x4413
import ComplementBand601x5437
import ComplementBand601x6461
import ComplementBand601x7485
import ComplementBand601x8509
import ComplementBand601x9533
import ComplementBand601x10557
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through601to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 2537≤q) (hi : q<89441) : ExcludesPrime (601*q) := by
  by_cases l2537 : q<10729
  · exact exclusion601x317 prime mod (by omega) l2537
  by_cases l10729 : q<18921
  · exact exclusion601x1341 prime mod (by omega) l10729
  by_cases l18921 : q<27113
  · exact exclusion601x2365 prime mod (by omega) l18921
  by_cases l27113 : q<35305
  · exact exclusion601x3389 prime mod (by omega) l27113
  by_cases l35305 : q<43497
  · exact exclusion601x4413 prime mod (by omega) l35305
  by_cases l43497 : q<51689
  · exact exclusion601x5437 prime mod (by omega) l43497
  by_cases l51689 : q<59881
  · exact exclusion601x6461 prime mod (by omega) l51689
  by_cases l59881 : q<68073
  · exact exclusion601x7485 prime mod (by omega) l59881
  by_cases l68073 : q<76265
  · exact exclusion601x8509 prime mod (by omega) l68073
  by_cases l76265 : q<84457
  · exact exclusion601x9533 prime mod (by omega) l76265
  exact exclusion601x10557 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
