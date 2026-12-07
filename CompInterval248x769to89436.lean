import ComplementBand769x248
import ComplementBand769x1272
import ComplementBand769x2296
import ComplementBand769x3320
import ComplementBand769x4344
import ComplementBand769x5368
import ComplementBand769x6392
import ComplementBand769x7416
import ComplementBand769x8440
import ComplementBand769x9464
import ComplementBand769x10488
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through769to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1985≤q) (hi : q<89441) : ExcludesPrime (769*q) := by
  by_cases l1985 : q<10177
  · exact exclusion769x248 prime mod (by omega) l1985
  by_cases l10177 : q<18369
  · exact exclusion769x1272 prime mod (by omega) l10177
  by_cases l18369 : q<26561
  · exact exclusion769x2296 prime mod (by omega) l18369
  by_cases l26561 : q<34753
  · exact exclusion769x3320 prime mod (by omega) l26561
  by_cases l34753 : q<42945
  · exact exclusion769x4344 prime mod (by omega) l34753
  by_cases l42945 : q<51137
  · exact exclusion769x5368 prime mod (by omega) l42945
  by_cases l51137 : q<59329
  · exact exclusion769x6392 prime mod (by omega) l51137
  by_cases l59329 : q<67521
  · exact exclusion769x7416 prime mod (by omega) l59329
  by_cases l67521 : q<75713
  · exact exclusion769x8440 prime mod (by omega) l67521
  by_cases l75713 : q<83905
  · exact exclusion769x9464 prime mod (by omega) l75713
  exact exclusion769x10488 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
