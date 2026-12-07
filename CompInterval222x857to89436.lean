import ComplementBand857x222
import ComplementBand857x1246
import ComplementBand857x2270
import ComplementBand857x3294
import ComplementBand857x4318
import ComplementBand857x5342
import ComplementBand857x6366
import ComplementBand857x7390
import ComplementBand857x8414
import ComplementBand857x9438
import ComplementBand857x10462
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through857to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1777≤q) (hi : q<89441) : ExcludesPrime (857*q) := by
  by_cases l1777 : q<9969
  · exact exclusion857x222 prime mod (by omega) l1777
  by_cases l9969 : q<18161
  · exact exclusion857x1246 prime mod (by omega) l9969
  by_cases l18161 : q<26353
  · exact exclusion857x2270 prime mod (by omega) l18161
  by_cases l26353 : q<34545
  · exact exclusion857x3294 prime mod (by omega) l26353
  by_cases l34545 : q<42737
  · exact exclusion857x4318 prime mod (by omega) l34545
  by_cases l42737 : q<50929
  · exact exclusion857x5342 prime mod (by omega) l42737
  by_cases l50929 : q<59121
  · exact exclusion857x6366 prime mod (by omega) l50929
  by_cases l59121 : q<67313
  · exact exclusion857x7390 prime mod (by omega) l59121
  by_cases l67313 : q<75505
  · exact exclusion857x8414 prime mod (by omega) l67313
  by_cases l75505 : q<83697
  · exact exclusion857x9438 prime mod (by omega) l75505
  exact exclusion857x10462 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
