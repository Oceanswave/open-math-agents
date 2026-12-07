import ComplementBand761x250
import ComplementBand761x1274
import ComplementBand761x2298
import ComplementBand761x3322
import ComplementBand761x4346
import ComplementBand761x5370
import ComplementBand761x6394
import ComplementBand761x7418
import ComplementBand761x8442
import ComplementBand761x9466
import ComplementBand761x10490
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through761to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 2001≤q) (hi : q<89441) : ExcludesPrime (761*q) := by
  by_cases l2001 : q<10193
  · exact exclusion761x250 prime mod (by omega) l2001
  by_cases l10193 : q<18385
  · exact exclusion761x1274 prime mod (by omega) l10193
  by_cases l18385 : q<26577
  · exact exclusion761x2298 prime mod (by omega) l18385
  by_cases l26577 : q<34769
  · exact exclusion761x3322 prime mod (by omega) l26577
  by_cases l34769 : q<42961
  · exact exclusion761x4346 prime mod (by omega) l34769
  by_cases l42961 : q<51153
  · exact exclusion761x5370 prime mod (by omega) l42961
  by_cases l51153 : q<59345
  · exact exclusion761x6394 prime mod (by omega) l51153
  by_cases l59345 : q<67537
  · exact exclusion761x7418 prime mod (by omega) l59345
  by_cases l67537 : q<75729
  · exact exclusion761x8442 prime mod (by omega) l67537
  by_cases l75729 : q<83921
  · exact exclusion761x9466 prime mod (by omega) l75729
  exact exclusion761x10490 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
