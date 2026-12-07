import ComplementBand1913x240
import ComplementBand1913x1264
import ComplementBand1913x2288
import ComplementBand1913x3312
import ComplementBand1913x4336
import ComplementBand1913x5360
import ComplementBand1913x6384
import ComplementBand1913x7408
import ComplementBand1913x8432
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1913to69413 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1921≤q) (hi : q<69417) : ExcludesPrime (1913*q) := by
  by_cases l1921 : q<10113
  · exact exclusion1913x240 prime mod (by omega) l1921
  by_cases l10113 : q<18305
  · exact exclusion1913x1264 prime mod (by omega) l10113
  by_cases l18305 : q<26497
  · exact exclusion1913x2288 prime mod (by omega) l18305
  by_cases l26497 : q<34689
  · exact exclusion1913x3312 prime mod (by omega) l26497
  by_cases l34689 : q<42881
  · exact exclusion1913x4336 prime mod (by omega) l34689
  by_cases l42881 : q<51073
  · exact exclusion1913x5360 prime mod (by omega) l42881
  by_cases l51073 : q<59265
  · exact exclusion1913x6384 prime mod (by omega) l51073
  by_cases l59265 : q<67457
  · exact exclusion1913x7408 prime mod (by omega) l59265
  exact exclusion1913x8432 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
