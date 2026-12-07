import ComplementBand1033x184
import ComplementBand1033x1208
import ComplementBand1033x2232
import ComplementBand1033x3256
import ComplementBand1033x4280
import ComplementBand1033x5304
import ComplementBand1033x6328
import ComplementBand1033x7352
import ComplementBand1033x8376
import ComplementBand1033x9400
import ComplementBand1033x10424
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1033to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1473≤q) (hi : q<89441) : ExcludesPrime (1033*q) := by
  by_cases l1473 : q<9665
  · exact exclusion1033x184 prime mod (by omega) l1473
  by_cases l9665 : q<17857
  · exact exclusion1033x1208 prime mod (by omega) l9665
  by_cases l17857 : q<26049
  · exact exclusion1033x2232 prime mod (by omega) l17857
  by_cases l26049 : q<34241
  · exact exclusion1033x3256 prime mod (by omega) l26049
  by_cases l34241 : q<42433
  · exact exclusion1033x4280 prime mod (by omega) l34241
  by_cases l42433 : q<50625
  · exact exclusion1033x5304 prime mod (by omega) l42433
  by_cases l50625 : q<58817
  · exact exclusion1033x6328 prime mod (by omega) l50625
  by_cases l58817 : q<67009
  · exact exclusion1033x7352 prime mod (by omega) l58817
  by_cases l67009 : q<75201
  · exact exclusion1033x8376 prime mod (by omega) l67009
  by_cases l75201 : q<83393
  · exact exclusion1033x9400 prime mod (by omega) l75201
  exact exclusion1033x10424 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
