import ComplementBand1433x180
import ComplementBand1433x1204
import ComplementBand1433x2228
import ComplementBand1433x3252
import ComplementBand1433x4276
import ComplementBand1433x5300
import ComplementBand1433x6324
import ComplementBand1433x7348
import ComplementBand1433x8372
import ComplementBand1433x9396
import ComplementBand1433x10420
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1433to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1441≤q) (hi : q<89441) : ExcludesPrime (1433*q) := by
  by_cases l1441 : q<9633
  · exact exclusion1433x180 prime mod (by omega) l1441
  by_cases l9633 : q<17825
  · exact exclusion1433x1204 prime mod (by omega) l9633
  by_cases l17825 : q<26017
  · exact exclusion1433x2228 prime mod (by omega) l17825
  by_cases l26017 : q<34209
  · exact exclusion1433x3252 prime mod (by omega) l26017
  by_cases l34209 : q<42401
  · exact exclusion1433x4276 prime mod (by omega) l34209
  by_cases l42401 : q<50593
  · exact exclusion1433x5300 prime mod (by omega) l42401
  by_cases l50593 : q<58785
  · exact exclusion1433x6324 prime mod (by omega) l50593
  by_cases l58785 : q<66977
  · exact exclusion1433x7348 prime mod (by omega) l58785
  by_cases l66977 : q<75169
  · exact exclusion1433x8372 prime mod (by omega) l66977
  by_cases l75169 : q<83361
  · exact exclusion1433x9396 prime mod (by omega) l75169
  exact exclusion1433x10420 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
