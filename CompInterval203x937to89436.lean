import ComplementBand937x203
import ComplementBand937x1227
import ComplementBand937x2251
import ComplementBand937x3275
import ComplementBand937x4299
import ComplementBand937x5323
import ComplementBand937x6347
import ComplementBand937x7371
import ComplementBand937x8395
import ComplementBand937x9419
import ComplementBand937x10443
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through937to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1625≤q) (hi : q<89441) : ExcludesPrime (937*q) := by
  by_cases l1625 : q<9817
  · exact exclusion937x203 prime mod (by omega) l1625
  by_cases l9817 : q<18009
  · exact exclusion937x1227 prime mod (by omega) l9817
  by_cases l18009 : q<26201
  · exact exclusion937x2251 prime mod (by omega) l18009
  by_cases l26201 : q<34393
  · exact exclusion937x3275 prime mod (by omega) l26201
  by_cases l34393 : q<42585
  · exact exclusion937x4299 prime mod (by omega) l34393
  by_cases l42585 : q<50777
  · exact exclusion937x5323 prime mod (by omega) l42585
  by_cases l50777 : q<58969
  · exact exclusion937x6347 prime mod (by omega) l50777
  by_cases l58969 : q<67161
  · exact exclusion937x7371 prime mod (by omega) l58969
  by_cases l67161 : q<75353
  · exact exclusion937x8395 prime mod (by omega) l67161
  by_cases l75353 : q<83545
  · exact exclusion937x9419 prime mod (by omega) l75353
  exact exclusion937x10443 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
