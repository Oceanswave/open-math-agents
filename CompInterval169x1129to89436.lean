import ComplementBand1129x169
import ComplementBand1129x1193
import ComplementBand1129x2217
import ComplementBand1129x3241
import ComplementBand1129x4265
import ComplementBand1129x5289
import ComplementBand1129x6313
import ComplementBand1129x7337
import ComplementBand1129x8361
import ComplementBand1129x9385
import ComplementBand1129x10409
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1129to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1353≤q) (hi : q<89441) : ExcludesPrime (1129*q) := by
  by_cases l1353 : q<9545
  · exact exclusion1129x169 prime mod (by omega) l1353
  by_cases l9545 : q<17737
  · exact exclusion1129x1193 prime mod (by omega) l9545
  by_cases l17737 : q<25929
  · exact exclusion1129x2217 prime mod (by omega) l17737
  by_cases l25929 : q<34121
  · exact exclusion1129x3241 prime mod (by omega) l25929
  by_cases l34121 : q<42313
  · exact exclusion1129x4265 prime mod (by omega) l34121
  by_cases l42313 : q<50505
  · exact exclusion1129x5289 prime mod (by omega) l42313
  by_cases l50505 : q<58697
  · exact exclusion1129x6313 prime mod (by omega) l50505
  by_cases l58697 : q<66889
  · exact exclusion1129x7337 prime mod (by omega) l58697
  by_cases l66889 : q<75081
  · exact exclusion1129x8361 prime mod (by omega) l66889
  by_cases l75081 : q<83273
  · exact exclusion1129x9385 prime mod (by omega) l75081
  exact exclusion1129x10409 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
