import ComplementBand17x119251
import ComplementBand17x120275
import ComplementBand17x121299
import ComplementBand17x122323
import ComplementBand17x123347
import ComplementBand17x124371
import ComplementBand17x125395
import ComplementBand17x126419
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to1019544 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 954009≤q) (hi : q<1019545) : ExcludesPrime (17*q) := by
  by_cases l954009 : q<962201
  · exact exclusion17x119251 prime mod (by omega) l954009
  by_cases l962201 : q<970393
  · exact exclusion17x120275 prime mod (by omega) l962201
  by_cases l970393 : q<978585
  · exact exclusion17x121299 prime mod (by omega) l970393
  by_cases l978585 : q<986777
  · exact exclusion17x122323 prime mod (by omega) l978585
  by_cases l986777 : q<994969
  · exact exclusion17x123347 prime mod (by omega) l986777
  by_cases l994969 : q<1003161
  · exact exclusion17x124371 prime mod (by omega) l994969
  by_cases l1003161 : q<1011353
  · exact exclusion17x125395 prime mod (by omega) l1003161
  exact exclusion17x126419 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
