import ComplementBand1801x226
import ComplementBand1801x1250
import ComplementBand1801x2274
import ComplementBand1801x3298
import ComplementBand1801x4322
import ComplementBand1801x5346
import ComplementBand1801x6370
import ComplementBand1801x7394
import ComplementBand1801x8418
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1801to73730 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1809≤q) (hi : q<73737) : ExcludesPrime (1801*q) := by
  by_cases l1809 : q<10001
  · exact exclusion1801x226 prime mod (by omega) l1809
  by_cases l10001 : q<18193
  · exact exclusion1801x1250 prime mod (by omega) l10001
  by_cases l18193 : q<26385
  · exact exclusion1801x2274 prime mod (by omega) l18193
  by_cases l26385 : q<34577
  · exact exclusion1801x3298 prime mod (by omega) l26385
  by_cases l34577 : q<42769
  · exact exclusion1801x4322 prime mod (by omega) l34577
  by_cases l42769 : q<50961
  · exact exclusion1801x5346 prime mod (by omega) l42769
  by_cases l50961 : q<59153
  · exact exclusion1801x6370 prime mod (by omega) l50961
  by_cases l59153 : q<67345
  · exact exclusion1801x7394 prime mod (by omega) l59153
  exact exclusion1801x8418 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
