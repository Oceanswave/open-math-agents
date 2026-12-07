import ComplementBand97x1960
import ComplementBand97x2984
import ComplementBand97x4008
import ComplementBand97x5032
import ComplementBand97x6056
import ComplementBand97x7080
import ComplementBand97x8104
import ComplementBand97x9128
import ComplementBand97x10152
import ComplementBand97x11176
import ComplementBand97x12200
import ComplementBand97x13224
import ComplementBand97x14248
import ComplementBand97x15272
import ComplementBand97x16296
import ComplementBand97x17320
import ComplementBand97x18344
import ComplementBand97x19368
import ComplementBand97x20392
import ComplementBand97x21416
import ComplementBand97x22440
import ComplementBand97x23464
import ComplementBand97x24488
import ComplementBand97x25512
import ComplementBand97x26536
import ComplementBand97x27560
import ComplementBand97x28584
import ComplementBand97x29608
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through97to237470 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 15681≤q) (hi : q<237473) : ExcludesPrime (97*q) := by
  by_cases l15681 : q<23873
  · exact exclusion97x1960 prime mod (by omega) l15681
  by_cases l23873 : q<32065
  · exact exclusion97x2984 prime mod (by omega) l23873
  by_cases l32065 : q<40257
  · exact exclusion97x4008 prime mod (by omega) l32065
  by_cases l40257 : q<48449
  · exact exclusion97x5032 prime mod (by omega) l40257
  by_cases l48449 : q<56641
  · exact exclusion97x6056 prime mod (by omega) l48449
  by_cases l56641 : q<64833
  · exact exclusion97x7080 prime mod (by omega) l56641
  by_cases l64833 : q<73025
  · exact exclusion97x8104 prime mod (by omega) l64833
  by_cases l73025 : q<81217
  · exact exclusion97x9128 prime mod (by omega) l73025
  by_cases l81217 : q<89409
  · exact exclusion97x10152 prime mod (by omega) l81217
  by_cases l89409 : q<97601
  · exact exclusion97x11176 prime mod (by omega) l89409
  by_cases l97601 : q<105793
  · exact exclusion97x12200 prime mod (by omega) l97601
  by_cases l105793 : q<113985
  · exact exclusion97x13224 prime mod (by omega) l105793
  by_cases l113985 : q<122177
  · exact exclusion97x14248 prime mod (by omega) l113985
  by_cases l122177 : q<130369
  · exact exclusion97x15272 prime mod (by omega) l122177
  by_cases l130369 : q<138561
  · exact exclusion97x16296 prime mod (by omega) l130369
  by_cases l138561 : q<146753
  · exact exclusion97x17320 prime mod (by omega) l138561
  by_cases l146753 : q<154945
  · exact exclusion97x18344 prime mod (by omega) l146753
  by_cases l154945 : q<163137
  · exact exclusion97x19368 prime mod (by omega) l154945
  by_cases l163137 : q<171329
  · exact exclusion97x20392 prime mod (by omega) l163137
  by_cases l171329 : q<179521
  · exact exclusion97x21416 prime mod (by omega) l171329
  by_cases l179521 : q<187713
  · exact exclusion97x22440 prime mod (by omega) l179521
  by_cases l187713 : q<195905
  · exact exclusion97x23464 prime mod (by omega) l187713
  by_cases l195905 : q<204097
  · exact exclusion97x24488 prime mod (by omega) l195905
  by_cases l204097 : q<212289
  · exact exclusion97x25512 prime mod (by omega) l204097
  by_cases l212289 : q<220481
  · exact exclusion97x26536 prime mod (by omega) l212289
  by_cases l220481 : q<228673
  · exact exclusion97x27560 prime mod (by omega) l220481
  by_cases l228673 : q<236865
  · exact exclusion97x28584 prime mod (by omega) l228673
  exact exclusion97x29608 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
