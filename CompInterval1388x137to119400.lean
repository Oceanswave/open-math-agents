import ComplementBand137x1388
import ComplementBand137x2412
import ComplementBand137x3436
import ComplementBand137x4460
import ComplementBand137x5484
import ComplementBand137x6508
import ComplementBand137x7532
import ComplementBand137x8556
import ComplementBand137x9580
import ComplementBand137x10604
import ComplementBand137x11628
import ComplementBand137x12652
import ComplementBand137x13676
import ComplementBand137x14700
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through137to119400 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 11105≤q) (hi : q<119401) : ExcludesPrime (137*q) := by
  by_cases l11105 : q<19297
  · exact exclusion137x1388 prime mod (by omega) l11105
  by_cases l19297 : q<27489
  · exact exclusion137x2412 prime mod (by omega) l19297
  by_cases l27489 : q<35681
  · exact exclusion137x3436 prime mod (by omega) l27489
  by_cases l35681 : q<43873
  · exact exclusion137x4460 prime mod (by omega) l35681
  by_cases l43873 : q<52065
  · exact exclusion137x5484 prime mod (by omega) l43873
  by_cases l52065 : q<60257
  · exact exclusion137x6508 prime mod (by omega) l52065
  by_cases l60257 : q<68449
  · exact exclusion137x7532 prime mod (by omega) l60257
  by_cases l68449 : q<76641
  · exact exclusion137x8556 prime mod (by omega) l68449
  by_cases l76641 : q<84833
  · exact exclusion137x9580 prime mod (by omega) l76641
  by_cases l84833 : q<93025
  · exact exclusion137x10604 prime mod (by omega) l84833
  by_cases l93025 : q<101217
  · exact exclusion137x11628 prime mod (by omega) l93025
  by_cases l101217 : q<109409
  · exact exclusion137x12652 prime mod (by omega) l101217
  by_cases l109409 : q<117601
  · exact exclusion137x13676 prime mod (by omega) l109409
  exact exclusion137x14700 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
