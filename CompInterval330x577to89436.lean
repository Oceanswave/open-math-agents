import ComplementBand577x330
import ComplementBand577x1354
import ComplementBand577x2378
import ComplementBand577x3402
import ComplementBand577x4426
import ComplementBand577x5450
import ComplementBand577x6474
import ComplementBand577x7498
import ComplementBand577x8522
import ComplementBand577x9546
import ComplementBand577x10570
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through577to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 2641≤q) (hi : q<89441) : ExcludesPrime (577*q) := by
  by_cases l2641 : q<10833
  · exact exclusion577x330 prime mod (by omega) l2641
  by_cases l10833 : q<19025
  · exact exclusion577x1354 prime mod (by omega) l10833
  by_cases l19025 : q<27217
  · exact exclusion577x2378 prime mod (by omega) l19025
  by_cases l27217 : q<35409
  · exact exclusion577x3402 prime mod (by omega) l27217
  by_cases l35409 : q<43601
  · exact exclusion577x4426 prime mod (by omega) l35409
  by_cases l43601 : q<51793
  · exact exclusion577x5450 prime mod (by omega) l43601
  by_cases l51793 : q<59985
  · exact exclusion577x6474 prime mod (by omega) l51793
  by_cases l59985 : q<68177
  · exact exclusion577x7498 prime mod (by omega) l59985
  by_cases l68177 : q<76369
  · exact exclusion577x8522 prime mod (by omega) l68177
  by_cases l76369 : q<84561
  · exact exclusion577x9546 prime mod (by omega) l76369
  exact exclusion577x10570 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
