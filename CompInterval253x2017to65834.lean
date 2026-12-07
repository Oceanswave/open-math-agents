import ComplementBand2017x253
import ComplementBand2017x1277
import ComplementBand2017x2301
import ComplementBand2017x3325
import ComplementBand2017x4349
import ComplementBand2017x5373
import ComplementBand2017x6397
import ComplementBand2017x7421
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through2017to65834 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 2025≤q) (hi : q<65841) : ExcludesPrime (2017*q) := by
  by_cases l2025 : q<10217
  · exact exclusion2017x253 prime mod (by omega) l2025
  by_cases l10217 : q<18409
  · exact exclusion2017x1277 prime mod (by omega) l10217
  by_cases l18409 : q<26601
  · exact exclusion2017x2301 prime mod (by omega) l18409
  by_cases l26601 : q<34793
  · exact exclusion2017x3325 prime mod (by omega) l26601
  by_cases l34793 : q<42985
  · exact exclusion2017x4349 prime mod (by omega) l34793
  by_cases l42985 : q<51177
  · exact exclusion2017x5373 prime mod (by omega) l42985
  by_cases l51177 : q<59369
  · exact exclusion2017x6397 prime mod (by omega) l51177
  exact exclusion2017x7421 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
