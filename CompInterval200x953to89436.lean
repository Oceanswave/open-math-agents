import ComplementBand953x200
import ComplementBand953x1224
import ComplementBand953x2248
import ComplementBand953x3272
import ComplementBand953x4296
import ComplementBand953x5320
import ComplementBand953x6344
import ComplementBand953x7368
import ComplementBand953x8392
import ComplementBand953x9416
import ComplementBand953x10440
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through953to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1601≤q) (hi : q<89441) : ExcludesPrime (953*q) := by
  by_cases l1601 : q<9793
  · exact exclusion953x200 prime mod (by omega) l1601
  by_cases l9793 : q<17985
  · exact exclusion953x1224 prime mod (by omega) l9793
  by_cases l17985 : q<26177
  · exact exclusion953x2248 prime mod (by omega) l17985
  by_cases l26177 : q<34369
  · exact exclusion953x3272 prime mod (by omega) l26177
  by_cases l34369 : q<42561
  · exact exclusion953x4296 prime mod (by omega) l34369
  by_cases l42561 : q<50753
  · exact exclusion953x5320 prime mod (by omega) l42561
  by_cases l50753 : q<58945
  · exact exclusion953x6344 prime mod (by omega) l50753
  by_cases l58945 : q<67137
  · exact exclusion953x7368 prime mod (by omega) l58945
  by_cases l67137 : q<75329
  · exact exclusion953x8392 prime mod (by omega) l67137
  by_cases l75329 : q<83521
  · exact exclusion953x9416 prime mod (by omega) l75329
  exact exclusion953x10440 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
