import PairBand17x11180
import PairBand17x11276
import PairBand17x11372
import PairBand17x11468
import PairBand17x11564
import PairBand17x11660
import PairBand17x11756
import PairBand17x11852
import PairBand17x11948
import PairBand17x12044
import PairBand17x12140
import PairBand17x12236
import PairBand17x12332
import PairBand17x12428
namespace PowerfulEuclid.PrimeFactorBound
theorem through17to100000 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 89441≤q) (hi : q<100001) : Excludes 5687575723 (17*q) := by
  by_cases l89441 : q<90209
  · exact exclusion17x11180 prime mod (by omega) l89441
  by_cases l90209 : q<90977
  · exact exclusion17x11276 prime mod (by omega) l90209
  by_cases l90977 : q<91745
  · exact exclusion17x11372 prime mod (by omega) l90977
  by_cases l91745 : q<92513
  · exact exclusion17x11468 prime mod (by omega) l91745
  by_cases l92513 : q<93281
  · exact exclusion17x11564 prime mod (by omega) l92513
  by_cases l93281 : q<94049
  · exact exclusion17x11660 prime mod (by omega) l93281
  by_cases l94049 : q<94817
  · exact exclusion17x11756 prime mod (by omega) l94049
  by_cases l94817 : q<95585
  · exact exclusion17x11852 prime mod (by omega) l94817
  by_cases l95585 : q<96353
  · exact exclusion17x11948 prime mod (by omega) l95585
  by_cases l96353 : q<97121
  · exact exclusion17x12044 prime mod (by omega) l96353
  by_cases l97121 : q<97889
  · exact exclusion17x12140 prime mod (by omega) l97121
  by_cases l97889 : q<98657
  · exact exclusion17x12236 prime mod (by omega) l97889
  by_cases l98657 : q<99425
  · exact exclusion17x12332 prime mod (by omega) l98657
  exact exclusion17x12428 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound
