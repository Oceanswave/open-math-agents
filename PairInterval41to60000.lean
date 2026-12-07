import PairBand41x4636
import PairBand41x4732
import PairBand41x4828
import PairBand41x4924
import PairBand41x5020
import PairBand41x5116
import PairBand41x5212
import PairBand41x5308
import PairBand41x5404
import PairBand41x5500
import PairBand41x5596
import PairBand41x5692
import PairBand41x5788
import PairBand41x5884
import PairBand41x5980
import PairBand41x6076
import PairBand41x6172
import PairBand41x6268
import PairBand41x6364
import PairBand41x6460
import PairBand41x6556
import PairBand41x6652
import PairBand41x6748
import PairBand41x6844
import PairBand41x6940
import PairBand41x7036
import PairBand41x7132
import PairBand41x7228
import PairBand41x7324
import PairBand41x7420
namespace PowerfulEuclid.PrimeFactorBound
theorem through41to60000 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 37089≤q) (hi : q<60001) : Excludes 5687575723 (41*q) := by
  by_cases l37089 : q<37857
  · exact exclusion41x4636 prime mod (by omega) l37089
  by_cases l37857 : q<38625
  · exact exclusion41x4732 prime mod (by omega) l37857
  by_cases l38625 : q<39393
  · exact exclusion41x4828 prime mod (by omega) l38625
  by_cases l39393 : q<40161
  · exact exclusion41x4924 prime mod (by omega) l39393
  by_cases l40161 : q<40929
  · exact exclusion41x5020 prime mod (by omega) l40161
  by_cases l40929 : q<41697
  · exact exclusion41x5116 prime mod (by omega) l40929
  by_cases l41697 : q<42465
  · exact exclusion41x5212 prime mod (by omega) l41697
  by_cases l42465 : q<43233
  · exact exclusion41x5308 prime mod (by omega) l42465
  by_cases l43233 : q<44001
  · exact exclusion41x5404 prime mod (by omega) l43233
  by_cases l44001 : q<44769
  · exact exclusion41x5500 prime mod (by omega) l44001
  by_cases l44769 : q<45537
  · exact exclusion41x5596 prime mod (by omega) l44769
  by_cases l45537 : q<46305
  · exact exclusion41x5692 prime mod (by omega) l45537
  by_cases l46305 : q<47073
  · exact exclusion41x5788 prime mod (by omega) l46305
  by_cases l47073 : q<47841
  · exact exclusion41x5884 prime mod (by omega) l47073
  by_cases l47841 : q<48609
  · exact exclusion41x5980 prime mod (by omega) l47841
  by_cases l48609 : q<49377
  · exact exclusion41x6076 prime mod (by omega) l48609
  by_cases l49377 : q<50145
  · exact exclusion41x6172 prime mod (by omega) l49377
  by_cases l50145 : q<50913
  · exact exclusion41x6268 prime mod (by omega) l50145
  by_cases l50913 : q<51681
  · exact exclusion41x6364 prime mod (by omega) l50913
  by_cases l51681 : q<52449
  · exact exclusion41x6460 prime mod (by omega) l51681
  by_cases l52449 : q<53217
  · exact exclusion41x6556 prime mod (by omega) l52449
  by_cases l53217 : q<53985
  · exact exclusion41x6652 prime mod (by omega) l53217
  by_cases l53985 : q<54753
  · exact exclusion41x6748 prime mod (by omega) l53985
  by_cases l54753 : q<55521
  · exact exclusion41x6844 prime mod (by omega) l54753
  by_cases l55521 : q<56289
  · exact exclusion41x6940 prime mod (by omega) l55521
  by_cases l56289 : q<57057
  · exact exclusion41x7036 prime mod (by omega) l56289
  by_cases l57057 : q<57825
  · exact exclusion41x7132 prime mod (by omega) l57057
  by_cases l57825 : q<58593
  · exact exclusion41x7228 prime mod (by omega) l57825
  by_cases l58593 : q<59361
  · exact exclusion41x7324 prime mod (by omega) l58593
  exact exclusion41x7420 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound
