import ComplementBand73x2604
import ComplementBand73x3628
import ComplementBand73x4652
import ComplementBand73x5676
import ComplementBand73x6700
import ComplementBand73x7724
import ComplementBand73x8748
import ComplementBand73x9772
import ComplementBand73x10796
import ComplementBand73x11820
import ComplementBand73x12844
import ComplementBand73x13868
import ComplementBand73x14892
import ComplementBand73x15916
import ComplementBand73x16940
import ComplementBand73x17964
import ComplementBand73x18988
import ComplementBand73x20012
import ComplementBand73x21036
import ComplementBand73x22060
import ComplementBand73x23084
import ComplementBand73x24108
import ComplementBand73x25132
import ComplementBand73x26156
import ComplementBand73x27180
import ComplementBand73x28204
import ComplementBand73x29228
import ComplementBand73x30252
import ComplementBand73x31276
import ComplementBand73x32300
import ComplementBand73x33324
import ComplementBand73x34348
import ComplementBand73x35372
import ComplementBand73x36396
import ComplementBand73x37420
import ComplementBand73x38444
import ComplementBand73x39468
import ComplementBand73x40492
import ComplementBand73x41516
import ComplementBand73x42540
import ComplementBand73x43564
import ComplementBand73x44588
import ComplementBand73x45612
import ComplementBand73x46636
import ComplementBand73x47660
import ComplementBand73x48684
import ComplementBand73x49708
import ComplementBand73x50732
import ComplementBand73x51756
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through73to417880 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 20833≤q) (hi : q<417881) : ExcludesPrime (73*q) := by
  by_cases l20833 : q<29025
  · exact exclusion73x2604 prime mod (by omega) l20833
  by_cases l29025 : q<37217
  · exact exclusion73x3628 prime mod (by omega) l29025
  by_cases l37217 : q<45409
  · exact exclusion73x4652 prime mod (by omega) l37217
  by_cases l45409 : q<53601
  · exact exclusion73x5676 prime mod (by omega) l45409
  by_cases l53601 : q<61793
  · exact exclusion73x6700 prime mod (by omega) l53601
  by_cases l61793 : q<69985
  · exact exclusion73x7724 prime mod (by omega) l61793
  by_cases l69985 : q<78177
  · exact exclusion73x8748 prime mod (by omega) l69985
  by_cases l78177 : q<86369
  · exact exclusion73x9772 prime mod (by omega) l78177
  by_cases l86369 : q<94561
  · exact exclusion73x10796 prime mod (by omega) l86369
  by_cases l94561 : q<102753
  · exact exclusion73x11820 prime mod (by omega) l94561
  by_cases l102753 : q<110945
  · exact exclusion73x12844 prime mod (by omega) l102753
  by_cases l110945 : q<119137
  · exact exclusion73x13868 prime mod (by omega) l110945
  by_cases l119137 : q<127329
  · exact exclusion73x14892 prime mod (by omega) l119137
  by_cases l127329 : q<135521
  · exact exclusion73x15916 prime mod (by omega) l127329
  by_cases l135521 : q<143713
  · exact exclusion73x16940 prime mod (by omega) l135521
  by_cases l143713 : q<151905
  · exact exclusion73x17964 prime mod (by omega) l143713
  by_cases l151905 : q<160097
  · exact exclusion73x18988 prime mod (by omega) l151905
  by_cases l160097 : q<168289
  · exact exclusion73x20012 prime mod (by omega) l160097
  by_cases l168289 : q<176481
  · exact exclusion73x21036 prime mod (by omega) l168289
  by_cases l176481 : q<184673
  · exact exclusion73x22060 prime mod (by omega) l176481
  by_cases l184673 : q<192865
  · exact exclusion73x23084 prime mod (by omega) l184673
  by_cases l192865 : q<201057
  · exact exclusion73x24108 prime mod (by omega) l192865
  by_cases l201057 : q<209249
  · exact exclusion73x25132 prime mod (by omega) l201057
  by_cases l209249 : q<217441
  · exact exclusion73x26156 prime mod (by omega) l209249
  by_cases l217441 : q<225633
  · exact exclusion73x27180 prime mod (by omega) l217441
  by_cases l225633 : q<233825
  · exact exclusion73x28204 prime mod (by omega) l225633
  by_cases l233825 : q<242017
  · exact exclusion73x29228 prime mod (by omega) l233825
  by_cases l242017 : q<250209
  · exact exclusion73x30252 prime mod (by omega) l242017
  by_cases l250209 : q<258401
  · exact exclusion73x31276 prime mod (by omega) l250209
  by_cases l258401 : q<266593
  · exact exclusion73x32300 prime mod (by omega) l258401
  by_cases l266593 : q<274785
  · exact exclusion73x33324 prime mod (by omega) l266593
  by_cases l274785 : q<282977
  · exact exclusion73x34348 prime mod (by omega) l274785
  by_cases l282977 : q<291169
  · exact exclusion73x35372 prime mod (by omega) l282977
  by_cases l291169 : q<299361
  · exact exclusion73x36396 prime mod (by omega) l291169
  by_cases l299361 : q<307553
  · exact exclusion73x37420 prime mod (by omega) l299361
  by_cases l307553 : q<315745
  · exact exclusion73x38444 prime mod (by omega) l307553
  by_cases l315745 : q<323937
  · exact exclusion73x39468 prime mod (by omega) l315745
  by_cases l323937 : q<332129
  · exact exclusion73x40492 prime mod (by omega) l323937
  by_cases l332129 : q<340321
  · exact exclusion73x41516 prime mod (by omega) l332129
  by_cases l340321 : q<348513
  · exact exclusion73x42540 prime mod (by omega) l340321
  by_cases l348513 : q<356705
  · exact exclusion73x43564 prime mod (by omega) l348513
  by_cases l356705 : q<364897
  · exact exclusion73x44588 prime mod (by omega) l356705
  by_cases l364897 : q<373089
  · exact exclusion73x45612 prime mod (by omega) l364897
  by_cases l373089 : q<381281
  · exact exclusion73x46636 prime mod (by omega) l373089
  by_cases l381281 : q<389473
  · exact exclusion73x47660 prime mod (by omega) l381281
  by_cases l389473 : q<397665
  · exact exclusion73x48684 prime mod (by omega) l389473
  by_cases l397665 : q<405857
  · exact exclusion73x49708 prime mod (by omega) l397665
  by_cases l405857 : q<414049
  · exact exclusion73x50732 prime mod (by omega) l405857
  exact exclusion73x51756 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
