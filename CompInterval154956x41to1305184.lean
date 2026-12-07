import ComplementBand41x154956q256
import ComplementBand41x155212q256
import ComplementBand41x155468q256
import ComplementBand41x155724q256
import ComplementBand41x155980q256
import ComplementBand41x156236q256
import ComplementBand41x156492q256
import ComplementBand41x156748q256
import ComplementBand41x157004q256
import ComplementBand41x157260q256
import ComplementBand41x157516q256
import ComplementBand41x157772q256
import ComplementBand41x158028q256
import ComplementBand41x158284q256
import ComplementBand41x158540q256
import ComplementBand41x158796q256
import ComplementBand41x159052q256
import ComplementBand41x159308q256
import ComplementBand41x159564q256
import ComplementBand41x159820q256
import ComplementBand41x160076q256
import ComplementBand41x160332q256
import ComplementBand41x160588q256
import ComplementBand41x160844q256
import ComplementBand41x161100q256
import ComplementBand41x161356q256
import ComplementBand41x161612q256
import ComplementBand41x161868q256
import ComplementBand41x162124q256
import ComplementBand41x162380q256
import ComplementBand41x162636q256
import ComplementBand41x162892q256
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to1305184 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1239649≤q) (hi : q<1305185) : ExcludesPrime (41*q) := by
  by_cases l1239649 : q<1241697
  · exact exclusion41x154956q256 prime mod (by omega) l1239649
  by_cases l1241697 : q<1243745
  · exact exclusion41x155212q256 prime mod (by omega) l1241697
  by_cases l1243745 : q<1245793
  · exact exclusion41x155468q256 prime mod (by omega) l1243745
  by_cases l1245793 : q<1247841
  · exact exclusion41x155724q256 prime mod (by omega) l1245793
  by_cases l1247841 : q<1249889
  · exact exclusion41x155980q256 prime mod (by omega) l1247841
  by_cases l1249889 : q<1251937
  · exact exclusion41x156236q256 prime mod (by omega) l1249889
  by_cases l1251937 : q<1253985
  · exact exclusion41x156492q256 prime mod (by omega) l1251937
  by_cases l1253985 : q<1256033
  · exact exclusion41x156748q256 prime mod (by omega) l1253985
  by_cases l1256033 : q<1258081
  · exact exclusion41x157004q256 prime mod (by omega) l1256033
  by_cases l1258081 : q<1260129
  · exact exclusion41x157260q256 prime mod (by omega) l1258081
  by_cases l1260129 : q<1262177
  · exact exclusion41x157516q256 prime mod (by omega) l1260129
  by_cases l1262177 : q<1264225
  · exact exclusion41x157772q256 prime mod (by omega) l1262177
  by_cases l1264225 : q<1266273
  · exact exclusion41x158028q256 prime mod (by omega) l1264225
  by_cases l1266273 : q<1268321
  · exact exclusion41x158284q256 prime mod (by omega) l1266273
  by_cases l1268321 : q<1270369
  · exact exclusion41x158540q256 prime mod (by omega) l1268321
  by_cases l1270369 : q<1272417
  · exact exclusion41x158796q256 prime mod (by omega) l1270369
  by_cases l1272417 : q<1274465
  · exact exclusion41x159052q256 prime mod (by omega) l1272417
  by_cases l1274465 : q<1276513
  · exact exclusion41x159308q256 prime mod (by omega) l1274465
  by_cases l1276513 : q<1278561
  · exact exclusion41x159564q256 prime mod (by omega) l1276513
  by_cases l1278561 : q<1280609
  · exact exclusion41x159820q256 prime mod (by omega) l1278561
  by_cases l1280609 : q<1282657
  · exact exclusion41x160076q256 prime mod (by omega) l1280609
  by_cases l1282657 : q<1284705
  · exact exclusion41x160332q256 prime mod (by omega) l1282657
  by_cases l1284705 : q<1286753
  · exact exclusion41x160588q256 prime mod (by omega) l1284705
  by_cases l1286753 : q<1288801
  · exact exclusion41x160844q256 prime mod (by omega) l1286753
  by_cases l1288801 : q<1290849
  · exact exclusion41x161100q256 prime mod (by omega) l1288801
  by_cases l1290849 : q<1292897
  · exact exclusion41x161356q256 prime mod (by omega) l1290849
  by_cases l1292897 : q<1294945
  · exact exclusion41x161612q256 prime mod (by omega) l1292897
  by_cases l1294945 : q<1296993
  · exact exclusion41x161868q256 prime mod (by omega) l1294945
  by_cases l1296993 : q<1299041
  · exact exclusion41x162124q256 prime mod (by omega) l1296993
  by_cases l1299041 : q<1301089
  · exact exclusion41x162380q256 prime mod (by omega) l1299041
  by_cases l1301089 : q<1303137
  · exact exclusion41x162636q256 prime mod (by omega) l1301089
  exact exclusion41x162892q256 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
