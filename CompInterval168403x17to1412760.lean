import ComplementBand17x168403q256
import ComplementBand17x168659q256
import ComplementBand17x168915q256
import ComplementBand17x169171q256
import ComplementBand17x169427q256
import ComplementBand17x169683q256
import ComplementBand17x169939q256
import ComplementBand17x170195q256
import ComplementBand17x170451q256
import ComplementBand17x170707q256
import ComplementBand17x170963q256
import ComplementBand17x171219q256
import ComplementBand17x171475q256
import ComplementBand17x171731q256
import ComplementBand17x171987q256
import ComplementBand17x172243q256
import ComplementBand17x172499q256
import ComplementBand17x172755q256
import ComplementBand17x173011q256
import ComplementBand17x173267q256
import ComplementBand17x173523q256
import ComplementBand17x173779q256
import ComplementBand17x174035q256
import ComplementBand17x174291q256
import ComplementBand17x174547q256
import ComplementBand17x174803q256
import ComplementBand17x175059q256
import ComplementBand17x175315q256
import ComplementBand17x175571q256
import ComplementBand17x175827q256
import ComplementBand17x176083q256
import ComplementBand17x176339q256
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to1412760 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1347225≤q) (hi : q<1412761) : ExcludesPrime (17*q) := by
  by_cases l1347225 : q<1349273
  · exact exclusion17x168403q256 prime mod (by omega) l1347225
  by_cases l1349273 : q<1351321
  · exact exclusion17x168659q256 prime mod (by omega) l1349273
  by_cases l1351321 : q<1353369
  · exact exclusion17x168915q256 prime mod (by omega) l1351321
  by_cases l1353369 : q<1355417
  · exact exclusion17x169171q256 prime mod (by omega) l1353369
  by_cases l1355417 : q<1357465
  · exact exclusion17x169427q256 prime mod (by omega) l1355417
  by_cases l1357465 : q<1359513
  · exact exclusion17x169683q256 prime mod (by omega) l1357465
  by_cases l1359513 : q<1361561
  · exact exclusion17x169939q256 prime mod (by omega) l1359513
  by_cases l1361561 : q<1363609
  · exact exclusion17x170195q256 prime mod (by omega) l1361561
  by_cases l1363609 : q<1365657
  · exact exclusion17x170451q256 prime mod (by omega) l1363609
  by_cases l1365657 : q<1367705
  · exact exclusion17x170707q256 prime mod (by omega) l1365657
  by_cases l1367705 : q<1369753
  · exact exclusion17x170963q256 prime mod (by omega) l1367705
  by_cases l1369753 : q<1371801
  · exact exclusion17x171219q256 prime mod (by omega) l1369753
  by_cases l1371801 : q<1373849
  · exact exclusion17x171475q256 prime mod (by omega) l1371801
  by_cases l1373849 : q<1375897
  · exact exclusion17x171731q256 prime mod (by omega) l1373849
  by_cases l1375897 : q<1377945
  · exact exclusion17x171987q256 prime mod (by omega) l1375897
  by_cases l1377945 : q<1379993
  · exact exclusion17x172243q256 prime mod (by omega) l1377945
  by_cases l1379993 : q<1382041
  · exact exclusion17x172499q256 prime mod (by omega) l1379993
  by_cases l1382041 : q<1384089
  · exact exclusion17x172755q256 prime mod (by omega) l1382041
  by_cases l1384089 : q<1386137
  · exact exclusion17x173011q256 prime mod (by omega) l1384089
  by_cases l1386137 : q<1388185
  · exact exclusion17x173267q256 prime mod (by omega) l1386137
  by_cases l1388185 : q<1390233
  · exact exclusion17x173523q256 prime mod (by omega) l1388185
  by_cases l1390233 : q<1392281
  · exact exclusion17x173779q256 prime mod (by omega) l1390233
  by_cases l1392281 : q<1394329
  · exact exclusion17x174035q256 prime mod (by omega) l1392281
  by_cases l1394329 : q<1396377
  · exact exclusion17x174291q256 prime mod (by omega) l1394329
  by_cases l1396377 : q<1398425
  · exact exclusion17x174547q256 prime mod (by omega) l1396377
  by_cases l1398425 : q<1400473
  · exact exclusion17x174803q256 prime mod (by omega) l1398425
  by_cases l1400473 : q<1402521
  · exact exclusion17x175059q256 prime mod (by omega) l1400473
  by_cases l1402521 : q<1404569
  · exact exclusion17x175315q256 prime mod (by omega) l1402521
  by_cases l1404569 : q<1406617
  · exact exclusion17x175571q256 prime mod (by omega) l1404569
  by_cases l1406617 : q<1408665
  · exact exclusion17x175827q256 prime mod (by omega) l1406617
  by_cases l1408665 : q<1410713
  · exact exclusion17x176083q256 prime mod (by omega) l1408665
  exact exclusion17x176339q256 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
