import ComplementBand41x171340q256
import ComplementBand41x171596q256
import ComplementBand41x171852q256
import ComplementBand41x172108q256
import ComplementBand41x172364q256
import ComplementBand41x172620q256
import ComplementBand41x172876q256
import ComplementBand41x173132q256
import ComplementBand41x173388q256
import ComplementBand41x173644q256
import ComplementBand41x173900q256
import ComplementBand41x174156q256
import ComplementBand41x174412q256
import ComplementBand41x174668q256
import ComplementBand41x174924q256
import ComplementBand41x175180q256
import ComplementBand41x175436q256
import ComplementBand41x175692q256
import ComplementBand41x175948q256
import ComplementBand41x176204q256
import ComplementBand41x176460q256
import ComplementBand41x176716q256
import ComplementBand41x176972q256
import ComplementBand41x177228q256
import ComplementBand41x177484q256
import ComplementBand41x177740q256
import ComplementBand41x177996q256
import ComplementBand41x178252q256
import ComplementBand41x178508q256
import ComplementBand41x178764q256
import ComplementBand41x179020q256
import ComplementBand41x179276q256
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to1436256 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1370721≤q) (hi : q<1436257) : ExcludesPrime (41*q) := by
  by_cases l1370721 : q<1372769
  · exact exclusion41x171340q256 prime mod (by omega) l1370721
  by_cases l1372769 : q<1374817
  · exact exclusion41x171596q256 prime mod (by omega) l1372769
  by_cases l1374817 : q<1376865
  · exact exclusion41x171852q256 prime mod (by omega) l1374817
  by_cases l1376865 : q<1378913
  · exact exclusion41x172108q256 prime mod (by omega) l1376865
  by_cases l1378913 : q<1380961
  · exact exclusion41x172364q256 prime mod (by omega) l1378913
  by_cases l1380961 : q<1383009
  · exact exclusion41x172620q256 prime mod (by omega) l1380961
  by_cases l1383009 : q<1385057
  · exact exclusion41x172876q256 prime mod (by omega) l1383009
  by_cases l1385057 : q<1387105
  · exact exclusion41x173132q256 prime mod (by omega) l1385057
  by_cases l1387105 : q<1389153
  · exact exclusion41x173388q256 prime mod (by omega) l1387105
  by_cases l1389153 : q<1391201
  · exact exclusion41x173644q256 prime mod (by omega) l1389153
  by_cases l1391201 : q<1393249
  · exact exclusion41x173900q256 prime mod (by omega) l1391201
  by_cases l1393249 : q<1395297
  · exact exclusion41x174156q256 prime mod (by omega) l1393249
  by_cases l1395297 : q<1397345
  · exact exclusion41x174412q256 prime mod (by omega) l1395297
  by_cases l1397345 : q<1399393
  · exact exclusion41x174668q256 prime mod (by omega) l1397345
  by_cases l1399393 : q<1401441
  · exact exclusion41x174924q256 prime mod (by omega) l1399393
  by_cases l1401441 : q<1403489
  · exact exclusion41x175180q256 prime mod (by omega) l1401441
  by_cases l1403489 : q<1405537
  · exact exclusion41x175436q256 prime mod (by omega) l1403489
  by_cases l1405537 : q<1407585
  · exact exclusion41x175692q256 prime mod (by omega) l1405537
  by_cases l1407585 : q<1409633
  · exact exclusion41x175948q256 prime mod (by omega) l1407585
  by_cases l1409633 : q<1411681
  · exact exclusion41x176204q256 prime mod (by omega) l1409633
  by_cases l1411681 : q<1413729
  · exact exclusion41x176460q256 prime mod (by omega) l1411681
  by_cases l1413729 : q<1415777
  · exact exclusion41x176716q256 prime mod (by omega) l1413729
  by_cases l1415777 : q<1417825
  · exact exclusion41x176972q256 prime mod (by omega) l1415777
  by_cases l1417825 : q<1419873
  · exact exclusion41x177228q256 prime mod (by omega) l1417825
  by_cases l1419873 : q<1421921
  · exact exclusion41x177484q256 prime mod (by omega) l1419873
  by_cases l1421921 : q<1423969
  · exact exclusion41x177740q256 prime mod (by omega) l1421921
  by_cases l1423969 : q<1426017
  · exact exclusion41x177996q256 prime mod (by omega) l1423969
  by_cases l1426017 : q<1428065
  · exact exclusion41x178252q256 prime mod (by omega) l1426017
  by_cases l1428065 : q<1430113
  · exact exclusion41x178508q256 prime mod (by omega) l1428065
  by_cases l1430113 : q<1432161
  · exact exclusion41x178764q256 prime mod (by omega) l1430113
  by_cases l1432161 : q<1434209
  · exact exclusion41x179020q256 prime mod (by omega) l1432161
  exact exclusion41x179276q256 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
