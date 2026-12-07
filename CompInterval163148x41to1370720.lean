import ComplementBand41x163148q256
import ComplementBand41x163404q256
import ComplementBand41x163660q256
import ComplementBand41x163916q256
import ComplementBand41x164172q256
import ComplementBand41x164428q256
import ComplementBand41x164684q256
import ComplementBand41x164940q256
import ComplementBand41x165196q256
import ComplementBand41x165452q256
import ComplementBand41x165708q256
import ComplementBand41x165964q256
import ComplementBand41x166220q256
import ComplementBand41x166476q256
import ComplementBand41x166732q256
import ComplementBand41x166988q256
import ComplementBand41x167244q256
import ComplementBand41x167500q256
import ComplementBand41x167756q256
import ComplementBand41x168012q256
import ComplementBand41x168268q256
import ComplementBand41x168524q256
import ComplementBand41x168780q256
import ComplementBand41x169036q256
import ComplementBand41x169292q256
import ComplementBand41x169548q256
import ComplementBand41x169804q256
import ComplementBand41x170060q256
import ComplementBand41x170316q256
import ComplementBand41x170572q256
import ComplementBand41x170828q256
import ComplementBand41x171084q256
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to1370720 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1305185≤q) (hi : q<1370721) : ExcludesPrime (41*q) := by
  by_cases l1305185 : q<1307233
  · exact exclusion41x163148q256 prime mod (by omega) l1305185
  by_cases l1307233 : q<1309281
  · exact exclusion41x163404q256 prime mod (by omega) l1307233
  by_cases l1309281 : q<1311329
  · exact exclusion41x163660q256 prime mod (by omega) l1309281
  by_cases l1311329 : q<1313377
  · exact exclusion41x163916q256 prime mod (by omega) l1311329
  by_cases l1313377 : q<1315425
  · exact exclusion41x164172q256 prime mod (by omega) l1313377
  by_cases l1315425 : q<1317473
  · exact exclusion41x164428q256 prime mod (by omega) l1315425
  by_cases l1317473 : q<1319521
  · exact exclusion41x164684q256 prime mod (by omega) l1317473
  by_cases l1319521 : q<1321569
  · exact exclusion41x164940q256 prime mod (by omega) l1319521
  by_cases l1321569 : q<1323617
  · exact exclusion41x165196q256 prime mod (by omega) l1321569
  by_cases l1323617 : q<1325665
  · exact exclusion41x165452q256 prime mod (by omega) l1323617
  by_cases l1325665 : q<1327713
  · exact exclusion41x165708q256 prime mod (by omega) l1325665
  by_cases l1327713 : q<1329761
  · exact exclusion41x165964q256 prime mod (by omega) l1327713
  by_cases l1329761 : q<1331809
  · exact exclusion41x166220q256 prime mod (by omega) l1329761
  by_cases l1331809 : q<1333857
  · exact exclusion41x166476q256 prime mod (by omega) l1331809
  by_cases l1333857 : q<1335905
  · exact exclusion41x166732q256 prime mod (by omega) l1333857
  by_cases l1335905 : q<1337953
  · exact exclusion41x166988q256 prime mod (by omega) l1335905
  by_cases l1337953 : q<1340001
  · exact exclusion41x167244q256 prime mod (by omega) l1337953
  by_cases l1340001 : q<1342049
  · exact exclusion41x167500q256 prime mod (by omega) l1340001
  by_cases l1342049 : q<1344097
  · exact exclusion41x167756q256 prime mod (by omega) l1342049
  by_cases l1344097 : q<1346145
  · exact exclusion41x168012q256 prime mod (by omega) l1344097
  by_cases l1346145 : q<1348193
  · exact exclusion41x168268q256 prime mod (by omega) l1346145
  by_cases l1348193 : q<1350241
  · exact exclusion41x168524q256 prime mod (by omega) l1348193
  by_cases l1350241 : q<1352289
  · exact exclusion41x168780q256 prime mod (by omega) l1350241
  by_cases l1352289 : q<1354337
  · exact exclusion41x169036q256 prime mod (by omega) l1352289
  by_cases l1354337 : q<1356385
  · exact exclusion41x169292q256 prime mod (by omega) l1354337
  by_cases l1356385 : q<1358433
  · exact exclusion41x169548q256 prime mod (by omega) l1356385
  by_cases l1358433 : q<1360481
  · exact exclusion41x169804q256 prime mod (by omega) l1358433
  by_cases l1360481 : q<1362529
  · exact exclusion41x170060q256 prime mod (by omega) l1360481
  by_cases l1362529 : q<1364577
  · exact exclusion41x170316q256 prime mod (by omega) l1362529
  by_cases l1364577 : q<1366625
  · exact exclusion41x170572q256 prime mod (by omega) l1364577
  by_cases l1366625 : q<1368673
  · exact exclusion41x170828q256 prime mod (by omega) l1366625
  exact exclusion41x171084q256 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
