import ComplementBand17x160211q256
import ComplementBand17x160467q256
import ComplementBand17x160723q256
import ComplementBand17x160979q256
import ComplementBand17x161235q256
import ComplementBand17x161491q256
import ComplementBand17x161747q256
import ComplementBand17x162003q256
import ComplementBand17x162259q256
import ComplementBand17x162515q256
import ComplementBand17x162771q256
import ComplementBand17x163027q256
import ComplementBand17x163283q256
import ComplementBand17x163539q256
import ComplementBand17x163795q256
import ComplementBand17x164051q256
import ComplementBand17x164307q256
import ComplementBand17x164563q256
import ComplementBand17x164819q256
import ComplementBand17x165075q256
import ComplementBand17x165331q256
import ComplementBand17x165587q256
import ComplementBand17x165843q256
import ComplementBand17x166099q256
import ComplementBand17x166355q256
import ComplementBand17x166611q256
import ComplementBand17x166867q256
import ComplementBand17x167123q256
import ComplementBand17x167379q256
import ComplementBand17x167635q256
import ComplementBand17x167891q256
import ComplementBand17x168147q256
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to1347224 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1281689≤q) (hi : q<1347225) : ExcludesPrime (17*q) := by
  by_cases l1281689 : q<1283737
  · exact exclusion17x160211q256 prime mod (by omega) l1281689
  by_cases l1283737 : q<1285785
  · exact exclusion17x160467q256 prime mod (by omega) l1283737
  by_cases l1285785 : q<1287833
  · exact exclusion17x160723q256 prime mod (by omega) l1285785
  by_cases l1287833 : q<1289881
  · exact exclusion17x160979q256 prime mod (by omega) l1287833
  by_cases l1289881 : q<1291929
  · exact exclusion17x161235q256 prime mod (by omega) l1289881
  by_cases l1291929 : q<1293977
  · exact exclusion17x161491q256 prime mod (by omega) l1291929
  by_cases l1293977 : q<1296025
  · exact exclusion17x161747q256 prime mod (by omega) l1293977
  by_cases l1296025 : q<1298073
  · exact exclusion17x162003q256 prime mod (by omega) l1296025
  by_cases l1298073 : q<1300121
  · exact exclusion17x162259q256 prime mod (by omega) l1298073
  by_cases l1300121 : q<1302169
  · exact exclusion17x162515q256 prime mod (by omega) l1300121
  by_cases l1302169 : q<1304217
  · exact exclusion17x162771q256 prime mod (by omega) l1302169
  by_cases l1304217 : q<1306265
  · exact exclusion17x163027q256 prime mod (by omega) l1304217
  by_cases l1306265 : q<1308313
  · exact exclusion17x163283q256 prime mod (by omega) l1306265
  by_cases l1308313 : q<1310361
  · exact exclusion17x163539q256 prime mod (by omega) l1308313
  by_cases l1310361 : q<1312409
  · exact exclusion17x163795q256 prime mod (by omega) l1310361
  by_cases l1312409 : q<1314457
  · exact exclusion17x164051q256 prime mod (by omega) l1312409
  by_cases l1314457 : q<1316505
  · exact exclusion17x164307q256 prime mod (by omega) l1314457
  by_cases l1316505 : q<1318553
  · exact exclusion17x164563q256 prime mod (by omega) l1316505
  by_cases l1318553 : q<1320601
  · exact exclusion17x164819q256 prime mod (by omega) l1318553
  by_cases l1320601 : q<1322649
  · exact exclusion17x165075q256 prime mod (by omega) l1320601
  by_cases l1322649 : q<1324697
  · exact exclusion17x165331q256 prime mod (by omega) l1322649
  by_cases l1324697 : q<1326745
  · exact exclusion17x165587q256 prime mod (by omega) l1324697
  by_cases l1326745 : q<1328793
  · exact exclusion17x165843q256 prime mod (by omega) l1326745
  by_cases l1328793 : q<1330841
  · exact exclusion17x166099q256 prime mod (by omega) l1328793
  by_cases l1330841 : q<1332889
  · exact exclusion17x166355q256 prime mod (by omega) l1330841
  by_cases l1332889 : q<1334937
  · exact exclusion17x166611q256 prime mod (by omega) l1332889
  by_cases l1334937 : q<1336985
  · exact exclusion17x166867q256 prime mod (by omega) l1334937
  by_cases l1336985 : q<1339033
  · exact exclusion17x167123q256 prime mod (by omega) l1336985
  by_cases l1339033 : q<1341081
  · exact exclusion17x167379q256 prime mod (by omega) l1339033
  by_cases l1341081 : q<1343129
  · exact exclusion17x167635q256 prime mod (by omega) l1341081
  by_cases l1343129 : q<1345177
  · exact exclusion17x167891q256 prime mod (by omega) l1343129
  exact exclusion17x168147q256 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
