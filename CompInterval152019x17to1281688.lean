import ComplementBand17x152019q256
import ComplementBand17x152275q256
import ComplementBand17x152531q256
import ComplementBand17x152787q256
import ComplementBand17x153043q256
import ComplementBand17x153299q256
import ComplementBand17x153555q256
import ComplementBand17x153811q256
import ComplementBand17x154067q256
import ComplementBand17x154323q256
import ComplementBand17x154579q256
import ComplementBand17x154835q256
import ComplementBand17x155091q256
import ComplementBand17x155347q256
import ComplementBand17x155603q256
import ComplementBand17x155859q256
import ComplementBand17x156115q256
import ComplementBand17x156371q256
import ComplementBand17x156627q256
import ComplementBand17x156883q256
import ComplementBand17x157139q256
import ComplementBand17x157395q256
import ComplementBand17x157651q256
import ComplementBand17x157907q256
import ComplementBand17x158163q256
import ComplementBand17x158419q256
import ComplementBand17x158675q256
import ComplementBand17x158931q256
import ComplementBand17x159187q256
import ComplementBand17x159443q256
import ComplementBand17x159699q256
import ComplementBand17x159955q256
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to1281688 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1216153≤q) (hi : q<1281689) : ExcludesPrime (17*q) := by
  by_cases l1216153 : q<1218201
  · exact exclusion17x152019q256 prime mod (by omega) l1216153
  by_cases l1218201 : q<1220249
  · exact exclusion17x152275q256 prime mod (by omega) l1218201
  by_cases l1220249 : q<1222297
  · exact exclusion17x152531q256 prime mod (by omega) l1220249
  by_cases l1222297 : q<1224345
  · exact exclusion17x152787q256 prime mod (by omega) l1222297
  by_cases l1224345 : q<1226393
  · exact exclusion17x153043q256 prime mod (by omega) l1224345
  by_cases l1226393 : q<1228441
  · exact exclusion17x153299q256 prime mod (by omega) l1226393
  by_cases l1228441 : q<1230489
  · exact exclusion17x153555q256 prime mod (by omega) l1228441
  by_cases l1230489 : q<1232537
  · exact exclusion17x153811q256 prime mod (by omega) l1230489
  by_cases l1232537 : q<1234585
  · exact exclusion17x154067q256 prime mod (by omega) l1232537
  by_cases l1234585 : q<1236633
  · exact exclusion17x154323q256 prime mod (by omega) l1234585
  by_cases l1236633 : q<1238681
  · exact exclusion17x154579q256 prime mod (by omega) l1236633
  by_cases l1238681 : q<1240729
  · exact exclusion17x154835q256 prime mod (by omega) l1238681
  by_cases l1240729 : q<1242777
  · exact exclusion17x155091q256 prime mod (by omega) l1240729
  by_cases l1242777 : q<1244825
  · exact exclusion17x155347q256 prime mod (by omega) l1242777
  by_cases l1244825 : q<1246873
  · exact exclusion17x155603q256 prime mod (by omega) l1244825
  by_cases l1246873 : q<1248921
  · exact exclusion17x155859q256 prime mod (by omega) l1246873
  by_cases l1248921 : q<1250969
  · exact exclusion17x156115q256 prime mod (by omega) l1248921
  by_cases l1250969 : q<1253017
  · exact exclusion17x156371q256 prime mod (by omega) l1250969
  by_cases l1253017 : q<1255065
  · exact exclusion17x156627q256 prime mod (by omega) l1253017
  by_cases l1255065 : q<1257113
  · exact exclusion17x156883q256 prime mod (by omega) l1255065
  by_cases l1257113 : q<1259161
  · exact exclusion17x157139q256 prime mod (by omega) l1257113
  by_cases l1259161 : q<1261209
  · exact exclusion17x157395q256 prime mod (by omega) l1259161
  by_cases l1261209 : q<1263257
  · exact exclusion17x157651q256 prime mod (by omega) l1261209
  by_cases l1263257 : q<1265305
  · exact exclusion17x157907q256 prime mod (by omega) l1263257
  by_cases l1265305 : q<1267353
  · exact exclusion17x158163q256 prime mod (by omega) l1265305
  by_cases l1267353 : q<1269401
  · exact exclusion17x158419q256 prime mod (by omega) l1267353
  by_cases l1269401 : q<1271449
  · exact exclusion17x158675q256 prime mod (by omega) l1269401
  by_cases l1271449 : q<1273497
  · exact exclusion17x158931q256 prime mod (by omega) l1271449
  by_cases l1273497 : q<1275545
  · exact exclusion17x159187q256 prime mod (by omega) l1273497
  by_cases l1275545 : q<1277593
  · exact exclusion17x159443q256 prime mod (by omega) l1275545
  by_cases l1277593 : q<1279641
  · exact exclusion17x159699q256 prime mod (by omega) l1277593
  exact exclusion17x159955q256 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
