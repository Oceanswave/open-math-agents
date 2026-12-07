import ComplementBand41x146764q256
import ComplementBand41x147020q256
import ComplementBand41x147276q256
import ComplementBand41x147532q256
import ComplementBand41x147788q256
import ComplementBand41x148044q256
import ComplementBand41x148300q256
import ComplementBand41x148556q256
import ComplementBand41x148812q256
import ComplementBand41x149068q256
import ComplementBand41x149324q256
import ComplementBand41x149580q256
import ComplementBand41x149836q256
import ComplementBand41x150092q256
import ComplementBand41x150348q256
import ComplementBand41x150604q256
import ComplementBand41x150860q256
import ComplementBand41x151116q256
import ComplementBand41x151372q256
import ComplementBand41x151628q256
import ComplementBand41x151884q256
import ComplementBand41x152140q256
import ComplementBand41x152396q256
import ComplementBand41x152652q256
import ComplementBand41x152908q256
import ComplementBand41x153164q256
import ComplementBand41x153420q256
import ComplementBand41x153676q256
import ComplementBand41x153932q256
import ComplementBand41x154188q256
import ComplementBand41x154444q256
import ComplementBand41x154700q256
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to1239648 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1174113≤q) (hi : q<1239649) : ExcludesPrime (41*q) := by
  by_cases l1174113 : q<1176161
  · exact exclusion41x146764q256 prime mod (by omega) l1174113
  by_cases l1176161 : q<1178209
  · exact exclusion41x147020q256 prime mod (by omega) l1176161
  by_cases l1178209 : q<1180257
  · exact exclusion41x147276q256 prime mod (by omega) l1178209
  by_cases l1180257 : q<1182305
  · exact exclusion41x147532q256 prime mod (by omega) l1180257
  by_cases l1182305 : q<1184353
  · exact exclusion41x147788q256 prime mod (by omega) l1182305
  by_cases l1184353 : q<1186401
  · exact exclusion41x148044q256 prime mod (by omega) l1184353
  by_cases l1186401 : q<1188449
  · exact exclusion41x148300q256 prime mod (by omega) l1186401
  by_cases l1188449 : q<1190497
  · exact exclusion41x148556q256 prime mod (by omega) l1188449
  by_cases l1190497 : q<1192545
  · exact exclusion41x148812q256 prime mod (by omega) l1190497
  by_cases l1192545 : q<1194593
  · exact exclusion41x149068q256 prime mod (by omega) l1192545
  by_cases l1194593 : q<1196641
  · exact exclusion41x149324q256 prime mod (by omega) l1194593
  by_cases l1196641 : q<1198689
  · exact exclusion41x149580q256 prime mod (by omega) l1196641
  by_cases l1198689 : q<1200737
  · exact exclusion41x149836q256 prime mod (by omega) l1198689
  by_cases l1200737 : q<1202785
  · exact exclusion41x150092q256 prime mod (by omega) l1200737
  by_cases l1202785 : q<1204833
  · exact exclusion41x150348q256 prime mod (by omega) l1202785
  by_cases l1204833 : q<1206881
  · exact exclusion41x150604q256 prime mod (by omega) l1204833
  by_cases l1206881 : q<1208929
  · exact exclusion41x150860q256 prime mod (by omega) l1206881
  by_cases l1208929 : q<1210977
  · exact exclusion41x151116q256 prime mod (by omega) l1208929
  by_cases l1210977 : q<1213025
  · exact exclusion41x151372q256 prime mod (by omega) l1210977
  by_cases l1213025 : q<1215073
  · exact exclusion41x151628q256 prime mod (by omega) l1213025
  by_cases l1215073 : q<1217121
  · exact exclusion41x151884q256 prime mod (by omega) l1215073
  by_cases l1217121 : q<1219169
  · exact exclusion41x152140q256 prime mod (by omega) l1217121
  by_cases l1219169 : q<1221217
  · exact exclusion41x152396q256 prime mod (by omega) l1219169
  by_cases l1221217 : q<1223265
  · exact exclusion41x152652q256 prime mod (by omega) l1221217
  by_cases l1223265 : q<1225313
  · exact exclusion41x152908q256 prime mod (by omega) l1223265
  by_cases l1225313 : q<1227361
  · exact exclusion41x153164q256 prime mod (by omega) l1225313
  by_cases l1227361 : q<1229409
  · exact exclusion41x153420q256 prime mod (by omega) l1227361
  by_cases l1229409 : q<1231457
  · exact exclusion41x153676q256 prime mod (by omega) l1229409
  by_cases l1231457 : q<1233505
  · exact exclusion41x153932q256 prime mod (by omega) l1231457
  by_cases l1233505 : q<1235553
  · exact exclusion41x154188q256 prime mod (by omega) l1233505
  by_cases l1235553 : q<1237601
  · exact exclusion41x154444q256 prime mod (by omega) l1235553
  exact exclusion41x154700q256 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
