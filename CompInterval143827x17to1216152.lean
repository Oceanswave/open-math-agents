import ComplementBand17x143827q256
import ComplementBand17x144083q256
import ComplementBand17x144339q256
import ComplementBand17x144595q256
import ComplementBand17x144851q256
import ComplementBand17x145107q256
import ComplementBand17x145363q256
import ComplementBand17x145619q256
import ComplementBand17x145875q256
import ComplementBand17x146131q256
import ComplementBand17x146387q256
import ComplementBand17x146643q256
import ComplementBand17x146899q256
import ComplementBand17x147155q256
import ComplementBand17x147411q256
import ComplementBand17x147667q256
import ComplementBand17x147923q256
import ComplementBand17x148179q256
import ComplementBand17x148435q256
import ComplementBand17x148691q256
import ComplementBand17x148947q256
import ComplementBand17x149203q256
import ComplementBand17x149459q256
import ComplementBand17x149715q256
import ComplementBand17x149971q256
import ComplementBand17x150227q256
import ComplementBand17x150483q256
import ComplementBand17x150739q256
import ComplementBand17x150995q256
import ComplementBand17x151251q256
import ComplementBand17x151507q256
import ComplementBand17x151763q256
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to1216152 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1150617≤q) (hi : q<1216153) : ExcludesPrime (17*q) := by
  by_cases l1150617 : q<1152665
  · exact exclusion17x143827q256 prime mod (by omega) l1150617
  by_cases l1152665 : q<1154713
  · exact exclusion17x144083q256 prime mod (by omega) l1152665
  by_cases l1154713 : q<1156761
  · exact exclusion17x144339q256 prime mod (by omega) l1154713
  by_cases l1156761 : q<1158809
  · exact exclusion17x144595q256 prime mod (by omega) l1156761
  by_cases l1158809 : q<1160857
  · exact exclusion17x144851q256 prime mod (by omega) l1158809
  by_cases l1160857 : q<1162905
  · exact exclusion17x145107q256 prime mod (by omega) l1160857
  by_cases l1162905 : q<1164953
  · exact exclusion17x145363q256 prime mod (by omega) l1162905
  by_cases l1164953 : q<1167001
  · exact exclusion17x145619q256 prime mod (by omega) l1164953
  by_cases l1167001 : q<1169049
  · exact exclusion17x145875q256 prime mod (by omega) l1167001
  by_cases l1169049 : q<1171097
  · exact exclusion17x146131q256 prime mod (by omega) l1169049
  by_cases l1171097 : q<1173145
  · exact exclusion17x146387q256 prime mod (by omega) l1171097
  by_cases l1173145 : q<1175193
  · exact exclusion17x146643q256 prime mod (by omega) l1173145
  by_cases l1175193 : q<1177241
  · exact exclusion17x146899q256 prime mod (by omega) l1175193
  by_cases l1177241 : q<1179289
  · exact exclusion17x147155q256 prime mod (by omega) l1177241
  by_cases l1179289 : q<1181337
  · exact exclusion17x147411q256 prime mod (by omega) l1179289
  by_cases l1181337 : q<1183385
  · exact exclusion17x147667q256 prime mod (by omega) l1181337
  by_cases l1183385 : q<1185433
  · exact exclusion17x147923q256 prime mod (by omega) l1183385
  by_cases l1185433 : q<1187481
  · exact exclusion17x148179q256 prime mod (by omega) l1185433
  by_cases l1187481 : q<1189529
  · exact exclusion17x148435q256 prime mod (by omega) l1187481
  by_cases l1189529 : q<1191577
  · exact exclusion17x148691q256 prime mod (by omega) l1189529
  by_cases l1191577 : q<1193625
  · exact exclusion17x148947q256 prime mod (by omega) l1191577
  by_cases l1193625 : q<1195673
  · exact exclusion17x149203q256 prime mod (by omega) l1193625
  by_cases l1195673 : q<1197721
  · exact exclusion17x149459q256 prime mod (by omega) l1195673
  by_cases l1197721 : q<1199769
  · exact exclusion17x149715q256 prime mod (by omega) l1197721
  by_cases l1199769 : q<1201817
  · exact exclusion17x149971q256 prime mod (by omega) l1199769
  by_cases l1201817 : q<1203865
  · exact exclusion17x150227q256 prime mod (by omega) l1201817
  by_cases l1203865 : q<1205913
  · exact exclusion17x150483q256 prime mod (by omega) l1203865
  by_cases l1205913 : q<1207961
  · exact exclusion17x150739q256 prime mod (by omega) l1205913
  by_cases l1207961 : q<1210009
  · exact exclusion17x150995q256 prime mod (by omega) l1207961
  by_cases l1210009 : q<1212057
  · exact exclusion17x151251q256 prime mod (by omega) l1210009
  by_cases l1212057 : q<1214105
  · exact exclusion17x151507q256 prime mod (by omega) l1212057
  exact exclusion17x151763q256 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
