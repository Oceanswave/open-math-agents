import ComplementBand41x130380q256
import ComplementBand41x130636q256
import ComplementBand41x130892q256
import ComplementBand41x131148q256
import ComplementBand41x131404q256
import ComplementBand41x131660q256
import ComplementBand41x131916q256
import ComplementBand41x132172q256
import ComplementBand41x132428q256
import ComplementBand41x132684q256
import ComplementBand41x132940q256
import ComplementBand41x133196q256
import ComplementBand41x133452q256
import ComplementBand41x133708q256
import ComplementBand41x133964q256
import ComplementBand41x134220q256
import ComplementBand41x134476q256
import ComplementBand41x134732q256
import ComplementBand41x134988q256
import ComplementBand41x135244q256
import ComplementBand41x135500q256
import ComplementBand41x135756q256
import ComplementBand41x136012q256
import ComplementBand41x136268q256
import ComplementBand41x136524q256
import ComplementBand41x136780q256
import ComplementBand41x137036q256
import ComplementBand41x137292q256
import ComplementBand41x137548q256
import ComplementBand41x137804q256
import ComplementBand41x138060q256
import ComplementBand41x138316q256
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to1108576 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1043041≤q) (hi : q<1108577) : ExcludesPrime (41*q) := by
  by_cases l1043041 : q<1045089
  · exact exclusion41x130380q256 prime mod (by omega) l1043041
  by_cases l1045089 : q<1047137
  · exact exclusion41x130636q256 prime mod (by omega) l1045089
  by_cases l1047137 : q<1049185
  · exact exclusion41x130892q256 prime mod (by omega) l1047137
  by_cases l1049185 : q<1051233
  · exact exclusion41x131148q256 prime mod (by omega) l1049185
  by_cases l1051233 : q<1053281
  · exact exclusion41x131404q256 prime mod (by omega) l1051233
  by_cases l1053281 : q<1055329
  · exact exclusion41x131660q256 prime mod (by omega) l1053281
  by_cases l1055329 : q<1057377
  · exact exclusion41x131916q256 prime mod (by omega) l1055329
  by_cases l1057377 : q<1059425
  · exact exclusion41x132172q256 prime mod (by omega) l1057377
  by_cases l1059425 : q<1061473
  · exact exclusion41x132428q256 prime mod (by omega) l1059425
  by_cases l1061473 : q<1063521
  · exact exclusion41x132684q256 prime mod (by omega) l1061473
  by_cases l1063521 : q<1065569
  · exact exclusion41x132940q256 prime mod (by omega) l1063521
  by_cases l1065569 : q<1067617
  · exact exclusion41x133196q256 prime mod (by omega) l1065569
  by_cases l1067617 : q<1069665
  · exact exclusion41x133452q256 prime mod (by omega) l1067617
  by_cases l1069665 : q<1071713
  · exact exclusion41x133708q256 prime mod (by omega) l1069665
  by_cases l1071713 : q<1073761
  · exact exclusion41x133964q256 prime mod (by omega) l1071713
  by_cases l1073761 : q<1075809
  · exact exclusion41x134220q256 prime mod (by omega) l1073761
  by_cases l1075809 : q<1077857
  · exact exclusion41x134476q256 prime mod (by omega) l1075809
  by_cases l1077857 : q<1079905
  · exact exclusion41x134732q256 prime mod (by omega) l1077857
  by_cases l1079905 : q<1081953
  · exact exclusion41x134988q256 prime mod (by omega) l1079905
  by_cases l1081953 : q<1084001
  · exact exclusion41x135244q256 prime mod (by omega) l1081953
  by_cases l1084001 : q<1086049
  · exact exclusion41x135500q256 prime mod (by omega) l1084001
  by_cases l1086049 : q<1088097
  · exact exclusion41x135756q256 prime mod (by omega) l1086049
  by_cases l1088097 : q<1090145
  · exact exclusion41x136012q256 prime mod (by omega) l1088097
  by_cases l1090145 : q<1092193
  · exact exclusion41x136268q256 prime mod (by omega) l1090145
  by_cases l1092193 : q<1094241
  · exact exclusion41x136524q256 prime mod (by omega) l1092193
  by_cases l1094241 : q<1096289
  · exact exclusion41x136780q256 prime mod (by omega) l1094241
  by_cases l1096289 : q<1098337
  · exact exclusion41x137036q256 prime mod (by omega) l1096289
  by_cases l1098337 : q<1100385
  · exact exclusion41x137292q256 prime mod (by omega) l1098337
  by_cases l1100385 : q<1102433
  · exact exclusion41x137548q256 prime mod (by omega) l1100385
  by_cases l1102433 : q<1104481
  · exact exclusion41x137804q256 prime mod (by omega) l1102433
  by_cases l1104481 : q<1106529
  · exact exclusion41x138060q256 prime mod (by omega) l1104481
  exact exclusion41x138316q256 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
