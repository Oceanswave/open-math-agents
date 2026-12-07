import ComplementBand41x138572q256
import ComplementBand41x138828q256
import ComplementBand41x139084q256
import ComplementBand41x139340q256
import ComplementBand41x139596q256
import ComplementBand41x139852q256
import ComplementBand41x140108q256
import ComplementBand41x140364q256
import ComplementBand41x140620q256
import ComplementBand41x140876q256
import ComplementBand41x141132q256
import ComplementBand41x141388q256
import ComplementBand41x141644q256
import ComplementBand41x141900q256
import ComplementBand41x142156q256
import ComplementBand41x142412q256
import ComplementBand41x142668q256
import ComplementBand41x142924q256
import ComplementBand41x143180q256
import ComplementBand41x143436q256
import ComplementBand41x143692q256
import ComplementBand41x143948q256
import ComplementBand41x144204q256
import ComplementBand41x144460q256
import ComplementBand41x144716q256
import ComplementBand41x144972q256
import ComplementBand41x145228q256
import ComplementBand41x145484q256
import ComplementBand41x145740q256
import ComplementBand41x145996q256
import ComplementBand41x146252q256
import ComplementBand41x146508q256
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to1174112 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1108577≤q) (hi : q<1174113) : ExcludesPrime (41*q) := by
  by_cases l1108577 : q<1110625
  · exact exclusion41x138572q256 prime mod (by omega) l1108577
  by_cases l1110625 : q<1112673
  · exact exclusion41x138828q256 prime mod (by omega) l1110625
  by_cases l1112673 : q<1114721
  · exact exclusion41x139084q256 prime mod (by omega) l1112673
  by_cases l1114721 : q<1116769
  · exact exclusion41x139340q256 prime mod (by omega) l1114721
  by_cases l1116769 : q<1118817
  · exact exclusion41x139596q256 prime mod (by omega) l1116769
  by_cases l1118817 : q<1120865
  · exact exclusion41x139852q256 prime mod (by omega) l1118817
  by_cases l1120865 : q<1122913
  · exact exclusion41x140108q256 prime mod (by omega) l1120865
  by_cases l1122913 : q<1124961
  · exact exclusion41x140364q256 prime mod (by omega) l1122913
  by_cases l1124961 : q<1127009
  · exact exclusion41x140620q256 prime mod (by omega) l1124961
  by_cases l1127009 : q<1129057
  · exact exclusion41x140876q256 prime mod (by omega) l1127009
  by_cases l1129057 : q<1131105
  · exact exclusion41x141132q256 prime mod (by omega) l1129057
  by_cases l1131105 : q<1133153
  · exact exclusion41x141388q256 prime mod (by omega) l1131105
  by_cases l1133153 : q<1135201
  · exact exclusion41x141644q256 prime mod (by omega) l1133153
  by_cases l1135201 : q<1137249
  · exact exclusion41x141900q256 prime mod (by omega) l1135201
  by_cases l1137249 : q<1139297
  · exact exclusion41x142156q256 prime mod (by omega) l1137249
  by_cases l1139297 : q<1141345
  · exact exclusion41x142412q256 prime mod (by omega) l1139297
  by_cases l1141345 : q<1143393
  · exact exclusion41x142668q256 prime mod (by omega) l1141345
  by_cases l1143393 : q<1145441
  · exact exclusion41x142924q256 prime mod (by omega) l1143393
  by_cases l1145441 : q<1147489
  · exact exclusion41x143180q256 prime mod (by omega) l1145441
  by_cases l1147489 : q<1149537
  · exact exclusion41x143436q256 prime mod (by omega) l1147489
  by_cases l1149537 : q<1151585
  · exact exclusion41x143692q256 prime mod (by omega) l1149537
  by_cases l1151585 : q<1153633
  · exact exclusion41x143948q256 prime mod (by omega) l1151585
  by_cases l1153633 : q<1155681
  · exact exclusion41x144204q256 prime mod (by omega) l1153633
  by_cases l1155681 : q<1157729
  · exact exclusion41x144460q256 prime mod (by omega) l1155681
  by_cases l1157729 : q<1159777
  · exact exclusion41x144716q256 prime mod (by omega) l1157729
  by_cases l1159777 : q<1161825
  · exact exclusion41x144972q256 prime mod (by omega) l1159777
  by_cases l1161825 : q<1163873
  · exact exclusion41x145228q256 prime mod (by omega) l1161825
  by_cases l1163873 : q<1165921
  · exact exclusion41x145484q256 prime mod (by omega) l1163873
  by_cases l1165921 : q<1167969
  · exact exclusion41x145740q256 prime mod (by omega) l1165921
  by_cases l1167969 : q<1170017
  · exact exclusion41x145996q256 prime mod (by omega) l1167969
  by_cases l1170017 : q<1172065
  · exact exclusion41x146252q256 prime mod (by omega) l1170017
  exact exclusion41x146508q256 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
