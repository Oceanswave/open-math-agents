import PairUse
import CompInterval11180x17to100000
import CompInterval12500x17to102040
import CompInterval12755x17to167576
import CompInterval20947x17to233112
import CompInterval29139x17to298648
import CompInterval37331x17to364184
import CompInterval45523x17to429720
import CompInterval53715x17to495256
import CompInterval61907x17to560792
import CompInterval70099x17to626328
import CompInterval78291x17to691864
import CompInterval86483x17to757400
import CompInterval94675x17to822936
import CompInterval102867x17to888472
import CompInterval111059x17to954008
import CompInterval119251x17to1019544
import CompInterval127443x17to1085080
import CompInterval135635x17to1150616
import CompInterval143827x17to1216152
import CompInterval152019x17to1281688
import CompInterval160211x17to1347224
import CompInterval168403x17to1412760
import CompInterval176595x17to1478296
import CompInterval184787x17to1520416
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible17 {d : ℕ} (h : Possible 17 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (17*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 89441≤d := by omega
  by_cases cut100000 : d<100001
  · exact through17to100000 prime mod (by omega) cut100000
  by_cases cut102040 : d<102041
  · exact through17to102040 prime mod (by omega) cut102040
  by_cases cut167576 : d<167577
  · exact through17to167576 prime mod (by omega) cut167576
  by_cases cut233112 : d<233113
  · exact through17to233112 prime mod (by omega) cut233112
  by_cases cut298648 : d<298649
  · exact through17to298648 prime mod (by omega) cut298648
  by_cases cut364184 : d<364185
  · exact through17to364184 prime mod (by omega) cut364184
  by_cases cut429720 : d<429721
  · exact through17to429720 prime mod (by omega) cut429720
  by_cases cut495256 : d<495257
  · exact through17to495256 prime mod (by omega) cut495256
  by_cases cut560792 : d<560793
  · exact through17to560792 prime mod (by omega) cut560792
  by_cases cut626328 : d<626329
  · exact through17to626328 prime mod (by omega) cut626328
  by_cases cut691864 : d<691865
  · exact through17to691864 prime mod (by omega) cut691864
  by_cases cut757400 : d<757401
  · exact through17to757400 prime mod (by omega) cut757400
  by_cases cut822936 : d<822937
  · exact through17to822936 prime mod (by omega) cut822936
  by_cases cut888472 : d<888473
  · exact through17to888472 prime mod (by omega) cut888472
  by_cases cut954008 : d<954009
  · exact through17to954008 prime mod (by omega) cut954008
  by_cases cut1019544 : d<1019545
  · exact through17to1019544 prime mod (by omega) cut1019544
  by_cases cut1085080 : d<1085081
  · exact through17to1085080 prime mod (by omega) cut1085080
  by_cases cut1150616 : d<1150617
  · exact through17to1150616 prime mod (by omega) cut1150616
  by_cases cut1216152 : d<1216153
  · exact through17to1216152 prime mod (by omega) cut1216152
  by_cases cut1281688 : d<1281689
  · exact through17to1281688 prime mod (by omega) cut1281688
  by_cases cut1347224 : d<1347225
  · exact through17to1347224 prime mod (by omega) cut1347224
  by_cases cut1412760 : d<1412761
  · exact through17to1412760 prime mod (by omega) cut1412760
  by_cases cut1478296 : d<1478297
  · exact through17to1478296 prime mod (by omega) cut1478296
  apply through17to1520416 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement
