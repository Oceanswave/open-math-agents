import PairUse
import CompInterval4636x41to60000
import CompInterval7500x41to125536
import CompInterval15692x41to191072
import CompInterval23884x41to256608
import CompInterval32076x41to322144
import CompInterval40268x41to387680
import CompInterval48460x41to453216
import CompInterval56652x41to518752
import CompInterval64844x41to584288
import CompInterval73036x41to649824
import CompInterval81228x41to715360
import CompInterval89420x41to780896
import CompInterval97612x41to846432
import CompInterval105804x41to911968
import CompInterval113996x41to977504
import CompInterval122188x41to1043040
import CompInterval130380x41to1108576
import CompInterval138572x41to1174112
import CompInterval146764x41to1239648
import CompInterval154956x41to1305184
import CompInterval163148x41to1370720
import CompInterval171340x41to1436256
import CompInterval179532x41to1501792
import CompInterval187724x41to1520416
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possible41 {d : ℕ} (h : Possible 41 d) (prime : d.Prime) (mod : d%8=1) : ExcludesPrime (41*d) := by
  obtain ⟨lt,area,cap,branch⟩:=h
  have low : 37089≤d := by omega
  by_cases cut60000 : d<60001
  · exact through41to60000 prime mod (by omega) cut60000
  by_cases cut125536 : d<125537
  · exact through41to125536 prime mod (by omega) cut125536
  by_cases cut191072 : d<191073
  · exact through41to191072 prime mod (by omega) cut191072
  by_cases cut256608 : d<256609
  · exact through41to256608 prime mod (by omega) cut256608
  by_cases cut322144 : d<322145
  · exact through41to322144 prime mod (by omega) cut322144
  by_cases cut387680 : d<387681
  · exact through41to387680 prime mod (by omega) cut387680
  by_cases cut453216 : d<453217
  · exact through41to453216 prime mod (by omega) cut453216
  by_cases cut518752 : d<518753
  · exact through41to518752 prime mod (by omega) cut518752
  by_cases cut584288 : d<584289
  · exact through41to584288 prime mod (by omega) cut584288
  by_cases cut649824 : d<649825
  · exact through41to649824 prime mod (by omega) cut649824
  by_cases cut715360 : d<715361
  · exact through41to715360 prime mod (by omega) cut715360
  by_cases cut780896 : d<780897
  · exact through41to780896 prime mod (by omega) cut780896
  by_cases cut846432 : d<846433
  · exact through41to846432 prime mod (by omega) cut846432
  by_cases cut911968 : d<911969
  · exact through41to911968 prime mod (by omega) cut911968
  by_cases cut977504 : d<977505
  · exact through41to977504 prime mod (by omega) cut977504
  by_cases cut1043040 : d<1043041
  · exact through41to1043040 prime mod (by omega) cut1043040
  by_cases cut1108576 : d<1108577
  · exact through41to1108576 prime mod (by omega) cut1108576
  by_cases cut1174112 : d<1174113
  · exact through41to1174112 prime mod (by omega) cut1174112
  by_cases cut1239648 : d<1239649
  · exact through41to1239648 prime mod (by omega) cut1239648
  by_cases cut1305184 : d<1305185
  · exact through41to1305184 prime mod (by omega) cut1305184
  by_cases cut1370720 : d<1370721
  · exact through41to1370720 prime mod (by omega) cut1370720
  by_cases cut1436256 : d<1436257
  · exact through41to1436256 prime mod (by omega) cut1436256
  by_cases cut1501792 : d<1501793
  · exact through41to1501792 prime mod (by omega) cut1501792
  apply through41to1520416 prime mod (by omega)
  rcases branch with one|⟨one,two⟩ <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement
