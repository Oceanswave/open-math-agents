import PrimeDiv259716x1024
import PrimeDiv260740x1024
import PrimeDiv261764x1024
import PrimeDiv262788x1024
import PrimeDiv263812x1024
import PrimeDiv264836x1024
import PrimeDiv265860x1024
import PrimeDiv266884x1024
import PrimeDiv267908x1024
import PrimeDiv268932x1024
import PrimeDiv269956x1024
import PrimeDiv270980x1024
import PrimeDiv272004x1024
import PrimeDiv273028x1024
import PrimeDiv274052x1024
import PrimeDiv275076x1024
import PrimeDiv276100x1024
import PrimeDiv277124x1024
import PrimeDiv278148x1024
import PrimeDiv279172x1024
import PrimeDiv280196x1024
import PrimeDiv281220x1024
import PrimeDiv282244x1024
import PrimeDiv283268x1024
import PrimeDiv284292x1024
import PrimeDiv285316x1024
import PrimeDiv286340x1024
import PrimeDiv287364x1024
import PrimeDiv288388x1024
import PrimeDiv289412x1024
import PrimeDiv290436x1024
import PrimeDiv291460x1024
import PrimeDiv292484x1024
import PrimeDiv293508x1024
import PrimeDiv294532x1024
import PrimeDiv295556x1024
import PrimeDiv296580x1024
import PrimeDiv297604x1024
import PrimeDiv298628x1024
import PrimeDiv299652x1024
import PrimeDiv300676x1024
import PrimeDiv301700x1024
import PrimeDiv302724x1024
import PrimeDiv303748x1024
import PrimeDiv304772x1024
import PrimeDiv305796x1024
import PrimeDiv306820x1024
import PrimeDiv307844x1024
import PrimeDiv308868x1024
import PrimeDiv309892x1024
import PrimeDiv310916x1024
import PrimeDiv311940x1024
import PrimeDiv312964x1024
import PrimeDiv313988x1024
import PrimeDiv315012x1024
import PrimeDiv316036x1024
import PrimeDiv317060x1024
import PrimeDiv318084x1024
import PrimeDiv319108x1024
import PrimeDiv320132x1024
import PrimeDiv321156x1024
import PrimeDiv322180x1024
import PrimeDiv323204x1024
import PrimeDiv324228x1024

namespace PowerfulEuclid.PrimeFactorBound
theorem range2077729to2094113 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2077729≤p) (hi : p<2094113) : Excludes 5687575723 p := by
  by_cases h : p<2085921
  · exact excludes259716 prime mod lo h
  · exact excludes260740 prime mod (by omega) hi
theorem range2094113to2110497 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2094113≤p) (hi : p<2110497) : Excludes 5687575723 p := by
  by_cases h : p<2102305
  · exact excludes261764 prime mod lo h
  · exact excludes262788 prime mod (by omega) hi
theorem range2077729to2110497 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2077729≤p) (hi : p<2110497) : Excludes 5687575723 p := by
  by_cases h : p<2094113
  · exact range2077729to2094113 prime mod lo h
  · exact range2094113to2110497 prime mod (by omega) hi
theorem range2110497to2126881 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2110497≤p) (hi : p<2126881) : Excludes 5687575723 p := by
  by_cases h : p<2118689
  · exact excludes263812 prime mod lo h
  · exact excludes264836 prime mod (by omega) hi
theorem range2126881to2143265 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2126881≤p) (hi : p<2143265) : Excludes 5687575723 p := by
  by_cases h : p<2135073
  · exact excludes265860 prime mod lo h
  · exact excludes266884 prime mod (by omega) hi
theorem range2110497to2143265 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2110497≤p) (hi : p<2143265) : Excludes 5687575723 p := by
  by_cases h : p<2126881
  · exact range2110497to2126881 prime mod lo h
  · exact range2126881to2143265 prime mod (by omega) hi
theorem range2077729to2143265 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2077729≤p) (hi : p<2143265) : Excludes 5687575723 p := by
  by_cases h : p<2110497
  · exact range2077729to2110497 prime mod lo h
  · exact range2110497to2143265 prime mod (by omega) hi
theorem range2143265to2159649 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2143265≤p) (hi : p<2159649) : Excludes 5687575723 p := by
  by_cases h : p<2151457
  · exact excludes267908 prime mod lo h
  · exact excludes268932 prime mod (by omega) hi
theorem range2159649to2176033 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2159649≤p) (hi : p<2176033) : Excludes 5687575723 p := by
  by_cases h : p<2167841
  · exact excludes269956 prime mod lo h
  · exact excludes270980 prime mod (by omega) hi
theorem range2143265to2176033 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2143265≤p) (hi : p<2176033) : Excludes 5687575723 p := by
  by_cases h : p<2159649
  · exact range2143265to2159649 prime mod lo h
  · exact range2159649to2176033 prime mod (by omega) hi
theorem range2176033to2192417 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2176033≤p) (hi : p<2192417) : Excludes 5687575723 p := by
  by_cases h : p<2184225
  · exact excludes272004 prime mod lo h
  · exact excludes273028 prime mod (by omega) hi
theorem range2192417to2208801 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2192417≤p) (hi : p<2208801) : Excludes 5687575723 p := by
  by_cases h : p<2200609
  · exact excludes274052 prime mod lo h
  · exact excludes275076 prime mod (by omega) hi
theorem range2176033to2208801 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2176033≤p) (hi : p<2208801) : Excludes 5687575723 p := by
  by_cases h : p<2192417
  · exact range2176033to2192417 prime mod lo h
  · exact range2192417to2208801 prime mod (by omega) hi
theorem range2143265to2208801 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2143265≤p) (hi : p<2208801) : Excludes 5687575723 p := by
  by_cases h : p<2176033
  · exact range2143265to2176033 prime mod lo h
  · exact range2176033to2208801 prime mod (by omega) hi
theorem range2077729to2208801 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2077729≤p) (hi : p<2208801) : Excludes 5687575723 p := by
  by_cases h : p<2143265
  · exact range2077729to2143265 prime mod lo h
  · exact range2143265to2208801 prime mod (by omega) hi
theorem range2208801to2225185 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2208801≤p) (hi : p<2225185) : Excludes 5687575723 p := by
  by_cases h : p<2216993
  · exact excludes276100 prime mod lo h
  · exact excludes277124 prime mod (by omega) hi
theorem range2225185to2241569 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2225185≤p) (hi : p<2241569) : Excludes 5687575723 p := by
  by_cases h : p<2233377
  · exact excludes278148 prime mod lo h
  · exact excludes279172 prime mod (by omega) hi
theorem range2208801to2241569 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2208801≤p) (hi : p<2241569) : Excludes 5687575723 p := by
  by_cases h : p<2225185
  · exact range2208801to2225185 prime mod lo h
  · exact range2225185to2241569 prime mod (by omega) hi
theorem range2241569to2257953 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2241569≤p) (hi : p<2257953) : Excludes 5687575723 p := by
  by_cases h : p<2249761
  · exact excludes280196 prime mod lo h
  · exact excludes281220 prime mod (by omega) hi
theorem range2257953to2274337 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2257953≤p) (hi : p<2274337) : Excludes 5687575723 p := by
  by_cases h : p<2266145
  · exact excludes282244 prime mod lo h
  · exact excludes283268 prime mod (by omega) hi
theorem range2241569to2274337 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2241569≤p) (hi : p<2274337) : Excludes 5687575723 p := by
  by_cases h : p<2257953
  · exact range2241569to2257953 prime mod lo h
  · exact range2257953to2274337 prime mod (by omega) hi
theorem range2208801to2274337 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2208801≤p) (hi : p<2274337) : Excludes 5687575723 p := by
  by_cases h : p<2241569
  · exact range2208801to2241569 prime mod lo h
  · exact range2241569to2274337 prime mod (by omega) hi
theorem range2274337to2290721 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2274337≤p) (hi : p<2290721) : Excludes 5687575723 p := by
  by_cases h : p<2282529
  · exact excludes284292 prime mod lo h
  · exact excludes285316 prime mod (by omega) hi
theorem range2290721to2307105 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2290721≤p) (hi : p<2307105) : Excludes 5687575723 p := by
  by_cases h : p<2298913
  · exact excludes286340 prime mod lo h
  · exact excludes287364 prime mod (by omega) hi
theorem range2274337to2307105 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2274337≤p) (hi : p<2307105) : Excludes 5687575723 p := by
  by_cases h : p<2290721
  · exact range2274337to2290721 prime mod lo h
  · exact range2290721to2307105 prime mod (by omega) hi
theorem range2307105to2323489 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2307105≤p) (hi : p<2323489) : Excludes 5687575723 p := by
  by_cases h : p<2315297
  · exact excludes288388 prime mod lo h
  · exact excludes289412 prime mod (by omega) hi
theorem range2323489to2339873 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2323489≤p) (hi : p<2339873) : Excludes 5687575723 p := by
  by_cases h : p<2331681
  · exact excludes290436 prime mod lo h
  · exact excludes291460 prime mod (by omega) hi
theorem range2307105to2339873 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2307105≤p) (hi : p<2339873) : Excludes 5687575723 p := by
  by_cases h : p<2323489
  · exact range2307105to2323489 prime mod lo h
  · exact range2323489to2339873 prime mod (by omega) hi
theorem range2274337to2339873 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2274337≤p) (hi : p<2339873) : Excludes 5687575723 p := by
  by_cases h : p<2307105
  · exact range2274337to2307105 prime mod lo h
  · exact range2307105to2339873 prime mod (by omega) hi
theorem range2208801to2339873 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2208801≤p) (hi : p<2339873) : Excludes 5687575723 p := by
  by_cases h : p<2274337
  · exact range2208801to2274337 prime mod lo h
  · exact range2274337to2339873 prime mod (by omega) hi
theorem range2077729to2339873 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2077729≤p) (hi : p<2339873) : Excludes 5687575723 p := by
  by_cases h : p<2208801
  · exact range2077729to2208801 prime mod lo h
  · exact range2208801to2339873 prime mod (by omega) hi
theorem range2339873to2356257 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2339873≤p) (hi : p<2356257) : Excludes 5687575723 p := by
  by_cases h : p<2348065
  · exact excludes292484 prime mod lo h
  · exact excludes293508 prime mod (by omega) hi
theorem range2356257to2372641 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2356257≤p) (hi : p<2372641) : Excludes 5687575723 p := by
  by_cases h : p<2364449
  · exact excludes294532 prime mod lo h
  · exact excludes295556 prime mod (by omega) hi
theorem range2339873to2372641 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2339873≤p) (hi : p<2372641) : Excludes 5687575723 p := by
  by_cases h : p<2356257
  · exact range2339873to2356257 prime mod lo h
  · exact range2356257to2372641 prime mod (by omega) hi
theorem range2372641to2389025 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2372641≤p) (hi : p<2389025) : Excludes 5687575723 p := by
  by_cases h : p<2380833
  · exact excludes296580 prime mod lo h
  · exact excludes297604 prime mod (by omega) hi
theorem range2389025to2405409 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2389025≤p) (hi : p<2405409) : Excludes 5687575723 p := by
  by_cases h : p<2397217
  · exact excludes298628 prime mod lo h
  · exact excludes299652 prime mod (by omega) hi
theorem range2372641to2405409 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2372641≤p) (hi : p<2405409) : Excludes 5687575723 p := by
  by_cases h : p<2389025
  · exact range2372641to2389025 prime mod lo h
  · exact range2389025to2405409 prime mod (by omega) hi
theorem range2339873to2405409 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2339873≤p) (hi : p<2405409) : Excludes 5687575723 p := by
  by_cases h : p<2372641
  · exact range2339873to2372641 prime mod lo h
  · exact range2372641to2405409 prime mod (by omega) hi
theorem range2405409to2421793 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2405409≤p) (hi : p<2421793) : Excludes 5687575723 p := by
  by_cases h : p<2413601
  · exact excludes300676 prime mod lo h
  · exact excludes301700 prime mod (by omega) hi
theorem range2421793to2438177 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2421793≤p) (hi : p<2438177) : Excludes 5687575723 p := by
  by_cases h : p<2429985
  · exact excludes302724 prime mod lo h
  · exact excludes303748 prime mod (by omega) hi
theorem range2405409to2438177 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2405409≤p) (hi : p<2438177) : Excludes 5687575723 p := by
  by_cases h : p<2421793
  · exact range2405409to2421793 prime mod lo h
  · exact range2421793to2438177 prime mod (by omega) hi
theorem range2438177to2454561 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2438177≤p) (hi : p<2454561) : Excludes 5687575723 p := by
  by_cases h : p<2446369
  · exact excludes304772 prime mod lo h
  · exact excludes305796 prime mod (by omega) hi
theorem range2454561to2470945 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2454561≤p) (hi : p<2470945) : Excludes 5687575723 p := by
  by_cases h : p<2462753
  · exact excludes306820 prime mod lo h
  · exact excludes307844 prime mod (by omega) hi
theorem range2438177to2470945 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2438177≤p) (hi : p<2470945) : Excludes 5687575723 p := by
  by_cases h : p<2454561
  · exact range2438177to2454561 prime mod lo h
  · exact range2454561to2470945 prime mod (by omega) hi
theorem range2405409to2470945 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2405409≤p) (hi : p<2470945) : Excludes 5687575723 p := by
  by_cases h : p<2438177
  · exact range2405409to2438177 prime mod lo h
  · exact range2438177to2470945 prime mod (by omega) hi
theorem range2339873to2470945 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2339873≤p) (hi : p<2470945) : Excludes 5687575723 p := by
  by_cases h : p<2405409
  · exact range2339873to2405409 prime mod lo h
  · exact range2405409to2470945 prime mod (by omega) hi
theorem range2470945to2487329 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2470945≤p) (hi : p<2487329) : Excludes 5687575723 p := by
  by_cases h : p<2479137
  · exact excludes308868 prime mod lo h
  · exact excludes309892 prime mod (by omega) hi
theorem range2487329to2503713 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2487329≤p) (hi : p<2503713) : Excludes 5687575723 p := by
  by_cases h : p<2495521
  · exact excludes310916 prime mod lo h
  · exact excludes311940 prime mod (by omega) hi
theorem range2470945to2503713 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2470945≤p) (hi : p<2503713) : Excludes 5687575723 p := by
  by_cases h : p<2487329
  · exact range2470945to2487329 prime mod lo h
  · exact range2487329to2503713 prime mod (by omega) hi
theorem range2503713to2520097 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2503713≤p) (hi : p<2520097) : Excludes 5687575723 p := by
  by_cases h : p<2511905
  · exact excludes312964 prime mod lo h
  · exact excludes313988 prime mod (by omega) hi
theorem range2520097to2536481 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2520097≤p) (hi : p<2536481) : Excludes 5687575723 p := by
  by_cases h : p<2528289
  · exact excludes315012 prime mod lo h
  · exact excludes316036 prime mod (by omega) hi
theorem range2503713to2536481 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2503713≤p) (hi : p<2536481) : Excludes 5687575723 p := by
  by_cases h : p<2520097
  · exact range2503713to2520097 prime mod lo h
  · exact range2520097to2536481 prime mod (by omega) hi
theorem range2470945to2536481 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2470945≤p) (hi : p<2536481) : Excludes 5687575723 p := by
  by_cases h : p<2503713
  · exact range2470945to2503713 prime mod lo h
  · exact range2503713to2536481 prime mod (by omega) hi
theorem range2536481to2552865 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2536481≤p) (hi : p<2552865) : Excludes 5687575723 p := by
  by_cases h : p<2544673
  · exact excludes317060 prime mod lo h
  · exact excludes318084 prime mod (by omega) hi
theorem range2552865to2569249 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2552865≤p) (hi : p<2569249) : Excludes 5687575723 p := by
  by_cases h : p<2561057
  · exact excludes319108 prime mod lo h
  · exact excludes320132 prime mod (by omega) hi
theorem range2536481to2569249 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2536481≤p) (hi : p<2569249) : Excludes 5687575723 p := by
  by_cases h : p<2552865
  · exact range2536481to2552865 prime mod lo h
  · exact range2552865to2569249 prime mod (by omega) hi
theorem range2569249to2585633 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2569249≤p) (hi : p<2585633) : Excludes 5687575723 p := by
  by_cases h : p<2577441
  · exact excludes321156 prime mod lo h
  · exact excludes322180 prime mod (by omega) hi
theorem range2585633to2602017 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2585633≤p) (hi : p<2602017) : Excludes 5687575723 p := by
  by_cases h : p<2593825
  · exact excludes323204 prime mod lo h
  · exact excludes324228 prime mod (by omega) hi
theorem range2569249to2602017 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2569249≤p) (hi : p<2602017) : Excludes 5687575723 p := by
  by_cases h : p<2585633
  · exact range2569249to2585633 prime mod lo h
  · exact range2585633to2602017 prime mod (by omega) hi
theorem range2536481to2602017 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2536481≤p) (hi : p<2602017) : Excludes 5687575723 p := by
  by_cases h : p<2569249
  · exact range2536481to2569249 prime mod lo h
  · exact range2569249to2602017 prime mod (by omega) hi
theorem range2470945to2602017 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2470945≤p) (hi : p<2602017) : Excludes 5687575723 p := by
  by_cases h : p<2536481
  · exact range2470945to2536481 prime mod lo h
  · exact range2536481to2602017 prime mod (by omega) hi
theorem range2339873to2602017 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2339873≤p) (hi : p<2602017) : Excludes 5687575723 p := by
  by_cases h : p<2470945
  · exact range2339873to2470945 prime mod lo h
  · exact range2470945to2602017 prime mod (by omega) hi
theorem range2077729to2602017 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2077729≤p) (hi : p<2602017) : Excludes 5687575723 p := by
  by_cases h : p<2339873
  · exact range2077729to2339873 prime mod lo h
  · exact range2339873to2602017 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound
