import PrimeDiv325252x1024
import PrimeDiv326276x1024
import PrimeDiv327300x1024
import PrimeDiv328324x1024
import PrimeDiv329348x1024
import PrimeDiv330372x1024
import PrimeDiv331396x1024
import PrimeDiv332420x1024
import PrimeDiv333444x1024
import PrimeDiv334468x1024
import PrimeDiv335492x1024
import PrimeDiv336516x1024
import PrimeDiv337540x1024
import PrimeDiv338564x1024
import PrimeDiv339588x1024
import PrimeDiv340612x1024
import PrimeDiv341636x1024
import PrimeDiv342660x1024
import PrimeDiv343684x1024
import PrimeDiv344708x1024
import PrimeDiv345732x1024
import PrimeDiv346756x1024
import PrimeDiv347780x1024
import PrimeDiv348804x1024
import PrimeDiv349828x1024
import PrimeDiv350852x1024
import PrimeDiv351876x1024
import PrimeDiv352900x1024
import PrimeDiv353924x1024
import PrimeDiv354948x1024
import PrimeDiv355972x1024
import PrimeDiv356996x1024
import PrimeDiv358020x1024
import PrimeDiv359044x1024
import PrimeDiv360068x1024
import PrimeDiv361092x1024
import PrimeDiv362116x1024
import PrimeDiv363140x1024
import PrimeDiv364164x1024
import PrimeDiv365188x1024
import PrimeDiv366212x1024
import PrimeDiv367236x1024
import PrimeDiv368260x1024
import PrimeDiv369284x1024
import PrimeDiv370308x1024
import PrimeDiv371332x1024
import PrimeDiv372356x1024
import PrimeDiv373380x1024
import PrimeDiv374404x1024
import PrimeDiv375428x1024
import PrimeDiv376452x1024
import PrimeDiv377476x1024
import PrimeDiv378500x1024
import PrimeDiv379524x1024
import PrimeDiv380548x1024
import PrimeDiv381572x1024
import PrimeDiv382596x1024
import PrimeDiv383620x1024
import PrimeDiv384644x1024
import PrimeDiv385668x1024
import PrimeDiv386692x1024
import PrimeDiv387716x1024
import PrimeDiv388740x1024
import PrimeDiv389764x1024

namespace PowerfulEuclid.PrimeFactorBound
theorem range2602017to2618401 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2602017≤p) (hi : p<2618401) : Excludes 5687575723 p := by
  by_cases h : p<2610209
  · exact excludes325252 prime mod lo h
  · exact excludes326276 prime mod (by omega) hi
theorem range2618401to2634785 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2618401≤p) (hi : p<2634785) : Excludes 5687575723 p := by
  by_cases h : p<2626593
  · exact excludes327300 prime mod lo h
  · exact excludes328324 prime mod (by omega) hi
theorem range2602017to2634785 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2602017≤p) (hi : p<2634785) : Excludes 5687575723 p := by
  by_cases h : p<2618401
  · exact range2602017to2618401 prime mod lo h
  · exact range2618401to2634785 prime mod (by omega) hi
theorem range2634785to2651169 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2634785≤p) (hi : p<2651169) : Excludes 5687575723 p := by
  by_cases h : p<2642977
  · exact excludes329348 prime mod lo h
  · exact excludes330372 prime mod (by omega) hi
theorem range2651169to2667553 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2651169≤p) (hi : p<2667553) : Excludes 5687575723 p := by
  by_cases h : p<2659361
  · exact excludes331396 prime mod lo h
  · exact excludes332420 prime mod (by omega) hi
theorem range2634785to2667553 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2634785≤p) (hi : p<2667553) : Excludes 5687575723 p := by
  by_cases h : p<2651169
  · exact range2634785to2651169 prime mod lo h
  · exact range2651169to2667553 prime mod (by omega) hi
theorem range2602017to2667553 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2602017≤p) (hi : p<2667553) : Excludes 5687575723 p := by
  by_cases h : p<2634785
  · exact range2602017to2634785 prime mod lo h
  · exact range2634785to2667553 prime mod (by omega) hi
theorem range2667553to2683937 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2667553≤p) (hi : p<2683937) : Excludes 5687575723 p := by
  by_cases h : p<2675745
  · exact excludes333444 prime mod lo h
  · exact excludes334468 prime mod (by omega) hi
theorem range2683937to2700321 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2683937≤p) (hi : p<2700321) : Excludes 5687575723 p := by
  by_cases h : p<2692129
  · exact excludes335492 prime mod lo h
  · exact excludes336516 prime mod (by omega) hi
theorem range2667553to2700321 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2667553≤p) (hi : p<2700321) : Excludes 5687575723 p := by
  by_cases h : p<2683937
  · exact range2667553to2683937 prime mod lo h
  · exact range2683937to2700321 prime mod (by omega) hi
theorem range2700321to2716705 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2700321≤p) (hi : p<2716705) : Excludes 5687575723 p := by
  by_cases h : p<2708513
  · exact excludes337540 prime mod lo h
  · exact excludes338564 prime mod (by omega) hi
theorem range2716705to2733089 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2716705≤p) (hi : p<2733089) : Excludes 5687575723 p := by
  by_cases h : p<2724897
  · exact excludes339588 prime mod lo h
  · exact excludes340612 prime mod (by omega) hi
theorem range2700321to2733089 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2700321≤p) (hi : p<2733089) : Excludes 5687575723 p := by
  by_cases h : p<2716705
  · exact range2700321to2716705 prime mod lo h
  · exact range2716705to2733089 prime mod (by omega) hi
theorem range2667553to2733089 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2667553≤p) (hi : p<2733089) : Excludes 5687575723 p := by
  by_cases h : p<2700321
  · exact range2667553to2700321 prime mod lo h
  · exact range2700321to2733089 prime mod (by omega) hi
theorem range2602017to2733089 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2602017≤p) (hi : p<2733089) : Excludes 5687575723 p := by
  by_cases h : p<2667553
  · exact range2602017to2667553 prime mod lo h
  · exact range2667553to2733089 prime mod (by omega) hi
theorem range2733089to2749473 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2733089≤p) (hi : p<2749473) : Excludes 5687575723 p := by
  by_cases h : p<2741281
  · exact excludes341636 prime mod lo h
  · exact excludes342660 prime mod (by omega) hi
theorem range2749473to2765857 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2749473≤p) (hi : p<2765857) : Excludes 5687575723 p := by
  by_cases h : p<2757665
  · exact excludes343684 prime mod lo h
  · exact excludes344708 prime mod (by omega) hi
theorem range2733089to2765857 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2733089≤p) (hi : p<2765857) : Excludes 5687575723 p := by
  by_cases h : p<2749473
  · exact range2733089to2749473 prime mod lo h
  · exact range2749473to2765857 prime mod (by omega) hi
theorem range2765857to2782241 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2765857≤p) (hi : p<2782241) : Excludes 5687575723 p := by
  by_cases h : p<2774049
  · exact excludes345732 prime mod lo h
  · exact excludes346756 prime mod (by omega) hi
theorem range2782241to2798625 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2782241≤p) (hi : p<2798625) : Excludes 5687575723 p := by
  by_cases h : p<2790433
  · exact excludes347780 prime mod lo h
  · exact excludes348804 prime mod (by omega) hi
theorem range2765857to2798625 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2765857≤p) (hi : p<2798625) : Excludes 5687575723 p := by
  by_cases h : p<2782241
  · exact range2765857to2782241 prime mod lo h
  · exact range2782241to2798625 prime mod (by omega) hi
theorem range2733089to2798625 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2733089≤p) (hi : p<2798625) : Excludes 5687575723 p := by
  by_cases h : p<2765857
  · exact range2733089to2765857 prime mod lo h
  · exact range2765857to2798625 prime mod (by omega) hi
theorem range2798625to2815009 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2798625≤p) (hi : p<2815009) : Excludes 5687575723 p := by
  by_cases h : p<2806817
  · exact excludes349828 prime mod lo h
  · exact excludes350852 prime mod (by omega) hi
theorem range2815009to2831393 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2815009≤p) (hi : p<2831393) : Excludes 5687575723 p := by
  by_cases h : p<2823201
  · exact excludes351876 prime mod lo h
  · exact excludes352900 prime mod (by omega) hi
theorem range2798625to2831393 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2798625≤p) (hi : p<2831393) : Excludes 5687575723 p := by
  by_cases h : p<2815009
  · exact range2798625to2815009 prime mod lo h
  · exact range2815009to2831393 prime mod (by omega) hi
theorem range2831393to2847777 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2831393≤p) (hi : p<2847777) : Excludes 5687575723 p := by
  by_cases h : p<2839585
  · exact excludes353924 prime mod lo h
  · exact excludes354948 prime mod (by omega) hi
theorem range2847777to2864161 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2847777≤p) (hi : p<2864161) : Excludes 5687575723 p := by
  by_cases h : p<2855969
  · exact excludes355972 prime mod lo h
  · exact excludes356996 prime mod (by omega) hi
theorem range2831393to2864161 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2831393≤p) (hi : p<2864161) : Excludes 5687575723 p := by
  by_cases h : p<2847777
  · exact range2831393to2847777 prime mod lo h
  · exact range2847777to2864161 prime mod (by omega) hi
theorem range2798625to2864161 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2798625≤p) (hi : p<2864161) : Excludes 5687575723 p := by
  by_cases h : p<2831393
  · exact range2798625to2831393 prime mod lo h
  · exact range2831393to2864161 prime mod (by omega) hi
theorem range2733089to2864161 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2733089≤p) (hi : p<2864161) : Excludes 5687575723 p := by
  by_cases h : p<2798625
  · exact range2733089to2798625 prime mod lo h
  · exact range2798625to2864161 prime mod (by omega) hi
theorem range2602017to2864161 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2602017≤p) (hi : p<2864161) : Excludes 5687575723 p := by
  by_cases h : p<2733089
  · exact range2602017to2733089 prime mod lo h
  · exact range2733089to2864161 prime mod (by omega) hi
theorem range2864161to2880545 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2864161≤p) (hi : p<2880545) : Excludes 5687575723 p := by
  by_cases h : p<2872353
  · exact excludes358020 prime mod lo h
  · exact excludes359044 prime mod (by omega) hi
theorem range2880545to2896929 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2880545≤p) (hi : p<2896929) : Excludes 5687575723 p := by
  by_cases h : p<2888737
  · exact excludes360068 prime mod lo h
  · exact excludes361092 prime mod (by omega) hi
theorem range2864161to2896929 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2864161≤p) (hi : p<2896929) : Excludes 5687575723 p := by
  by_cases h : p<2880545
  · exact range2864161to2880545 prime mod lo h
  · exact range2880545to2896929 prime mod (by omega) hi
theorem range2896929to2913313 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2896929≤p) (hi : p<2913313) : Excludes 5687575723 p := by
  by_cases h : p<2905121
  · exact excludes362116 prime mod lo h
  · exact excludes363140 prime mod (by omega) hi
theorem range2913313to2929697 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2913313≤p) (hi : p<2929697) : Excludes 5687575723 p := by
  by_cases h : p<2921505
  · exact excludes364164 prime mod lo h
  · exact excludes365188 prime mod (by omega) hi
theorem range2896929to2929697 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2896929≤p) (hi : p<2929697) : Excludes 5687575723 p := by
  by_cases h : p<2913313
  · exact range2896929to2913313 prime mod lo h
  · exact range2913313to2929697 prime mod (by omega) hi
theorem range2864161to2929697 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2864161≤p) (hi : p<2929697) : Excludes 5687575723 p := by
  by_cases h : p<2896929
  · exact range2864161to2896929 prime mod lo h
  · exact range2896929to2929697 prime mod (by omega) hi
theorem range2929697to2946081 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2929697≤p) (hi : p<2946081) : Excludes 5687575723 p := by
  by_cases h : p<2937889
  · exact excludes366212 prime mod lo h
  · exact excludes367236 prime mod (by omega) hi
theorem range2946081to2962465 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2946081≤p) (hi : p<2962465) : Excludes 5687575723 p := by
  by_cases h : p<2954273
  · exact excludes368260 prime mod lo h
  · exact excludes369284 prime mod (by omega) hi
theorem range2929697to2962465 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2929697≤p) (hi : p<2962465) : Excludes 5687575723 p := by
  by_cases h : p<2946081
  · exact range2929697to2946081 prime mod lo h
  · exact range2946081to2962465 prime mod (by omega) hi
theorem range2962465to2978849 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2962465≤p) (hi : p<2978849) : Excludes 5687575723 p := by
  by_cases h : p<2970657
  · exact excludes370308 prime mod lo h
  · exact excludes371332 prime mod (by omega) hi
theorem range2978849to2995233 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2978849≤p) (hi : p<2995233) : Excludes 5687575723 p := by
  by_cases h : p<2987041
  · exact excludes372356 prime mod lo h
  · exact excludes373380 prime mod (by omega) hi
theorem range2962465to2995233 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2962465≤p) (hi : p<2995233) : Excludes 5687575723 p := by
  by_cases h : p<2978849
  · exact range2962465to2978849 prime mod lo h
  · exact range2978849to2995233 prime mod (by omega) hi
theorem range2929697to2995233 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2929697≤p) (hi : p<2995233) : Excludes 5687575723 p := by
  by_cases h : p<2962465
  · exact range2929697to2962465 prime mod lo h
  · exact range2962465to2995233 prime mod (by omega) hi
theorem range2864161to2995233 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2864161≤p) (hi : p<2995233) : Excludes 5687575723 p := by
  by_cases h : p<2929697
  · exact range2864161to2929697 prime mod lo h
  · exact range2929697to2995233 prime mod (by omega) hi
theorem range2995233to3011617 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2995233≤p) (hi : p<3011617) : Excludes 5687575723 p := by
  by_cases h : p<3003425
  · exact excludes374404 prime mod lo h
  · exact excludes375428 prime mod (by omega) hi
theorem range3011617to3028001 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3011617≤p) (hi : p<3028001) : Excludes 5687575723 p := by
  by_cases h : p<3019809
  · exact excludes376452 prime mod lo h
  · exact excludes377476 prime mod (by omega) hi
theorem range2995233to3028001 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2995233≤p) (hi : p<3028001) : Excludes 5687575723 p := by
  by_cases h : p<3011617
  · exact range2995233to3011617 prime mod lo h
  · exact range3011617to3028001 prime mod (by omega) hi
theorem range3028001to3044385 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3028001≤p) (hi : p<3044385) : Excludes 5687575723 p := by
  by_cases h : p<3036193
  · exact excludes378500 prime mod lo h
  · exact excludes379524 prime mod (by omega) hi
theorem range3044385to3060769 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3044385≤p) (hi : p<3060769) : Excludes 5687575723 p := by
  by_cases h : p<3052577
  · exact excludes380548 prime mod lo h
  · exact excludes381572 prime mod (by omega) hi
theorem range3028001to3060769 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3028001≤p) (hi : p<3060769) : Excludes 5687575723 p := by
  by_cases h : p<3044385
  · exact range3028001to3044385 prime mod lo h
  · exact range3044385to3060769 prime mod (by omega) hi
theorem range2995233to3060769 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2995233≤p) (hi : p<3060769) : Excludes 5687575723 p := by
  by_cases h : p<3028001
  · exact range2995233to3028001 prime mod lo h
  · exact range3028001to3060769 prime mod (by omega) hi
theorem range3060769to3077153 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3060769≤p) (hi : p<3077153) : Excludes 5687575723 p := by
  by_cases h : p<3068961
  · exact excludes382596 prime mod lo h
  · exact excludes383620 prime mod (by omega) hi
theorem range3077153to3093537 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3077153≤p) (hi : p<3093537) : Excludes 5687575723 p := by
  by_cases h : p<3085345
  · exact excludes384644 prime mod lo h
  · exact excludes385668 prime mod (by omega) hi
theorem range3060769to3093537 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3060769≤p) (hi : p<3093537) : Excludes 5687575723 p := by
  by_cases h : p<3077153
  · exact range3060769to3077153 prime mod lo h
  · exact range3077153to3093537 prime mod (by omega) hi
theorem range3093537to3109921 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3093537≤p) (hi : p<3109921) : Excludes 5687575723 p := by
  by_cases h : p<3101729
  · exact excludes386692 prime mod lo h
  · exact excludes387716 prime mod (by omega) hi
theorem range3109921to3126305 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3109921≤p) (hi : p<3126305) : Excludes 5687575723 p := by
  by_cases h : p<3118113
  · exact excludes388740 prime mod lo h
  · exact excludes389764 prime mod (by omega) hi
theorem range3093537to3126305 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3093537≤p) (hi : p<3126305) : Excludes 5687575723 p := by
  by_cases h : p<3109921
  · exact range3093537to3109921 prime mod lo h
  · exact range3109921to3126305 prime mod (by omega) hi
theorem range3060769to3126305 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 3060769≤p) (hi : p<3126305) : Excludes 5687575723 p := by
  by_cases h : p<3093537
  · exact range3060769to3093537 prime mod lo h
  · exact range3093537to3126305 prime mod (by omega) hi
theorem range2995233to3126305 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2995233≤p) (hi : p<3126305) : Excludes 5687575723 p := by
  by_cases h : p<3060769
  · exact range2995233to3060769 prime mod lo h
  · exact range3060769to3126305 prime mod (by omega) hi
theorem range2864161to3126305 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2864161≤p) (hi : p<3126305) : Excludes 5687575723 p := by
  by_cases h : p<2995233
  · exact range2864161to2995233 prime mod lo h
  · exact range2995233to3126305 prime mod (by omega) hi
theorem range2602017to3126305 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 2602017≤p) (hi : p<3126305) : Excludes 5687575723 p := by
  by_cases h : p<2864161
  · exact range2602017to2864161 prime mod lo h
  · exact range2864161to3126305 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound
