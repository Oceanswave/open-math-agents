import PrimeSqBlock62500to63012
import PrimeSqBlock63012to63524
import PrimeSqBlock63524to64036
import PrimeSqBlock64036to64548
import PrimeSqBlock64548to65060
import PrimeSqBlock65060to65572
import PrimeSqBlock65572to66084
import PrimeSqBlock66084to66596
import PrimeSqBlock66596to67108
import PrimeSqBlock67108to67620
import PrimeSqBlock67620to68132
import PrimeSqBlock68132to68644
import PrimeSqBlock68644to69156
import PrimeSqBlock69156to69668
import PrimeSqBlock69668to70180
import PrimeSqBlock70180to70692
import PrimeSqBlock70692to71204
import PrimeSqBlock71204to71716
import PrimeSqBlock71716to72228
import PrimeSqBlock72228to72740
import PrimeSqBlock72740to73252
import PrimeSqBlock73252to73764
import PrimeSqBlock73764to74276
import PrimeSqBlock74276to74788
import PrimeSqBlock74788to75300
import PrimeSqBlock75300to75812
import PrimeSqBlock75812to76324
import PrimeSqBlock76324to76836
import PrimeSqBlock76836to77348
import PrimeSqBlock77348to77860
import PrimeSqBlock77860to78372
import PrimeSqBlock78372to78884
import PrimeSqBlock78884to79396
import PrimeSqBlock79396to79908
import PrimeSqBlock79908to80420
import PrimeSqBlock80420to80932
import PrimeSqBlock80932to81444
import PrimeSqBlock81444to81956
import PrimeSqBlock81956to82468
import PrimeSqBlock82468to82980
import PrimeSqBlock82980to83492
import PrimeSqBlock83492to84004
import PrimeSqBlock84004to84516
import PrimeSqBlock84516to85028
import PrimeSqBlock85028to85540
import PrimeSqBlock85540to86052
import PrimeSqBlock86052to86564
import PrimeSqBlock86564to87076
import PrimeSqBlock87076to87588
import PrimeSqBlock87588to88100
import PrimeSqBlock88100to88612
import PrimeSqBlock88612to89124
import PrimeSqBlock89124to89636
import PrimeSqBlock89636to90148
import PrimeSqBlock90148to90660
import PrimeSqBlock90660to91172
import PrimeSqBlock91172to91684
import PrimeSqBlock91684to92196
import PrimeSqBlock92196to92708
import PrimeSqBlock92708to93220
import PrimeSqBlock93220to93732
import PrimeSqBlock93732to94244
import PrimeSqBlock94244to94756
import PrimeSqBlock94756to95026
namespace PowerfulEuclid.Cube.Primitive
theorem primes1000001to1520417 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 1000001≤p) (hi : p<1520417) : SquareGoal p := by
  by_cases h62500 : p<1008193
  · exact primeSqFrom62500 pr mod (by omega) h62500
  by_cases h63012 : p<1016385
  · exact primeSqFrom63012 pr mod (by omega) h63012
  by_cases h63524 : p<1024577
  · exact primeSqFrom63524 pr mod (by omega) h63524
  by_cases h64036 : p<1032769
  · exact primeSqFrom64036 pr mod (by omega) h64036
  by_cases h64548 : p<1040961
  · exact primeSqFrom64548 pr mod (by omega) h64548
  by_cases h65060 : p<1049153
  · exact primeSqFrom65060 pr mod (by omega) h65060
  by_cases h65572 : p<1057345
  · exact primeSqFrom65572 pr mod (by omega) h65572
  by_cases h66084 : p<1065537
  · exact primeSqFrom66084 pr mod (by omega) h66084
  by_cases h66596 : p<1073729
  · exact primeSqFrom66596 pr mod (by omega) h66596
  by_cases h67108 : p<1081921
  · exact primeSqFrom67108 pr mod (by omega) h67108
  by_cases h67620 : p<1090113
  · exact primeSqFrom67620 pr mod (by omega) h67620
  by_cases h68132 : p<1098305
  · exact primeSqFrom68132 pr mod (by omega) h68132
  by_cases h68644 : p<1106497
  · exact primeSqFrom68644 pr mod (by omega) h68644
  by_cases h69156 : p<1114689
  · exact primeSqFrom69156 pr mod (by omega) h69156
  by_cases h69668 : p<1122881
  · exact primeSqFrom69668 pr mod (by omega) h69668
  by_cases h70180 : p<1131073
  · exact primeSqFrom70180 pr mod (by omega) h70180
  by_cases h70692 : p<1139265
  · exact primeSqFrom70692 pr mod (by omega) h70692
  by_cases h71204 : p<1147457
  · exact primeSqFrom71204 pr mod (by omega) h71204
  by_cases h71716 : p<1155649
  · exact primeSqFrom71716 pr mod (by omega) h71716
  by_cases h72228 : p<1163841
  · exact primeSqFrom72228 pr mod (by omega) h72228
  by_cases h72740 : p<1172033
  · exact primeSqFrom72740 pr mod (by omega) h72740
  by_cases h73252 : p<1180225
  · exact primeSqFrom73252 pr mod (by omega) h73252
  by_cases h73764 : p<1188417
  · exact primeSqFrom73764 pr mod (by omega) h73764
  by_cases h74276 : p<1196609
  · exact primeSqFrom74276 pr mod (by omega) h74276
  by_cases h74788 : p<1204801
  · exact primeSqFrom74788 pr mod (by omega) h74788
  by_cases h75300 : p<1212993
  · exact primeSqFrom75300 pr mod (by omega) h75300
  by_cases h75812 : p<1221185
  · exact primeSqFrom75812 pr mod (by omega) h75812
  by_cases h76324 : p<1229377
  · exact primeSqFrom76324 pr mod (by omega) h76324
  by_cases h76836 : p<1237569
  · exact primeSqFrom76836 pr mod (by omega) h76836
  by_cases h77348 : p<1245761
  · exact primeSqFrom77348 pr mod (by omega) h77348
  by_cases h77860 : p<1253953
  · exact primeSqFrom77860 pr mod (by omega) h77860
  by_cases h78372 : p<1262145
  · exact primeSqFrom78372 pr mod (by omega) h78372
  by_cases h78884 : p<1270337
  · exact primeSqFrom78884 pr mod (by omega) h78884
  by_cases h79396 : p<1278529
  · exact primeSqFrom79396 pr mod (by omega) h79396
  by_cases h79908 : p<1286721
  · exact primeSqFrom79908 pr mod (by omega) h79908
  by_cases h80420 : p<1294913
  · exact primeSqFrom80420 pr mod (by omega) h80420
  by_cases h80932 : p<1303105
  · exact primeSqFrom80932 pr mod (by omega) h80932
  by_cases h81444 : p<1311297
  · exact primeSqFrom81444 pr mod (by omega) h81444
  by_cases h81956 : p<1319489
  · exact primeSqFrom81956 pr mod (by omega) h81956
  by_cases h82468 : p<1327681
  · exact primeSqFrom82468 pr mod (by omega) h82468
  by_cases h82980 : p<1335873
  · exact primeSqFrom82980 pr mod (by omega) h82980
  by_cases h83492 : p<1344065
  · exact primeSqFrom83492 pr mod (by omega) h83492
  by_cases h84004 : p<1352257
  · exact primeSqFrom84004 pr mod (by omega) h84004
  by_cases h84516 : p<1360449
  · exact primeSqFrom84516 pr mod (by omega) h84516
  by_cases h85028 : p<1368641
  · exact primeSqFrom85028 pr mod (by omega) h85028
  by_cases h85540 : p<1376833
  · exact primeSqFrom85540 pr mod (by omega) h85540
  by_cases h86052 : p<1385025
  · exact primeSqFrom86052 pr mod (by omega) h86052
  by_cases h86564 : p<1393217
  · exact primeSqFrom86564 pr mod (by omega) h86564
  by_cases h87076 : p<1401409
  · exact primeSqFrom87076 pr mod (by omega) h87076
  by_cases h87588 : p<1409601
  · exact primeSqFrom87588 pr mod (by omega) h87588
  by_cases h88100 : p<1417793
  · exact primeSqFrom88100 pr mod (by omega) h88100
  by_cases h88612 : p<1425985
  · exact primeSqFrom88612 pr mod (by omega) h88612
  by_cases h89124 : p<1434177
  · exact primeSqFrom89124 pr mod (by omega) h89124
  by_cases h89636 : p<1442369
  · exact primeSqFrom89636 pr mod (by omega) h89636
  by_cases h90148 : p<1450561
  · exact primeSqFrom90148 pr mod (by omega) h90148
  by_cases h90660 : p<1458753
  · exact primeSqFrom90660 pr mod (by omega) h90660
  by_cases h91172 : p<1466945
  · exact primeSqFrom91172 pr mod (by omega) h91172
  by_cases h91684 : p<1475137
  · exact primeSqFrom91684 pr mod (by omega) h91684
  by_cases h92196 : p<1483329
  · exact primeSqFrom92196 pr mod (by omega) h92196
  by_cases h92708 : p<1491521
  · exact primeSqFrom92708 pr mod (by omega) h92708
  by_cases h93220 : p<1499713
  · exact primeSqFrom93220 pr mod (by omega) h93220
  by_cases h93732 : p<1507905
  · exact primeSqFrom93732 pr mod (by omega) h93732
  by_cases h94244 : p<1516097
  · exact primeSqFrom94244 pr mod (by omega) h94244
  exact primeSqFrom94756 pr mod (by omega) (by omega)
end PowerfulEuclid.Cube.Primitive
