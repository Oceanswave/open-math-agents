import PrimeSqBlock43750to44134
import PrimeSqBlock44134to44518
import PrimeSqBlock44518to44902
import PrimeSqBlock44902to45286
import PrimeSqBlock45286to45670
import PrimeSqBlock45670to46054
import PrimeSqBlock46054to46438
import PrimeSqBlock46438to46822
import PrimeSqBlock46822to47206
import PrimeSqBlock47206to47590
import PrimeSqBlock47590to47974
import PrimeSqBlock47974to48358
import PrimeSqBlock48358to48742
import PrimeSqBlock48742to49126
import PrimeSqBlock49126to49510
import PrimeSqBlock49510to49894
import PrimeSqBlock49894to50278
import PrimeSqBlock50278to50662
import PrimeSqBlock50662to51046
import PrimeSqBlock51046to51430
import PrimeSqBlock51430to51814
import PrimeSqBlock51814to52198
import PrimeSqBlock52198to52582
import PrimeSqBlock52582to52966
import PrimeSqBlock52966to53350
import PrimeSqBlock53350to53734
import PrimeSqBlock53734to54118
import PrimeSqBlock54118to54502
import PrimeSqBlock54502to54886
import PrimeSqBlock54886to55270
import PrimeSqBlock55270to55654
import PrimeSqBlock55654to56038
import PrimeSqBlock56038to56422
import PrimeSqBlock56422to56806
import PrimeSqBlock56806to57190
import PrimeSqBlock57190to57574
import PrimeSqBlock57574to57958
import PrimeSqBlock57958to58342
import PrimeSqBlock58342to58726
import PrimeSqBlock58726to59110
import PrimeSqBlock59110to59494
import PrimeSqBlock59494to59878
import PrimeSqBlock59878to60262
import PrimeSqBlock60262to60646
import PrimeSqBlock60646to61030
import PrimeSqBlock61030to61414
import PrimeSqBlock61414to61798
import PrimeSqBlock61798to62182
import PrimeSqBlock62182to62500
namespace PowerfulEuclid.Cube.Primitive
theorem primes700001to1000001 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 700001≤p) (hi : p<1000001) : SquareGoal p := by
  by_cases h43750 : p<706145
  · exact primeSqFrom43750 pr mod (by omega) h43750
  by_cases h44134 : p<712289
  · exact primeSqFrom44134 pr mod (by omega) h44134
  by_cases h44518 : p<718433
  · exact primeSqFrom44518 pr mod (by omega) h44518
  by_cases h44902 : p<724577
  · exact primeSqFrom44902 pr mod (by omega) h44902
  by_cases h45286 : p<730721
  · exact primeSqFrom45286 pr mod (by omega) h45286
  by_cases h45670 : p<736865
  · exact primeSqFrom45670 pr mod (by omega) h45670
  by_cases h46054 : p<743009
  · exact primeSqFrom46054 pr mod (by omega) h46054
  by_cases h46438 : p<749153
  · exact primeSqFrom46438 pr mod (by omega) h46438
  by_cases h46822 : p<755297
  · exact primeSqFrom46822 pr mod (by omega) h46822
  by_cases h47206 : p<761441
  · exact primeSqFrom47206 pr mod (by omega) h47206
  by_cases h47590 : p<767585
  · exact primeSqFrom47590 pr mod (by omega) h47590
  by_cases h47974 : p<773729
  · exact primeSqFrom47974 pr mod (by omega) h47974
  by_cases h48358 : p<779873
  · exact primeSqFrom48358 pr mod (by omega) h48358
  by_cases h48742 : p<786017
  · exact primeSqFrom48742 pr mod (by omega) h48742
  by_cases h49126 : p<792161
  · exact primeSqFrom49126 pr mod (by omega) h49126
  by_cases h49510 : p<798305
  · exact primeSqFrom49510 pr mod (by omega) h49510
  by_cases h49894 : p<804449
  · exact primeSqFrom49894 pr mod (by omega) h49894
  by_cases h50278 : p<810593
  · exact primeSqFrom50278 pr mod (by omega) h50278
  by_cases h50662 : p<816737
  · exact primeSqFrom50662 pr mod (by omega) h50662
  by_cases h51046 : p<822881
  · exact primeSqFrom51046 pr mod (by omega) h51046
  by_cases h51430 : p<829025
  · exact primeSqFrom51430 pr mod (by omega) h51430
  by_cases h51814 : p<835169
  · exact primeSqFrom51814 pr mod (by omega) h51814
  by_cases h52198 : p<841313
  · exact primeSqFrom52198 pr mod (by omega) h52198
  by_cases h52582 : p<847457
  · exact primeSqFrom52582 pr mod (by omega) h52582
  by_cases h52966 : p<853601
  · exact primeSqFrom52966 pr mod (by omega) h52966
  by_cases h53350 : p<859745
  · exact primeSqFrom53350 pr mod (by omega) h53350
  by_cases h53734 : p<865889
  · exact primeSqFrom53734 pr mod (by omega) h53734
  by_cases h54118 : p<872033
  · exact primeSqFrom54118 pr mod (by omega) h54118
  by_cases h54502 : p<878177
  · exact primeSqFrom54502 pr mod (by omega) h54502
  by_cases h54886 : p<884321
  · exact primeSqFrom54886 pr mod (by omega) h54886
  by_cases h55270 : p<890465
  · exact primeSqFrom55270 pr mod (by omega) h55270
  by_cases h55654 : p<896609
  · exact primeSqFrom55654 pr mod (by omega) h55654
  by_cases h56038 : p<902753
  · exact primeSqFrom56038 pr mod (by omega) h56038
  by_cases h56422 : p<908897
  · exact primeSqFrom56422 pr mod (by omega) h56422
  by_cases h56806 : p<915041
  · exact primeSqFrom56806 pr mod (by omega) h56806
  by_cases h57190 : p<921185
  · exact primeSqFrom57190 pr mod (by omega) h57190
  by_cases h57574 : p<927329
  · exact primeSqFrom57574 pr mod (by omega) h57574
  by_cases h57958 : p<933473
  · exact primeSqFrom57958 pr mod (by omega) h57958
  by_cases h58342 : p<939617
  · exact primeSqFrom58342 pr mod (by omega) h58342
  by_cases h58726 : p<945761
  · exact primeSqFrom58726 pr mod (by omega) h58726
  by_cases h59110 : p<951905
  · exact primeSqFrom59110 pr mod (by omega) h59110
  by_cases h59494 : p<958049
  · exact primeSqFrom59494 pr mod (by omega) h59494
  by_cases h59878 : p<964193
  · exact primeSqFrom59878 pr mod (by omega) h59878
  by_cases h60262 : p<970337
  · exact primeSqFrom60262 pr mod (by omega) h60262
  by_cases h60646 : p<976481
  · exact primeSqFrom60646 pr mod (by omega) h60646
  by_cases h61030 : p<982625
  · exact primeSqFrom61030 pr mod (by omega) h61030
  by_cases h61414 : p<988769
  · exact primeSqFrom61414 pr mod (by omega) h61414
  by_cases h61798 : p<994913
  · exact primeSqFrom61798 pr mod (by omega) h61798
  exact primeSqFrom62182 pr mod (by omega) (by omega)
end PowerfulEuclid.Cube.Primitive
