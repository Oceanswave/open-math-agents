import PrimeComp87500x384
import PrimeComp87884x384
import PrimeComp88268x384
import PrimeComp88652x384
import PrimeComp89036x384
import PrimeComp89420x384
import PrimeComp89804x384
import PrimeComp90188x384
import PrimeComp90572x384
import PrimeComp90956x384
import PrimeComp91340x384
import PrimeComp91724x384
import PrimeComp92108x384
import PrimeComp92492x384
import PrimeComp92876x384
import PrimeComp93260x384
import PrimeComp93644x384
import PrimeComp94028x384
import PrimeComp94412x384
import PrimeComp94796x384
import PrimeComp95180x384
import PrimeComp95564x384
import PrimeComp95948x384
import PrimeComp96332x384
import PrimeComp96716x384
import PrimeComp97100x384
import PrimeComp97484x384
import PrimeComp97868x384
import PrimeComp98252x384
import PrimeComp98636x384
import PrimeComp99020x384
import PrimeComp99404x384
import PrimeComp99788x384
import PrimeComp100172x384
import PrimeComp100556x384
import PrimeComp100940x384
import PrimeComp101324x384
import PrimeComp101708x384
import PrimeComp102092x384
import PrimeComp102476x384
import PrimeComp102860x384
import PrimeComp103244x384
import PrimeComp103628x384
import PrimeComp104012x384
import PrimeComp104396x384
import PrimeComp104780x384
import PrimeComp105164x384
import PrimeComp105548x384
import PrimeComp105932x384
import PrimeComp106316x384
import PrimeComp106700x384
import PrimeComp107084x384
import PrimeComp107468x384
import PrimeComp107852x384
import PrimeComp108236x384
import PrimeComp108620x384
import PrimeComp109004x384
import PrimeComp109388x384
import PrimeComp109772x384
import PrimeComp110156x384
import PrimeComp110540x384
import PrimeComp110924x384
import PrimeComp111308x384
import PrimeComp111692x384
import PrimeComp112076x384
import PrimeComp112460x384
import PrimeComp112844x384
import PrimeComp113228x384
import PrimeComp113612x384
import PrimeComp113996x384
import PrimeComp114380x384
import PrimeComp114764x384
import PrimeComp115148x384
import PrimeComp115532x384
import PrimeComp115916x384
import PrimeComp116300x384
import PrimeComp116684x384
import PrimeComp117068x384
import PrimeComp117452x384
import PrimeComp117836x384
import PrimeComp118220x384
import PrimeComp118604x384
import PrimeComp118988x384
import PrimeComp119372x384
import PrimeComp119756x384
import PrimeComp120140x384
import PrimeComp120524x384
import PrimeComp120908x384
import PrimeComp121292x384
import PrimeComp121676x384
import PrimeComp122060x384
import PrimeComp122444x384
import PrimeComp122828x384
import PrimeComp123212x384
import PrimeComp123596x384
import PrimeComp123980x384
import PrimeComp124364x384
import PrimeComp124748x252
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
theorem factors700001to1000001 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 700001≤d) (hi : d<1000001) : ExcludesThrough 4096 d := by
  by_cases h87500 : d<703073
  · exact primeComp87500 pr mod (by omega) h87500
  by_cases h87884 : d<706145
  · exact primeComp87884 pr mod (by omega) h87884
  by_cases h88268 : d<709217
  · exact primeComp88268 pr mod (by omega) h88268
  by_cases h88652 : d<712289
  · exact primeComp88652 pr mod (by omega) h88652
  by_cases h89036 : d<715361
  · exact primeComp89036 pr mod (by omega) h89036
  by_cases h89420 : d<718433
  · exact primeComp89420 pr mod (by omega) h89420
  by_cases h89804 : d<721505
  · exact primeComp89804 pr mod (by omega) h89804
  by_cases h90188 : d<724577
  · exact primeComp90188 pr mod (by omega) h90188
  by_cases h90572 : d<727649
  · exact primeComp90572 pr mod (by omega) h90572
  by_cases h90956 : d<730721
  · exact primeComp90956 pr mod (by omega) h90956
  by_cases h91340 : d<733793
  · exact primeComp91340 pr mod (by omega) h91340
  by_cases h91724 : d<736865
  · exact primeComp91724 pr mod (by omega) h91724
  by_cases h92108 : d<739937
  · exact primeComp92108 pr mod (by omega) h92108
  by_cases h92492 : d<743009
  · exact primeComp92492 pr mod (by omega) h92492
  by_cases h92876 : d<746081
  · exact primeComp92876 pr mod (by omega) h92876
  by_cases h93260 : d<749153
  · exact primeComp93260 pr mod (by omega) h93260
  by_cases h93644 : d<752225
  · exact primeComp93644 pr mod (by omega) h93644
  by_cases h94028 : d<755297
  · exact primeComp94028 pr mod (by omega) h94028
  by_cases h94412 : d<758369
  · exact primeComp94412 pr mod (by omega) h94412
  by_cases h94796 : d<761441
  · exact primeComp94796 pr mod (by omega) h94796
  by_cases h95180 : d<764513
  · exact primeComp95180 pr mod (by omega) h95180
  by_cases h95564 : d<767585
  · exact primeComp95564 pr mod (by omega) h95564
  by_cases h95948 : d<770657
  · exact primeComp95948 pr mod (by omega) h95948
  by_cases h96332 : d<773729
  · exact primeComp96332 pr mod (by omega) h96332
  by_cases h96716 : d<776801
  · exact primeComp96716 pr mod (by omega) h96716
  by_cases h97100 : d<779873
  · exact primeComp97100 pr mod (by omega) h97100
  by_cases h97484 : d<782945
  · exact primeComp97484 pr mod (by omega) h97484
  by_cases h97868 : d<786017
  · exact primeComp97868 pr mod (by omega) h97868
  by_cases h98252 : d<789089
  · exact primeComp98252 pr mod (by omega) h98252
  by_cases h98636 : d<792161
  · exact primeComp98636 pr mod (by omega) h98636
  by_cases h99020 : d<795233
  · exact primeComp99020 pr mod (by omega) h99020
  by_cases h99404 : d<798305
  · exact primeComp99404 pr mod (by omega) h99404
  by_cases h99788 : d<801377
  · exact primeComp99788 pr mod (by omega) h99788
  by_cases h100172 : d<804449
  · exact primeComp100172 pr mod (by omega) h100172
  by_cases h100556 : d<807521
  · exact primeComp100556 pr mod (by omega) h100556
  by_cases h100940 : d<810593
  · exact primeComp100940 pr mod (by omega) h100940
  by_cases h101324 : d<813665
  · exact primeComp101324 pr mod (by omega) h101324
  by_cases h101708 : d<816737
  · exact primeComp101708 pr mod (by omega) h101708
  by_cases h102092 : d<819809
  · exact primeComp102092 pr mod (by omega) h102092
  by_cases h102476 : d<822881
  · exact primeComp102476 pr mod (by omega) h102476
  by_cases h102860 : d<825953
  · exact primeComp102860 pr mod (by omega) h102860
  by_cases h103244 : d<829025
  · exact primeComp103244 pr mod (by omega) h103244
  by_cases h103628 : d<832097
  · exact primeComp103628 pr mod (by omega) h103628
  by_cases h104012 : d<835169
  · exact primeComp104012 pr mod (by omega) h104012
  by_cases h104396 : d<838241
  · exact primeComp104396 pr mod (by omega) h104396
  by_cases h104780 : d<841313
  · exact primeComp104780 pr mod (by omega) h104780
  by_cases h105164 : d<844385
  · exact primeComp105164 pr mod (by omega) h105164
  by_cases h105548 : d<847457
  · exact primeComp105548 pr mod (by omega) h105548
  by_cases h105932 : d<850529
  · exact primeComp105932 pr mod (by omega) h105932
  by_cases h106316 : d<853601
  · exact primeComp106316 pr mod (by omega) h106316
  by_cases h106700 : d<856673
  · exact primeComp106700 pr mod (by omega) h106700
  by_cases h107084 : d<859745
  · exact primeComp107084 pr mod (by omega) h107084
  by_cases h107468 : d<862817
  · exact primeComp107468 pr mod (by omega) h107468
  by_cases h107852 : d<865889
  · exact primeComp107852 pr mod (by omega) h107852
  by_cases h108236 : d<868961
  · exact primeComp108236 pr mod (by omega) h108236
  by_cases h108620 : d<872033
  · exact primeComp108620 pr mod (by omega) h108620
  by_cases h109004 : d<875105
  · exact primeComp109004 pr mod (by omega) h109004
  by_cases h109388 : d<878177
  · exact primeComp109388 pr mod (by omega) h109388
  by_cases h109772 : d<881249
  · exact primeComp109772 pr mod (by omega) h109772
  by_cases h110156 : d<884321
  · exact primeComp110156 pr mod (by omega) h110156
  by_cases h110540 : d<887393
  · exact primeComp110540 pr mod (by omega) h110540
  by_cases h110924 : d<890465
  · exact primeComp110924 pr mod (by omega) h110924
  by_cases h111308 : d<893537
  · exact primeComp111308 pr mod (by omega) h111308
  by_cases h111692 : d<896609
  · exact primeComp111692 pr mod (by omega) h111692
  by_cases h112076 : d<899681
  · exact primeComp112076 pr mod (by omega) h112076
  by_cases h112460 : d<902753
  · exact primeComp112460 pr mod (by omega) h112460
  by_cases h112844 : d<905825
  · exact primeComp112844 pr mod (by omega) h112844
  by_cases h113228 : d<908897
  · exact primeComp113228 pr mod (by omega) h113228
  by_cases h113612 : d<911969
  · exact primeComp113612 pr mod (by omega) h113612
  by_cases h113996 : d<915041
  · exact primeComp113996 pr mod (by omega) h113996
  by_cases h114380 : d<918113
  · exact primeComp114380 pr mod (by omega) h114380
  by_cases h114764 : d<921185
  · exact primeComp114764 pr mod (by omega) h114764
  by_cases h115148 : d<924257
  · exact primeComp115148 pr mod (by omega) h115148
  by_cases h115532 : d<927329
  · exact primeComp115532 pr mod (by omega) h115532
  by_cases h115916 : d<930401
  · exact primeComp115916 pr mod (by omega) h115916
  by_cases h116300 : d<933473
  · exact primeComp116300 pr mod (by omega) h116300
  by_cases h116684 : d<936545
  · exact primeComp116684 pr mod (by omega) h116684
  by_cases h117068 : d<939617
  · exact primeComp117068 pr mod (by omega) h117068
  by_cases h117452 : d<942689
  · exact primeComp117452 pr mod (by omega) h117452
  by_cases h117836 : d<945761
  · exact primeComp117836 pr mod (by omega) h117836
  by_cases h118220 : d<948833
  · exact primeComp118220 pr mod (by omega) h118220
  by_cases h118604 : d<951905
  · exact primeComp118604 pr mod (by omega) h118604
  by_cases h118988 : d<954977
  · exact primeComp118988 pr mod (by omega) h118988
  by_cases h119372 : d<958049
  · exact primeComp119372 pr mod (by omega) h119372
  by_cases h119756 : d<961121
  · exact primeComp119756 pr mod (by omega) h119756
  by_cases h120140 : d<964193
  · exact primeComp120140 pr mod (by omega) h120140
  by_cases h120524 : d<967265
  · exact primeComp120524 pr mod (by omega) h120524
  by_cases h120908 : d<970337
  · exact primeComp120908 pr mod (by omega) h120908
  by_cases h121292 : d<973409
  · exact primeComp121292 pr mod (by omega) h121292
  by_cases h121676 : d<976481
  · exact primeComp121676 pr mod (by omega) h121676
  by_cases h122060 : d<979553
  · exact primeComp122060 pr mod (by omega) h122060
  by_cases h122444 : d<982625
  · exact primeComp122444 pr mod (by omega) h122444
  by_cases h122828 : d<985697
  · exact primeComp122828 pr mod (by omega) h122828
  by_cases h123212 : d<988769
  · exact primeComp123212 pr mod (by omega) h123212
  by_cases h123596 : d<991841
  · exact primeComp123596 pr mod (by omega) h123596
  by_cases h123980 : d<994913
  · exact primeComp123980 pr mod (by omega) h123980
  by_cases h124364 : d<997985
  · exact primeComp124364 pr mod (by omega) h124364
  exact primeComp124748 pr mod (by omega) (by omega)
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
