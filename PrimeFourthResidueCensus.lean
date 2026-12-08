import NoeVerified
open private OMA.R_oeis_a121571_R1_H3_R1.count_by_residue from OMAReductions.R_oeis_a121571_R1_H3_R1
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
namespace FourthKernel.ResidueCensus
open Finset PrimeFourthCover OMA.S_oeis_a121571

/-- Number of positive exceptions for each residue modulo 240, in residue order. -/
def totals : Array ℕ := #[
  835468,1016130,1239377,1510517,1826686,2130445,2162133,1463599,620541,380525,
  336307,344751,384056,449770,541849,661688,811193,995479,1220921,1492927,
  1809510,2117734,2176898,1554392,741397,495106,467602,505361,581864,691954,
  835466,1016154,1239746,1513969,1851044,2268893,2787641,3414468,4161824,5053681,
  6102217,7324707,8746253,10390163,12277806,14437416,16895331,19679009,22826758,26378703,
  30392235,34927596,40055247,45830509,52292162,59489942,67474056,76306417,86048865,96767356,
  108537406,121428572,135507846,150855062,167580749,185810515,205690908,227394053,251099285,276969953,
  305203331,335963157,369427225,405774535,445189329,487818523,533815160,583362572,636636358,693809638,
  755107796,820736525,890916797,965891219,1045638562,1123960583,1076230561,226463300,3034186,749106,
  495109,467602,505361,581864,691954,835466,1016154,1239745,1513941,1850612,
  2264494,2753510,3202112,3139320,1888050,748064,495109,467602,505361,581864,
  691954,835466,1016154,1239746,1513969,1851044,2268893,2787641,3414468,4161824,
  5053681,6102217,7324707,8746253,10390163,12277806,14437416,16895331,19679009,22826758,
  26378703,30392235,34927596,40055247,45830509,52292162,59489942,67474056,76306417,86048865,
  96767356,108537406,121428572,135507846,150855062,167580748,185810429,205687352,227298024,249169768,
  247855669,93082930,3034126,749108,495111,467604,505363,581866,691956,835468,
  1016156,1239747,1513943,1850614,2264496,2753512,3202114,3139322,1888052,748066,
  495111,467604,505363,581866,691956,835468,1016156,1239748,1513971,1851046,
  2268895,2787643,3414470,4161826,5053683,6102219,7324709,8746255,10390165,12277808,
  14437418,16895333,19679011,22826760,26378705,30392237,34927598,40055249,45830511,52292164,
  59489944,67474058,76306419,86048867,96767358,108537408,121428574,135507848,150855064,167580751,
  185810517,205690910,227394055,251099287,276969955,305203333,335963159,369427227,405774537,445189331,
  487818525,533815162,583362574,636636360,693809640,755107798,820736527,890916799,965891221,1045638564,
  1123960585,1076230563,226463302,3034188,749108,495111,467604,505363,581866,691956]

private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem isolate (g : ℕ→ℕ) (h : (([86,87,231,232]:List ℕ).map g).sum=2605387726)
    (known : g 86=1076230561 ∧ g 231=1076230563 ∧ g 232=g 87+2) : g 87=226463300 := by
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
  omega

open scoped Classical in
private theorem count_at_87 : missed 87=226463300 := by
  let g := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have to_missed:g 87=missed 87:=@scalar 87 _
  exact to_missed.symm.trans (isolate g FourthKernel.result87 FourthKernel.other87)

private theorem block0 (r : ℕ) (lo : 0≤r) (hi : r<15) : missed r=totals[r]! := by
  interval_cases r
  · change missed 0=835468
    exact PrimeFourthUniversal.Mixed.Block0.count0
  · change missed 1=1016130
    exact PrimeFourthUniversal.Mixed.Block0.count1
  · change missed 2=1239377
    exact PrimeFourthUniversal.Mixed.Block0.count2
  · change missed 3=1510517
    exact PrimeFourthUniversal.Mixed.Block0.count3
  · change missed 4=1826686
    exact PrimeFourthUniversal.Mixed.Block0.count4
  · change missed 5=2130445
    exact PrimeFourthUniversal.Mixed.Block0.count5
  · change missed 6=2162133
    exact PrimeFourthUniversal.Mixed.Block0.count6
  · change missed 7=1463599
    exact PrimeFourthUniversal.Mixed.Block0.count7
  · change missed 8=620541
    exact PrimeFourthUniversal.Mixed.Block1.count8
  · change missed 9=380525
    exact PrimeFourthUniversal.Mixed.Block1.count9
  · change missed 10=336307
    exact PrimeFourthUniversal.Mixed.Block1.count10
  · change missed 11=344751
    exact PrimeFourthUniversal.Mixed.Block1.count11
  · change missed 12=384056
    exact PrimeFourthUniversal.Mixed.Block1.count12
  · change missed 13=449770
    exact PrimeFourthUniversal.Mixed.Block1.count13
  · change missed 14=541849
    exact PrimeFourthUniversal.Mixed.Block1.count14

private theorem block15 (r : ℕ) (lo : 15≤r) (hi : r<30) : missed r=totals[r]! := by
  interval_cases r
  · change missed 15=661688
    exact PrimeFourthUniversal.Mixed.Block1.count15
  · change missed 16=811193
    exact PrimeFourthUniversal.Mixed.Block2.count16
  · change missed 17=995479
    exact PrimeFourthUniversal.Mixed.Block2.count17
  · change missed 18=1220921
    exact PrimeFourthUniversal.Mixed.Block2.count18
  · change missed 19=1492927
    exact PrimeFourthUniversal.Mixed.Block2.count19
  · change missed 20=1809510
    exact PrimeFourthUniversal.Mixed.Block2.count20
  · change missed 21=2117734
    exact PrimeFourthUniversal.Mixed.Block2.count21
  · change missed 22=2176898
    exact PrimeFourthUniversal.Mixed.Block2.count22
  · change missed 23=1554392
    exact PrimeFourthUniversal.Mixed.Block2.count23
  · change missed 24=741397
    exact PrimeFourthUniversal.Mixed.Block3.count24
  · change missed 25=495106
    exact PrimeFourthUniversal.Mixed.Block3.count25
  · change missed 26=467602
    exact PrimeFourthUniversal.Mixed.Block3.count26
  · change missed 27=505361
    exact PrimeFourthUniversal.Mixed.Block3.count27
  · change missed 28=581864
    exact PrimeFourthUniversal.Mixed.Block3.count28
  · change missed 29=691954
    exact PrimeFourthUniversal.Mixed.Block3.count29

private theorem block30 (r : ℕ) (lo : 30≤r) (hi : r<45) : missed r=totals[r]! := by
  interval_cases r
  · change missed 30=835466
    exact PrimeFourthUniversal.Mixed.Block3.count30
  · change missed 31=1016154
    exact PrimeFourthUniversal.Mixed.Block3.count31
  · change missed 32=1239746
    exact PrimeFourthUniversal.Mixed.Block4.count32
  · change missed 33=1513969
    exact PrimeFourthUniversal.Mixed.Block4.count33
  · change missed 34=1851044
    exact PrimeFourthUniversal.Mixed.Block4.count34
  · change missed 35=2268893
    exact PrimeFourthUniversal.Mixed.Block4.count35
  · change missed 36=2787641
    exact PrimeFourthUniversal.Mixed.Block4.count36
  · change missed 37=3414468
    exact PrimeFourthUniversal.Mixed.Block4.count37
  · change missed 38=4161824
    exact PrimeFourthUniversal.Mixed.Block4.count38
  · change missed 39=5053681
    exact PrimeFourthUniversal.Mixed.Block4.count39
  · change missed 40=6102217
    exact PrimeFourthUniversal.Mixed.Block5.count40
  · change missed 41=7324707
    exact PrimeFourthUniversal.Mixed.Block5.count41
  · change missed 42=8746253
    exact PrimeFourthUniversal.Compact.Row26.count42
  · change missed 43=10390163
    exact PrimeFourthUniversal.Compact.Row27.count43
  · change missed 44=12277806
    exact PrimeFourthUniversal.Compact.Row28.count44

private theorem block45 (r : ℕ) (lo : 45≤r) (hi : r<60) : missed r=totals[r]! := by
  interval_cases r
  · change missed 45=14437416
    exact PrimeFourthUniversal.Compact.Row29.count45
  · change missed 46=16895331
    exact PrimeFourthUniversal.Compact.Row30.count46
  · change missed 47=19679009
    exact PrimeFourthUniversal.Compact.Row31.count47
  · change missed 48=22826758
    exact PrimeFourthUniversal.Compact.Row32.count48
  · change missed 49=26378703
    exact PrimeFourthUniversal.Compact.Row33.count49
  · change missed 50=30392235
    exact PrimeFourthUniversal.Compact.Row34.count50
  · change missed 51=34927596
    exact PrimeFourthUniversal.Compact.Row35.count51
  · change missed 52=40055247
    exact PrimeFourthUniversal.Compact.Row36.count52
  · change missed 53=45830509
    exact PrimeFourthUniversal.Compact.Row37.count53
  · change missed 54=52292162
    exact PrimeFourthUniversal.Compact.Row38.count54
  · change missed 55=59489942
    exact PrimeFourthUniversal.Compact.Row39.count55
  · change missed 56=67474056
    exact PrimeFourthUniversal.Compact.Row40.count56
  · change missed 57=76306417
    exact PrimeFourthUniversal.Compact.Row41.count57
  · change missed 58=86048865
    exact PrimeFourthUniversal.Compact.Row42.count58
  · change missed 59=96767356
    exact PrimeFourthUniversal.Compact.Row43.count59

private theorem block60 (r : ℕ) (lo : 60≤r) (hi : r<75) : missed r=totals[r]! := by
  interval_cases r
  · change missed 60=108537406
    exact PrimeFourthUniversal.Compact.Row44.count60
  · change missed 61=121428572
    exact PrimeFourthUniversal.Compact.Row45.count61
  · change missed 62=135507846
    exact PrimeFourthUniversal.Compact.Row46.count62
  · change missed 63=150855062
    exact PrimeFourthUniversal.Compact.Row47.count63
  · change missed 64=167580749
    exact PrimeFourthUniversal.Compact.Row48.count64
  · change missed 65=185810515
    exact PrimeFourthUniversal.Compact.Row49.count65
  · change missed 66=205690908
    exact PrimeFourthUniversal.Compact.Row50.count66
  · change missed 67=227394053
    exact PrimeFourthUniversal.Compact.Row51.count67
  · change missed 68=251099285
    exact Pure52.count68
  · change missed 69=276969953
    exact Pure53.count69
  · change missed 70=305203331
    exact Pure54.count70
  · change missed 71=335963157
    exact Pure55.count71
  · change missed 72=369427225
    exact Pure56.count72
  · change missed 73=405774535
    exact Pure57.count73
  · change missed 74=445189329
    exact Pure58.count74

private theorem block75 (r : ℕ) (lo : 75≤r) (hi : r<90) : missed r=totals[r]! := by
  interval_cases r
  · change missed 75=487818523
    exact Pure59.count75
  · change missed 76=533815160
    exact Pure60.count76
  · change missed 77=583362572
    exact Pure61.count77
  · change missed 78=636636358
    exact Pure62.count78
  · change missed 79=693809638
    exact Pure63.count79
  · change missed 80=755107796
    exact Pure64.count80
  · change missed 81=820736525
    exact PrimeFourthUniversal.Cross.Split81.count81
  · change missed 82=890916797
    exact PrimeFourthUniversal.Cross.Split82.count82
  · change missed 83=965891219
    exact PrimeFourthUniversal.Cross.Split83.count83
  · change missed 84=1045638562
    exact PrimeFourthUniversal.Cross.Mirror84.count84
  · change missed 85=1123960583
    exact PrimeFourthUniversal.Cross.Mirror85.count85
  · change missed 86=1076230561
    exact PrimeFourthUniversal.Cross.Split86.count86
  · change missed 87=226463300
    exact count_at_87
  · change missed 88=3034186
    exact PrimeFourthUniversal.Compact.Row7.count88
  · change missed 89=749106
    exact Pure8.count89

private theorem block90 (r : ℕ) (lo : 90≤r) (hi : r<105) : missed r=totals[r]! := by
  interval_cases r
  · change missed 90=495109
    exact PrimeFourthUniversal.Compact.Row9.count90
  · change missed 91=467602
    exact PrimeFourthUniversal.Mixed.Block5.count91
  · change missed 92=505361
    exact PrimeFourthUniversal.Mixed.Block5.count92
  · change missed 93=581864
    exact PrimeFourthUniversal.Mixed.Block5.count93
  · change missed 94=691954
    exact PrimeFourthUniversal.Mixed.Block5.count94
  · change missed 95=835466
    exact PrimeFourthUniversal.Mixed.Block5.count95
  · change missed 96=1016154
    exact PrimeFourthUniversal.Mixed.Block5.count96
  · change missed 97=1239745
    exact PrimeFourthUniversal.Mixed.Block6.count97
  · change missed 98=1513941
    exact PrimeFourthUniversal.Mixed.Block6.count98
  · change missed 99=1850612
    exact PrimeFourthUniversal.Mixed.Block6.count99
  · change missed 100=2264494
    exact PrimeFourthUniversal.Mixed.Block6.count100
  · change missed 101=2753510
    exact PrimeFourthUniversal.Mixed.Block6.count101
  · change missed 102=3202112
    exact PrimeFourthUniversal.Mixed.Block6.count102
  · change missed 103=3139320
    exact PrimeFourthUniversal.Mixed.Block6.count103
  · change missed 104=1888050
    exact PrimeFourthUniversal.Mixed.Block6.count104

private theorem block105 (r : ℕ) (lo : 105≤r) (hi : r<120) : missed r=totals[r]! := by
  interval_cases r
  · change missed 105=748064
    exact PrimeFourthUniversal.Mixed.Block7.count105
  · change missed 106=495109
    exact PrimeFourthUniversal.Mixed.Block7.count106
  · change missed 107=467602
    exact PrimeFourthUniversal.Mixed.Block7.count107
  · change missed 108=505361
    exact PrimeFourthUniversal.Mixed.Block7.count108
  · change missed 109=581864
    exact PrimeFourthUniversal.Mixed.Block7.count109
  · change missed 110=691954
    exact PrimeFourthUniversal.Mixed.Block7.count110
  · change missed 111=835466
    exact PrimeFourthUniversal.Mixed.Block7.count111
  · change missed 112=1016154
    exact PrimeFourthUniversal.Mixed.Block7.count112
  · change missed 113=1239746
    exact PrimeFourthUniversal.Mixed.Block8.count113
  · change missed 114=1513969
    exact PrimeFourthUniversal.Mixed.Block8.count114
  · change missed 115=1851044
    exact PrimeFourthUniversal.Mixed.Block8.count115
  · change missed 116=2268893
    exact PrimeFourthUniversal.Mixed.Block8.count116
  · change missed 117=2787641
    exact PrimeFourthUniversal.Mixed.Block8.count117
  · change missed 118=3414468
    exact PrimeFourthUniversal.Mixed.Block8.count118
  · change missed 119=4161824
    exact PrimeFourthUniversal.Mixed.Block8.count119

private theorem block120 (r : ℕ) (lo : 120≤r) (hi : r<135) : missed r=totals[r]! := by
  interval_cases r
  · change missed 120=5053681
    exact PrimeFourthUniversal.Mixed.Block8.count120
  · change missed 121=6102217
    exact PrimeFourthUniversal.Mixed.Block9.count121
  · change missed 122=7324707
    exact PrimeFourthUniversal.Mixed.Block9.count122
  · change missed 123=8746253
    exact PrimeFourthUniversal.Compact.Row26.count123
  · change missed 124=10390163
    exact PrimeFourthUniversal.Compact.Row27.count124
  · change missed 125=12277806
    exact PrimeFourthUniversal.Compact.Row28.count125
  · change missed 126=14437416
    exact PrimeFourthUniversal.Compact.Row29.count126
  · change missed 127=16895331
    exact PrimeFourthUniversal.Compact.Row30.count127
  · change missed 128=19679009
    exact PrimeFourthUniversal.Compact.Row31.count128
  · change missed 129=22826758
    exact PrimeFourthUniversal.Compact.Row32.count129
  · change missed 130=26378703
    exact PrimeFourthUniversal.Compact.Row33.count130
  · change missed 131=30392235
    exact PrimeFourthUniversal.Compact.Row34.count131
  · change missed 132=34927596
    exact PrimeFourthUniversal.Compact.Row35.count132
  · change missed 133=40055247
    exact PrimeFourthUniversal.Compact.Row36.count133
  · change missed 134=45830509
    exact PrimeFourthUniversal.Compact.Row37.count134

private theorem block135 (r : ℕ) (lo : 135≤r) (hi : r<150) : missed r=totals[r]! := by
  interval_cases r
  · change missed 135=52292162
    exact PrimeFourthUniversal.Compact.Row38.count135
  · change missed 136=59489942
    exact PrimeFourthUniversal.Compact.Row39.count136
  · change missed 137=67474056
    exact PrimeFourthUniversal.Compact.Row40.count137
  · change missed 138=76306417
    exact PrimeFourthUniversal.Compact.Row41.count138
  · change missed 139=86048865
    exact PrimeFourthUniversal.Compact.Row42.count139
  · change missed 140=96767356
    exact PrimeFourthUniversal.Compact.Row43.count140
  · change missed 141=108537406
    exact PrimeFourthUniversal.Compact.Row44.count141
  · change missed 142=121428572
    exact PrimeFourthUniversal.Compact.Row45.count142
  · change missed 143=135507846
    exact PrimeFourthUniversal.Compact.Row46.count143
  · change missed 144=150855062
    exact PrimeFourthUniversal.Compact.Row47.count144
  · change missed 145=167580748
    exact PrimeFourthCover.missed145
  · change missed 146=185810429
    exact PrimeFourthCover.missed146
  · change missed 147=205687352
    exact PrimeFourthCover.missed147
  · change missed 148=227298024
    exact PrimeFourthCover.missed148
  · change missed 149=249169768
    exact PrimeFourthCover.missed149

private theorem block150 (r : ℕ) (lo : 150≤r) (hi : r<165) : missed r=totals[r]! := by
  interval_cases r
  · change missed 150=247855669
    exact PrimeFourthCover.missed150
  · change missed 151=93082930
    exact PrimeFourthCover.missed151
  · change missed 152=3034126
    exact PrimeFourthCover.missed152
  · change missed 153=749108
    exact Pure8.count153
  · change missed 154=495111
    exact PrimeFourthUniversal.Compact.Row9.count154
  · change missed 155=467604
    exact PrimeFourthUniversal.Mixed.Block9.count155
  · change missed 156=505363
    exact PrimeFourthUniversal.Mixed.Block9.count156
  · change missed 157=581866
    exact PrimeFourthUniversal.Mixed.Block9.count157
  · change missed 158=691956
    exact PrimeFourthUniversal.Mixed.Block9.count158
  · change missed 159=835468
    exact PrimeFourthUniversal.Mixed.Block9.count159
  · change missed 160=1016156
    exact PrimeFourthUniversal.Mixed.Block9.count160
  · change missed 161=1239747
    exact PrimeFourthUniversal.Mixed.Block10.count161
  · change missed 162=1513943
    exact PrimeFourthUniversal.Mixed.Block10.count162
  · change missed 163=1850614
    exact PrimeFourthUniversal.Mixed.Block10.count163
  · change missed 164=2264496
    exact PrimeFourthUniversal.Mixed.Block10.count164

private theorem block165 (r : ℕ) (lo : 165≤r) (hi : r<180) : missed r=totals[r]! := by
  interval_cases r
  · change missed 165=2753512
    exact PrimeFourthUniversal.Mixed.Block10.count165
  · change missed 166=3202114
    exact PrimeFourthUniversal.Mixed.Block10.count166
  · change missed 167=3139322
    exact PrimeFourthUniversal.Mixed.Block10.count167
  · change missed 168=1888052
    exact PrimeFourthUniversal.Mixed.Block10.count168
  · change missed 169=748066
    exact PrimeFourthUniversal.Mixed.Block11.count169
  · change missed 170=495111
    exact PrimeFourthUniversal.Mixed.Block11.count170
  · change missed 171=467604
    exact PrimeFourthUniversal.Mixed.Block11.count171
  · change missed 172=505363
    exact PrimeFourthUniversal.Mixed.Block11.count172
  · change missed 173=581866
    exact PrimeFourthUniversal.Mixed.Block11.count173
  · change missed 174=691956
    exact PrimeFourthUniversal.Mixed.Block11.count174
  · change missed 175=835468
    exact PrimeFourthUniversal.Mixed.Block11.count175
  · change missed 176=1016156
    exact PrimeFourthUniversal.Mixed.Block11.count176
  · change missed 177=1239748
    exact PrimeFourthUniversal.Mixed.Block12.count177
  · change missed 178=1513971
    exact PrimeFourthUniversal.Mixed.Block12.count178
  · change missed 179=1851046
    exact PrimeFourthUniversal.Mixed.Block12.count179

private theorem block180 (r : ℕ) (lo : 180≤r) (hi : r<195) : missed r=totals[r]! := by
  interval_cases r
  · change missed 180=2268895
    exact PrimeFourthUniversal.Mixed.Block12.count180
  · change missed 181=2787643
    exact PrimeFourthUniversal.Mixed.Block12.count181
  · change missed 182=3414470
    exact PrimeFourthUniversal.Mixed.Block12.count182
  · change missed 183=4161826
    exact PrimeFourthUniversal.Mixed.Block12.count183
  · change missed 184=5053683
    exact PrimeFourthUniversal.Mixed.Block12.count184
  · change missed 185=6102219
    exact PrimeFourthUniversal.Mixed.Block13.count185
  · change missed 186=7324709
    exact PrimeFourthUniversal.Mixed.Block13.count186
  · change missed 187=8746255
    exact PrimeFourthUniversal.Compact.Row26.count187
  · change missed 188=10390165
    exact PrimeFourthUniversal.Compact.Row27.count188
  · change missed 189=12277808
    exact PrimeFourthUniversal.Compact.Row28.count189
  · change missed 190=14437418
    exact PrimeFourthUniversal.Compact.Row29.count190
  · change missed 191=16895333
    exact PrimeFourthUniversal.Compact.Row30.count191
  · change missed 192=19679011
    exact PrimeFourthUniversal.Compact.Row31.count192
  · change missed 193=22826760
    exact PrimeFourthUniversal.Compact.Row32.count193
  · change missed 194=26378705
    exact PrimeFourthUniversal.Compact.Row33.count194

private theorem block195 (r : ℕ) (lo : 195≤r) (hi : r<210) : missed r=totals[r]! := by
  interval_cases r
  · change missed 195=30392237
    exact PrimeFourthUniversal.Compact.Row34.count195
  · change missed 196=34927598
    exact PrimeFourthUniversal.Compact.Row35.count196
  · change missed 197=40055249
    exact PrimeFourthUniversal.Compact.Row36.count197
  · change missed 198=45830511
    exact PrimeFourthUniversal.Compact.Row37.count198
  · change missed 199=52292164
    exact PrimeFourthUniversal.Compact.Row38.count199
  · change missed 200=59489944
    exact PrimeFourthUniversal.Compact.Row39.count200
  · change missed 201=67474058
    exact PrimeFourthUniversal.Compact.Row40.count201
  · change missed 202=76306419
    exact PrimeFourthUniversal.Compact.Row41.count202
  · change missed 203=86048867
    exact PrimeFourthUniversal.Compact.Row42.count203
  · change missed 204=96767358
    exact PrimeFourthUniversal.Compact.Row43.count204
  · change missed 205=108537408
    exact PrimeFourthUniversal.Compact.Row44.count205
  · change missed 206=121428574
    exact PrimeFourthUniversal.Compact.Row45.count206
  · change missed 207=135507848
    exact PrimeFourthUniversal.Compact.Row46.count207
  · change missed 208=150855064
    exact PrimeFourthUniversal.Compact.Row47.count208
  · change missed 209=167580751
    exact PrimeFourthUniversal.Compact.Row48.count209

private theorem block210 (r : ℕ) (lo : 210≤r) (hi : r<225) : missed r=totals[r]! := by
  interval_cases r
  · change missed 210=185810517
    exact PrimeFourthUniversal.Compact.Row49.count210
  · change missed 211=205690910
    exact PrimeFourthUniversal.Compact.Row50.count211
  · change missed 212=227394055
    exact PrimeFourthUniversal.Compact.Row51.count212
  · change missed 213=251099287
    exact Pure52.count213
  · change missed 214=276969955
    exact Pure53.count214
  · change missed 215=305203333
    exact Pure54.count215
  · change missed 216=335963159
    exact Pure55.count216
  · change missed 217=369427227
    exact Pure56.count217
  · change missed 218=405774537
    exact Pure57.count218
  · change missed 219=445189331
    exact Pure58.count219
  · change missed 220=487818525
    exact Pure59.count220
  · change missed 221=533815162
    exact Pure60.count221
  · change missed 222=583362574
    exact Pure61.count222
  · change missed 223=636636360
    exact Pure62.count223
  · change missed 224=693809640
    exact Pure63.count224

private theorem block225 (r : ℕ) (lo : 225≤r) (hi : r<240) : missed r=totals[r]! := by
  interval_cases r
  · change missed 225=755107798
    exact Pure64.count225
  · change missed 226=820736527
    exact by rw [PrimeFourthUniversal.pair81,PrimeFourthUniversal.Cross.Split81.count81]
  · change missed 227=890916799
    exact by rw [PrimeFourthUniversal.pair82,PrimeFourthUniversal.Cross.Split82.count82]
  · change missed 228=965891221
    exact by rw [PrimeFourthUniversal.pair83,PrimeFourthUniversal.Cross.Split83.count83]
  · change missed 229=1045638564
    exact by rw [PrimeFourthUniversal.pair84,PrimeFourthUniversal.Cross.Mirror84.count84]
  · change missed 230=1123960585
    exact by rw [PrimeFourthUniversal.pair85,PrimeFourthUniversal.Cross.Mirror85.count85]
  · change missed 231=1076230563
    exact by rw [PrimeFourthUniversal.pair86,PrimeFourthUniversal.Cross.Split86.count86]
  · change missed 232=226463302
    exact by rw [PrimeFourthUniversal.pair87,count_at_87]
  · change missed 233=3034188
    exact by rw [PrimeFourthUniversal.pair88,PrimeFourthUniversal.Compact.Row7.count88]
  · change missed 234=749108
    exact Pure8.count234
  · change missed 235=495111
    exact PrimeFourthUniversal.Compact.Row9.count235
  · change missed 236=467604
    exact PrimeFourthUniversal.Mixed.Block13.count236
  · change missed 237=505363
    exact PrimeFourthUniversal.Mixed.Block13.count237
  · change missed 238=581866
    exact PrimeFourthUniversal.Mixed.Block13.count238
  · change missed 239=691956
    exact PrimeFourthUniversal.Mixed.Block13.count239

theorem table_proof (r : ℕ) (fit : r<240) : missed r=totals[r]! := by
  by_cases h0:r<15
  · exact block0 _ (by omega) h0
  by_cases h15:r<30
  · exact block15 _ (by omega) h15
  by_cases h30:r<45
  · exact block30 _ (by omega) h30
  by_cases h45:r<60
  · exact block45 _ (by omega) h45
  by_cases h60:r<75
  · exact block60 _ (by omega) h60
  by_cases h75:r<90
  · exact block75 _ (by omega) h75
  by_cases h90:r<105
  · exact block90 _ (by omega) h90
  by_cases h105:r<120
  · exact block105 _ (by omega) h105
  by_cases h120:r<135
  · exact block120 _ (by omega) h120
  by_cases h135:r<150
  · exact block135 _ (by omega) h135
  by_cases h150:r<165
  · exact block150 _ (by omega) h150
  by_cases h165:r<180
  · exact block165 _ (by omega) h165
  by_cases h180:r<195
  · exact block180 _ (by omega) h180
  by_cases h195:r<210
  · exact block195 _ (by omega) h195
  by_cases h210:r<225
  · exact block210 _ (by omega) h210
  exact block225 _ (by omega) fit

open scoped Classical in
theorem filtered_count (T : Finset ℕ) :
    {m : ℕ | 0 < m ∧ ¬Rep m ∧ m%240∈T}.ncard =
      ∑ r∈range 240,if r∈T then totals[r]! else 0 := by
  classical
  let P:=fun m : ℕ=>0 < m ∧ ¬Rep m ∧ m%240∈T
  have bounded:{m | P m}={m | m≤340250525752 ∧ P m}:=by
    ext m
    constructor
    · intro h
      refine ⟨?_,h⟩
      by_contra! high
      exact h.2.1 (NoePrior.upper m high)
    · exact fun h=>h.2
  change {m | P m}.ncard=_
  rw [bounded,OMA.R_oeis_a121571_R1_H3_R1.count_by_residue P 340250525752]
  apply Finset.sum_congr rfl
  intro r rmem
  have fit:=mem_range.mp rmem
  have md (q:ℕ):(240*q+r)%240=r:=by omega
  by_cases ok:r∈T
  · rw [if_pos ok,←table_proof r fit]
    unfold missed
    apply congrArg Finset.card
    ext q
    simp only [Finset.mem_filter,P,md,ok,and_true]
  · rw [if_neg ok]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q h
    exact ok (md q ▸ (mem_filter.mp h).2.2.2.2)

theorem residue_count (r : ℕ) (fit : r<240) :
    {m : ℕ | 0 < m ∧ ¬Rep m ∧ m%240=r}.ncard=totals[r]! := by
  simpa only [mem_singleton,Finset.sum_ite_eq',mem_range,if_pos fit] using filtered_count {r}

def parityClass (p : ℕ) := (Finset.range 240).filter (fun r=>r%2=p)
theorem parity_count (p : ℕ) :
    {m : ℕ | 0 < m ∧ ¬Rep m ∧ m%2=p}.ncard = ∑ r∈range 240,if r∈parityClass p then totals[r]! else 0 := by
  have eq:{m : ℕ | 0 < m ∧ ¬Rep m ∧ m%2=p}={m : ℕ | 0 < m ∧ ¬Rep m ∧ m%240∈parityClass p}:=by
    ext m
    have small:m%240<240:=Nat.mod_lt _ (by decide)
    have same:(m%240)%2=m%2:=Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 240)
    simp only [Set.mem_ofPred_eq,parityClass,mem_filter,mem_range,small,true_and,same]
  rw [eq];exact filtered_count _
theorem missing_by_parity :
    {m : ℕ | 0 < m ∧ ¬Rep m ∧ m%2=0}.ncard=15679813863 ∧
    {m : ℕ | 0 < m ∧ ¬Rep m ∧ m%2=1}.ncard=15652524441 := by
  rw [parity_count,parity_count]
  decide +kernel
theorem extreme_residues : ∀ r : Fin 240,
    (totals[r.val]!≤336307 ↔ r.val=10) ∧ (1123960585≤totals[r.val]! ↔ r.val=230) := by
  decide +kernel
#print axioms filtered_count
#print axioms missing_by_parity
#print axioms extreme_residues
end FourthKernel.ResidueCensus
