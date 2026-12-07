import ThreePrefixBounds
import SmallSquare0
import SmallSquare5
import SmallSquare10
import SmallSquare15
import SmallSquare20
import SmallSquare25
import SmallSquare30
import SmallSquare35
import SmallSquare40
import SmallSquare45
import SmallSquare50
import SmallSquare55
import SmallSquare60
import SmallSquare65
import SmallSquare70
import SmallSquare75
import SmallSquare80
import SmallSquare85
import SmallSquare90
import SmallSquare95
import SmallSquare100
import SmallSquare105
import SmallSquare110
import SmallSquare115
import SmallSquare120
import SmallSquare125
import SmallSquare130
import SmallSquare135
import SmallSquare140
import SmallSquare145
import SmallSquare150
import SmallSquare155
namespace PowerfulEuclid.Three
open PowerfulEuclid.Cube
def primitiveSmall := Four.smalls.filter fun v=>v%16==1
private def values : List ℕ := [1500641,1495201,1489489,1480513,1477249,1473169,1472353,1463249,1456033,1452769,1450129,1446241,1443569,1441889,1436993,1420673,1417681,1401089,1399729,1389121,1380689,1377809,1361377,1353697,1343857,1333361,1325201,1315681,1301873,1301809,1296641,1295969,1292833,1288097,1281953,1268081,1255297,1253921,1244801,1239793,1231361,1229713,1224017,1221841,1213409,1200193,1199537,1182721,1182673,1162817,1158193,1154929,1151393,1139153,1130113,1121473,1117537,1113041,1109777,1108417,1105697,1084081,1079489,1064353,1063537,1057009,1056529,1052929,1032257,1008641,1003969,998801,977857,970097,952561,951473,944401,937793,933521,926641,920737,909313,898433,879409,862529,860897,843217,831793,831521,790721,788273,786913,770321,769201,765697,764609,745841,740401,734161,731153,728977,721313,720001,714017,706129,704257,691441,678113,664241,661249,654449,653089,647377,646561,634721,630209,618817,597329,582097,577649,567137,563873,555713,544849,542657,530417,507569,493697,473569,462961,430049,425153,423793,418897,412337,397409,396593,388433,370753,363137,353953,352529,348721,338209,318529,318257,290321,289153,285073,218161,207281,195857,186337,170017,162401,110449,95489,62033,50881]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem tab : primitiveSmall.all (fun v=>values.contains v)=true := by decide +kernel
private theorem all_values (d : ℕ) (h : d∈values) : Primitive.SquareGoal d := by
  simp only [values,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Primitive.sq4
  · exact Primitive.sq6
  · exact Primitive.sq10
  · exact Primitive.sq12
  · exact Primitive.sq14
  · exact Primitive.sq15
  · exact Primitive.sq17
  · exact Primitive.sq18
  · exact Primitive.sq20
  · exact Primitive.sq21
  · exact Primitive.sq23
  · exact Primitive.sq24
  · exact Primitive.sq25
  · exact Primitive.sq26
  · exact Primitive.sq27
  · exact Primitive.sq29
  · exact Primitive.sq30
  · exact Primitive.sq35
  · exact Primitive.sq36
  · exact Primitive.sq38
  · exact Primitive.sq40
  · exact Primitive.sq41
  · exact Primitive.sq45
  · exact Primitive.sq46
  · exact Primitive.sq47
  · exact Primitive.sq53
  · exact Primitive.sq55
  · exact Primitive.sq57
  · exact Primitive.sq60
  · exact Primitive.sq61
  · exact Primitive.sq62
  · exact Primitive.sq63
  · exact Primitive.sq64
  · exact Primitive.sq65
  · exact Primitive.sq67
  · exact Primitive.sq68
  · exact Primitive.sq69
  · exact Primitive.sq71
  · exact Primitive.sq73
  · exact Primitive.sq74
  · exact Primitive.sq76
  · exact Primitive.sq77
  · exact Primitive.sq80
  · exact Primitive.sq81
  · exact Primitive.sq82
  · exact Primitive.sq84
  · exact Primitive.sq85
  · exact Primitive.sq89
  · exact Primitive.sq90
  · exact Primitive.sq92
  · exact Primitive.sq93
  · exact Primitive.sq94
  · exact Primitive.sq97
  · exact Primitive.sq100
  · exact Primitive.sq101
  · exact Primitive.sq102
  · exact Primitive.sq103
  · exact Primitive.sq106
  · exact Primitive.sq107
  · exact Primitive.sq108
  · exact Primitive.sq109
  · exact Primitive.sq112
  · exact Primitive.sq114
  · exact Primitive.sq115
  · exact Primitive.sq116
  · exact Primitive.sq117
  · exact Primitive.sq118
  · exact Primitive.sq119
  · exact Primitive.sq122
  · exact Primitive.sq129
  · exact Primitive.sq131
  · exact Primitive.sq133
  · exact Primitive.sq136
  · exact Primitive.sq138
  · exact Primitive.sq143
  · exact Primitive.sq144
  · exact Primitive.sq146
  · exact Primitive.sq148
  · exact Primitive.sq151
  · exact Primitive.sq152
  · exact Primitive.sq154
  · exact Primitive.sq155
  · exact Primitive.sq157
  · exact Primitive.sq161
  · exact Primitive.sq165
  · exact Primitive.sq166
  · exact Primitive.sq170
  · exact Primitive.sq174
  · exact Primitive.sq175
  · exact Primitive.sq180
  · exact Primitive.sq181
  · exact Primitive.sq182
  · exact Primitive.sq185
  · exact Primitive.sq186
  · exact Primitive.sq188
  · exact Primitive.sq189
  · exact Primitive.sq192
  · exact Primitive.sq193
  · exact Primitive.sq195
  · exact Primitive.sq196
  · exact Primitive.sq197
  · exact Primitive.sq198
  · exact Primitive.sq199
  · exact Primitive.sq201
  · exact Primitive.sq202
  · exact Primitive.sq203
  · exact Primitive.sq206
  · exact Primitive.sq209
  · exact Primitive.sq211
  · exact Primitive.sq212
  · exact Primitive.sq214
  · exact Primitive.sq215
  · exact Primitive.sq217
  · exact Primitive.sq218
  · exact Primitive.sq219
  · exact Primitive.sq220
  · exact Primitive.sq221
  · exact Primitive.sq226
  · exact Primitive.sq227
  · exact Primitive.sq228
  · exact Primitive.sq229
  · exact Primitive.sq230
  · exact Primitive.sq233
  · exact Primitive.sq234
  · exact Primitive.sq235
  · exact Primitive.sq240
  · exact Primitive.sq243
  · exact Primitive.sq246
  · exact Primitive.sq247
  · exact Primitive.sq250
  · exact Primitive.sq256
  · exact Primitive.sq257
  · exact Primitive.sq258
  · exact Primitive.sq259
  · exact Primitive.sq262
  · exact Primitive.sq265
  · exact Primitive.sq266
  · exact Primitive.sq268
  · exact Primitive.sq270
  · exact Primitive.sq272
  · exact Primitive.sq273
  · exact Primitive.sq274
  · exact Primitive.sq275
  · exact Primitive.sq276
  · exact Primitive.sq278
  · exact Primitive.sq279
  · exact Primitive.sq284
  · exact Primitive.sq285
  · exact Primitive.sq286
  · exact Primitive.sq294
  · exact Primitive.sq295
  · exact Primitive.sq296
  · exact Primitive.sq297
  · exact Primitive.sq300
  · exact Primitive.sq302
  · exact Primitive.sq307
  · exact Primitive.sq308
  · exact Primitive.sq311
  · exact Primitive.sq312
theorem small_sq {a c d : ℕ} (ha : Five.Good a) (hc : Five.Good c) (hd : Five.Good d)
    (ac : a<c) (cd : c<d) (small : d≤6569) (size : a*c*d*d≤30071232849)
    (cut : (a*c*d)^3≤2*1325648472^2) (mod : (a*c*d)%16=1) : Primitive.SquareGoal (a*c*d) := by
  have listed:=Four.small_listed ha hc hd ac cd small size cut
  have mem : a*c*d∈primitiveSmall := List.mem_filter.mpr ⟨listed,by simpa using mod⟩
  exact all_values _ (by simpa using List.all_eq_true.mp tab _ mem)

theorem excludes_three_core {a c d k x y : ℕ} (ha : Five.Good a) (hc : Five.Good c) (hd : Five.Good d)
    (ac : a<c) (cd : c<d) (small : d≤6569) (size : a*c*d*d≤30071232849)
    (mod : (a*c*d)%16=1) (odd : k^2%16=1) (xp : 0<x) (xy : x<y) (yp : y≤1325648472)
    (cop : x.Coprime y) (eq : x^4+y^4=(a*c*d)^3*k^2)
    (limit : x^4+y^4<3088257489493360278725196965477359217) : False := by
  by_cases cut : (a*c*d)^3≤2*1325648472^2
  · exact small_sq ha hc hd ac cd small size cut mod k x y odd xp xy yp cop eq limit
  · exact large_core ha hc hd ac cd small size (lt_of_not_ge cut) _ k x y dvd_rfl xp xy yp cop eq limit

theorem below_bound {b k x y : ℕ} (hi : b≤4578170) (sq : Squarefree b)
    (size : b.primeFactors.card=3) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (nz : k≠0) (allowedK : ∀ p∈k.primeFactors,p%8=1) (xp : 0<x) (xy : x<y) (yp : y≤1325648472)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2)
    (limit : x^4+y^4<3088257489493360278725196965477359217) : False := by
  obtain ⟨a,c,d,ha,hc,hd,ac,cd,rfl⟩:=pick_exact sq size allowed
  obtain ⟨small,room⟩:=prefix_bounds ha hc ac hi
  exact excludes_three_core ha hc hd ac cd small room mod (cofactor_square nz allowedK) xp xy yp cop eq limit
end PowerfulEuclid.Three
