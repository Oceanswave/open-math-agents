import ContinuantSieveBlock0000
import ContinuantSieveBlock0008
import ContinuantSieveBlock0016
import ContinuantSieveBlock0024
import ContinuantSieveBlock0032
import ContinuantSieveBlock0040
import ContinuantSieveBlock0048
import ContinuantSieveBlock0056
import ContinuantSieveBlock0064
import ContinuantSieveBlock0072
import ContinuantSieveBlock0080
import ContinuantSieveBlock0088
import ContinuantSieveBlock0096
import ContinuantSieveBlock0104
import ContinuantSieveBlock0112
import ContinuantSieveBlock0120
import ContinuantSieveBlock0128
import ContinuantSieveBlock0136
import ContinuantSieveBlock0144
import ContinuantSieveBlock0152
import ContinuantSieveBlock0160
import ContinuantSieveBlock0168
import ContinuantSieveBlock0176
import ContinuantSieveBlock0184
import ContinuantSieveBlock0192
import ContinuantSieveBlock0197
import ContinuantSieveBlock0213
import ContinuantSieveBlock0229
import ContinuantSieveBlock0245
import ContinuantSieveBlock0261
import ContinuantSieveBlock0277
import ContinuantSieveBlock0293
import ContinuantSieveBlock0309
import ContinuantSieveBlock0325
import ContinuantSieveBlock0341
import ContinuantSieveBlock0357
import ContinuantSieveBlock0373
import ContinuantSieveBlock0389
import ContinuantSieveBlock0405
import ContinuantSieveBlock0421
import ContinuantSieveBlock0437
import ContinuantSieveBlock0453
import ContinuantSieveBlock0469
import ContinuantSieveBlock0485
import ContinuantSieveBlock0501
import ContinuantSieveBlock0517
import ContinuantSieveBlock0533
import ContinuantSieveBlock0549
import ContinuantSieveBlock0565
import ContinuantSieveBlock0581
import ContinuantSieveBlock0597
import ContinuantSieveBlock0613
import ContinuantSieveBlock0629
import ContinuantSieveBlock0645
import ContinuantSieveBlock0661
import ContinuantSieveBlock0677
import ContinuantSieveBlock0693
import ContinuantSieveBlock0709
import ContinuantSieveBlock0725
import ContinuantSieveBlock0741
import ContinuantSieveBlock0757
import ContinuantSieveBlock0773
import ContinuantSieveBlock0789
import ContinuantSieveBlock0805
import ContinuantSieveBlock0821
import ContinuantSieveBlock0837
import ContinuantSieveBlock0853
import ContinuantSieveBlock0869
import ContinuantSieveBlock0885
import ContinuantSieveBlock0901
import ContinuantSieveBlock0917
import ContinuantSieveBlock0933
import ContinuantSieveBlock0949
import ContinuantSieveBlock0965
import ContinuantSieveBlock0981
import ContinuantSieveBlock0997
import ContinuantSieveBlock1013
import ContinuantSieveBlock1029
import ContinuantSieveBlock1045
import ContinuantSieveBlock1061
import ContinuantSieveBlock1077
import ContinuantSieveBlock1093
import ContinuantSieveBlock1109
import ContinuantSieveBlock1125
import ContinuantSieveBlock1141
import ContinuantSieveBlock1157
import ContinuantSieveBlock1173
import ContinuantSieveBlock1189
import ContinuantSieveBlock1205
import ContinuantSieveBlock1221
import ContinuantSieveBlock1237
import ContinuantSieveBlock1253
import ContinuantSieveBlock1269
import ContinuantSieveBlock1285
import ContinuantSieveBlock1301
import ContinuantSieveBlock1317
import ContinuantSieveBlock1333
import ContinuantSieveBlock1349
import ContinuantSieveBlock1365
import ContinuantSieveBlock1381
import ContinuantSieveBlock1397
import ContinuantSieveBlock1413
import ContinuantSieveBlock1429
import ContinuantSieveBlock1445
import ContinuantSieveBlock1461
import ContinuantSieveBlock1477
import ContinuantSieveBlock1493
import ContinuantSieveBlock1509
import ContinuantSieveBlock1525
import ContinuantSieveBlock1541
import ContinuantSieveBlock1557
import ContinuantSieveBlock1573
import ContinuantSieveBlock1589
import ContinuantSieveBlock1605
import ContinuantSieveBlock1621
import ContinuantSieveBlock1637
import ContinuantSieveBlock1653
import ContinuantSieveBlock1669
import ContinuantSieveBlock1685
import ContinuantSieveBlock1701
import ContinuantSieveBlock1717
import ContinuantSieveBlock1733
import ContinuantSieveBlock1749
import ContinuantSieveBlock1765
import ContinuantSieveBlock1781
import ContinuantSieveBlock1797
import ContinuantSieveBlock1813
import ContinuantSieveBlock1829
import ContinuantSieveBlock1845
import ContinuantSieveBlock1861
import ContinuantSieveBlock1877
import ContinuantSieveBlock1893
import ContinuantSieveBlock1909
import ContinuantSieveBlock1925
import ContinuantSieveBlock1941
import ContinuantSieveBlock1957
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
theorem sieveThrough1961 (m:ℕ) (hm:m < 1961):slicePass sieveCap m=true:=by
  have lo:0 ≤ m:=Nat.zero_le _
  by_cases hi:m < 8
  · exact block_sound sieveBlock0000 lo (by omega)
  have lo:8 ≤ m:=by omega
  clear hi
  by_cases hi:m < 16
  · exact block_sound sieveBlock0008 lo (by omega)
  have lo:16 ≤ m:=by omega
  clear hi
  by_cases hi:m < 24
  · exact block_sound sieveBlock0016 lo (by omega)
  have lo:24 ≤ m:=by omega
  clear hi
  by_cases hi:m < 32
  · exact block_sound sieveBlock0024 lo (by omega)
  have lo:32 ≤ m:=by omega
  clear hi
  by_cases hi:m < 40
  · exact block_sound sieveBlock0032 lo (by omega)
  have lo:40 ≤ m:=by omega
  clear hi
  by_cases hi:m < 48
  · exact block_sound sieveBlock0040 lo (by omega)
  have lo:48 ≤ m:=by omega
  clear hi
  by_cases hi:m < 56
  · exact block_sound sieveBlock0048 lo (by omega)
  have lo:56 ≤ m:=by omega
  clear hi
  by_cases hi:m < 64
  · exact block_sound sieveBlock0056 lo (by omega)
  have lo:64 ≤ m:=by omega
  clear hi
  by_cases hi:m < 72
  · exact block_sound sieveBlock0064 lo (by omega)
  have lo:72 ≤ m:=by omega
  clear hi
  by_cases hi:m < 80
  · exact block_sound sieveBlock0072 lo (by omega)
  have lo:80 ≤ m:=by omega
  clear hi
  by_cases hi:m < 88
  · exact block_sound sieveBlock0080 lo (by omega)
  have lo:88 ≤ m:=by omega
  clear hi
  by_cases hi:m < 96
  · exact block_sound sieveBlock0088 lo (by omega)
  have lo:96 ≤ m:=by omega
  clear hi
  by_cases hi:m < 104
  · exact block_sound sieveBlock0096 lo (by omega)
  have lo:104 ≤ m:=by omega
  clear hi
  by_cases hi:m < 112
  · exact block_sound sieveBlock0104 lo (by omega)
  have lo:112 ≤ m:=by omega
  clear hi
  by_cases hi:m < 120
  · exact block_sound sieveBlock0112 lo (by omega)
  have lo:120 ≤ m:=by omega
  clear hi
  by_cases hi:m < 128
  · exact block_sound sieveBlock0120 lo (by omega)
  have lo:128 ≤ m:=by omega
  clear hi
  by_cases hi:m < 136
  · exact block_sound sieveBlock0128 lo (by omega)
  have lo:136 ≤ m:=by omega
  clear hi
  by_cases hi:m < 144
  · exact block_sound sieveBlock0136 lo (by omega)
  have lo:144 ≤ m:=by omega
  clear hi
  by_cases hi:m < 152
  · exact block_sound sieveBlock0144 lo (by omega)
  have lo:152 ≤ m:=by omega
  clear hi
  by_cases hi:m < 160
  · exact block_sound sieveBlock0152 lo (by omega)
  have lo:160 ≤ m:=by omega
  clear hi
  by_cases hi:m < 168
  · exact block_sound sieveBlock0160 lo (by omega)
  have lo:168 ≤ m:=by omega
  clear hi
  by_cases hi:m < 176
  · exact block_sound sieveBlock0168 lo (by omega)
  have lo:176 ≤ m:=by omega
  clear hi
  by_cases hi:m < 184
  · exact block_sound sieveBlock0176 lo (by omega)
  have lo:184 ≤ m:=by omega
  clear hi
  by_cases hi:m < 192
  · exact block_sound sieveBlock0184 lo (by omega)
  have lo:192 ≤ m:=by omega
  clear hi
  by_cases hi:m < 197
  · exact block_sound sieveBlock0192 lo (by omega)
  have lo:197 ≤ m:=by omega
  clear hi
  by_cases hi:m < 213
  · exact block_sound sieveBlock0197 lo (by omega)
  have lo:213 ≤ m:=by omega
  clear hi
  by_cases hi:m < 229
  · exact block_sound sieveBlock0213 lo (by omega)
  have lo:229 ≤ m:=by omega
  clear hi
  by_cases hi:m < 245
  · exact block_sound sieveBlock0229 lo (by omega)
  have lo:245 ≤ m:=by omega
  clear hi
  by_cases hi:m < 261
  · exact block_sound sieveBlock0245 lo (by omega)
  have lo:261 ≤ m:=by omega
  clear hi
  by_cases hi:m < 277
  · exact block_sound sieveBlock0261 lo (by omega)
  have lo:277 ≤ m:=by omega
  clear hi
  by_cases hi:m < 293
  · exact block_sound sieveBlock0277 lo (by omega)
  have lo:293 ≤ m:=by omega
  clear hi
  by_cases hi:m < 309
  · exact block_sound sieveBlock0293 lo (by omega)
  have lo:309 ≤ m:=by omega
  clear hi
  by_cases hi:m < 325
  · exact block_sound sieveBlock0309 lo (by omega)
  have lo:325 ≤ m:=by omega
  clear hi
  by_cases hi:m < 341
  · exact block_sound sieveBlock0325 lo (by omega)
  have lo:341 ≤ m:=by omega
  clear hi
  by_cases hi:m < 357
  · exact block_sound sieveBlock0341 lo (by omega)
  have lo:357 ≤ m:=by omega
  clear hi
  by_cases hi:m < 373
  · exact block_sound sieveBlock0357 lo (by omega)
  have lo:373 ≤ m:=by omega
  clear hi
  by_cases hi:m < 389
  · exact block_sound sieveBlock0373 lo (by omega)
  have lo:389 ≤ m:=by omega
  clear hi
  by_cases hi:m < 405
  · exact block_sound sieveBlock0389 lo (by omega)
  have lo:405 ≤ m:=by omega
  clear hi
  by_cases hi:m < 421
  · exact block_sound sieveBlock0405 lo (by omega)
  have lo:421 ≤ m:=by omega
  clear hi
  by_cases hi:m < 437
  · exact block_sound sieveBlock0421 lo (by omega)
  have lo:437 ≤ m:=by omega
  clear hi
  by_cases hi:m < 453
  · exact block_sound sieveBlock0437 lo (by omega)
  have lo:453 ≤ m:=by omega
  clear hi
  by_cases hi:m < 469
  · exact block_sound sieveBlock0453 lo (by omega)
  have lo:469 ≤ m:=by omega
  clear hi
  by_cases hi:m < 485
  · exact block_sound sieveBlock0469 lo (by omega)
  have lo:485 ≤ m:=by omega
  clear hi
  by_cases hi:m < 501
  · exact block_sound sieveBlock0485 lo (by omega)
  have lo:501 ≤ m:=by omega
  clear hi
  by_cases hi:m < 517
  · exact block_sound sieveBlock0501 lo (by omega)
  have lo:517 ≤ m:=by omega
  clear hi
  by_cases hi:m < 533
  · exact block_sound sieveBlock0517 lo (by omega)
  have lo:533 ≤ m:=by omega
  clear hi
  by_cases hi:m < 549
  · exact block_sound sieveBlock0533 lo (by omega)
  have lo:549 ≤ m:=by omega
  clear hi
  by_cases hi:m < 565
  · exact block_sound sieveBlock0549 lo (by omega)
  have lo:565 ≤ m:=by omega
  clear hi
  by_cases hi:m < 581
  · exact block_sound sieveBlock0565 lo (by omega)
  have lo:581 ≤ m:=by omega
  clear hi
  by_cases hi:m < 597
  · exact block_sound sieveBlock0581 lo (by omega)
  have lo:597 ≤ m:=by omega
  clear hi
  by_cases hi:m < 613
  · exact block_sound sieveBlock0597 lo (by omega)
  have lo:613 ≤ m:=by omega
  clear hi
  by_cases hi:m < 629
  · exact block_sound sieveBlock0613 lo (by omega)
  have lo:629 ≤ m:=by omega
  clear hi
  by_cases hi:m < 645
  · exact block_sound sieveBlock0629 lo (by omega)
  have lo:645 ≤ m:=by omega
  clear hi
  by_cases hi:m < 661
  · exact block_sound sieveBlock0645 lo (by omega)
  have lo:661 ≤ m:=by omega
  clear hi
  by_cases hi:m < 677
  · exact block_sound sieveBlock0661 lo (by omega)
  have lo:677 ≤ m:=by omega
  clear hi
  by_cases hi:m < 693
  · exact block_sound sieveBlock0677 lo (by omega)
  have lo:693 ≤ m:=by omega
  clear hi
  by_cases hi:m < 709
  · exact block_sound sieveBlock0693 lo (by omega)
  have lo:709 ≤ m:=by omega
  clear hi
  by_cases hi:m < 725
  · exact block_sound sieveBlock0709 lo (by omega)
  have lo:725 ≤ m:=by omega
  clear hi
  by_cases hi:m < 741
  · exact block_sound sieveBlock0725 lo (by omega)
  have lo:741 ≤ m:=by omega
  clear hi
  by_cases hi:m < 757
  · exact block_sound sieveBlock0741 lo (by omega)
  have lo:757 ≤ m:=by omega
  clear hi
  by_cases hi:m < 773
  · exact block_sound sieveBlock0757 lo (by omega)
  have lo:773 ≤ m:=by omega
  clear hi
  by_cases hi:m < 789
  · exact block_sound sieveBlock0773 lo (by omega)
  have lo:789 ≤ m:=by omega
  clear hi
  by_cases hi:m < 805
  · exact block_sound sieveBlock0789 lo (by omega)
  have lo:805 ≤ m:=by omega
  clear hi
  by_cases hi:m < 821
  · exact block_sound sieveBlock0805 lo (by omega)
  have lo:821 ≤ m:=by omega
  clear hi
  by_cases hi:m < 837
  · exact block_sound sieveBlock0821 lo (by omega)
  have lo:837 ≤ m:=by omega
  clear hi
  by_cases hi:m < 853
  · exact block_sound sieveBlock0837 lo (by omega)
  have lo:853 ≤ m:=by omega
  clear hi
  by_cases hi:m < 869
  · exact block_sound sieveBlock0853 lo (by omega)
  have lo:869 ≤ m:=by omega
  clear hi
  by_cases hi:m < 885
  · exact block_sound sieveBlock0869 lo (by omega)
  have lo:885 ≤ m:=by omega
  clear hi
  by_cases hi:m < 901
  · exact block_sound sieveBlock0885 lo (by omega)
  have lo:901 ≤ m:=by omega
  clear hi
  by_cases hi:m < 917
  · exact block_sound sieveBlock0901 lo (by omega)
  have lo:917 ≤ m:=by omega
  clear hi
  by_cases hi:m < 933
  · exact block_sound sieveBlock0917 lo (by omega)
  have lo:933 ≤ m:=by omega
  clear hi
  by_cases hi:m < 949
  · exact block_sound sieveBlock0933 lo (by omega)
  have lo:949 ≤ m:=by omega
  clear hi
  by_cases hi:m < 965
  · exact block_sound sieveBlock0949 lo (by omega)
  have lo:965 ≤ m:=by omega
  clear hi
  by_cases hi:m < 981
  · exact block_sound sieveBlock0965 lo (by omega)
  have lo:981 ≤ m:=by omega
  clear hi
  by_cases hi:m < 997
  · exact block_sound sieveBlock0981 lo (by omega)
  have lo:997 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1013
  · exact block_sound sieveBlock0997 lo (by omega)
  have lo:1013 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1029
  · exact block_sound sieveBlock1013 lo (by omega)
  have lo:1029 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1045
  · exact block_sound sieveBlock1029 lo (by omega)
  have lo:1045 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1061
  · exact block_sound sieveBlock1045 lo (by omega)
  have lo:1061 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1077
  · exact block_sound sieveBlock1061 lo (by omega)
  have lo:1077 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1093
  · exact block_sound sieveBlock1077 lo (by omega)
  have lo:1093 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1109
  · exact block_sound sieveBlock1093 lo (by omega)
  have lo:1109 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1125
  · exact block_sound sieveBlock1109 lo (by omega)
  have lo:1125 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1141
  · exact block_sound sieveBlock1125 lo (by omega)
  have lo:1141 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1157
  · exact block_sound sieveBlock1141 lo (by omega)
  have lo:1157 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1173
  · exact block_sound sieveBlock1157 lo (by omega)
  have lo:1173 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1189
  · exact block_sound sieveBlock1173 lo (by omega)
  have lo:1189 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1205
  · exact block_sound sieveBlock1189 lo (by omega)
  have lo:1205 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1221
  · exact block_sound sieveBlock1205 lo (by omega)
  have lo:1221 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1237
  · exact block_sound sieveBlock1221 lo (by omega)
  have lo:1237 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1253
  · exact block_sound sieveBlock1237 lo (by omega)
  have lo:1253 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1269
  · exact block_sound sieveBlock1253 lo (by omega)
  have lo:1269 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1285
  · exact block_sound sieveBlock1269 lo (by omega)
  have lo:1285 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1301
  · exact block_sound sieveBlock1285 lo (by omega)
  have lo:1301 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1317
  · exact block_sound sieveBlock1301 lo (by omega)
  have lo:1317 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1333
  · exact block_sound sieveBlock1317 lo (by omega)
  have lo:1333 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1349
  · exact block_sound sieveBlock1333 lo (by omega)
  have lo:1349 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1365
  · exact block_sound sieveBlock1349 lo (by omega)
  have lo:1365 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1381
  · exact block_sound sieveBlock1365 lo (by omega)
  have lo:1381 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1397
  · exact block_sound sieveBlock1381 lo (by omega)
  have lo:1397 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1413
  · exact block_sound sieveBlock1397 lo (by omega)
  have lo:1413 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1429
  · exact block_sound sieveBlock1413 lo (by omega)
  have lo:1429 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1445
  · exact block_sound sieveBlock1429 lo (by omega)
  have lo:1445 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1461
  · exact block_sound sieveBlock1445 lo (by omega)
  have lo:1461 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1477
  · exact block_sound sieveBlock1461 lo (by omega)
  have lo:1477 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1493
  · exact block_sound sieveBlock1477 lo (by omega)
  have lo:1493 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1509
  · exact block_sound sieveBlock1493 lo (by omega)
  have lo:1509 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1525
  · exact block_sound sieveBlock1509 lo (by omega)
  have lo:1525 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1541
  · exact block_sound sieveBlock1525 lo (by omega)
  have lo:1541 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1557
  · exact block_sound sieveBlock1541 lo (by omega)
  have lo:1557 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1573
  · exact block_sound sieveBlock1557 lo (by omega)
  have lo:1573 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1589
  · exact block_sound sieveBlock1573 lo (by omega)
  have lo:1589 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1605
  · exact block_sound sieveBlock1589 lo (by omega)
  have lo:1605 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1621
  · exact block_sound sieveBlock1605 lo (by omega)
  have lo:1621 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1637
  · exact block_sound sieveBlock1621 lo (by omega)
  have lo:1637 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1653
  · exact block_sound sieveBlock1637 lo (by omega)
  have lo:1653 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1669
  · exact block_sound sieveBlock1653 lo (by omega)
  have lo:1669 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1685
  · exact block_sound sieveBlock1669 lo (by omega)
  have lo:1685 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1701
  · exact block_sound sieveBlock1685 lo (by omega)
  have lo:1701 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1717
  · exact block_sound sieveBlock1701 lo (by omega)
  have lo:1717 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1733
  · exact block_sound sieveBlock1717 lo (by omega)
  have lo:1733 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1749
  · exact block_sound sieveBlock1733 lo (by omega)
  have lo:1749 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1765
  · exact block_sound sieveBlock1749 lo (by omega)
  have lo:1765 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1781
  · exact block_sound sieveBlock1765 lo (by omega)
  have lo:1781 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1797
  · exact block_sound sieveBlock1781 lo (by omega)
  have lo:1797 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1813
  · exact block_sound sieveBlock1797 lo (by omega)
  have lo:1813 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1829
  · exact block_sound sieveBlock1813 lo (by omega)
  have lo:1829 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1845
  · exact block_sound sieveBlock1829 lo (by omega)
  have lo:1845 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1861
  · exact block_sound sieveBlock1845 lo (by omega)
  have lo:1861 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1877
  · exact block_sound sieveBlock1861 lo (by omega)
  have lo:1877 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1893
  · exact block_sound sieveBlock1877 lo (by omega)
  have lo:1893 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1909
  · exact block_sound sieveBlock1893 lo (by omega)
  have lo:1909 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1925
  · exact block_sound sieveBlock1909 lo (by omega)
  have lo:1925 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1941
  · exact block_sound sieveBlock1925 lo (by omega)
  have lo:1941 ≤ m:=by omega
  clear hi
  by_cases hi:m < 1957
  · exact block_sound sieveBlock1941 lo (by omega)
  have lo:1957 ≤ m:=by omega
  clear hi
  exact block_sound sieveBlock1957 lo (by omega)
theorem oddPart1961 {b h t r:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (factor:qden b h=2^t*r) (odd:Odd r) : 1000000000000000 < r:=
  odd_part_of_sieve fl D factor odd (by decide) (by decide) (fun _ => sieveThrough1961 _)
#print axioms oddPart1961
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
