import PrimeComp125000x512
import PrimeComp125512x512
import PrimeComp126024x512
import PrimeComp126536x512
import PrimeComp127048x512
import PrimeComp127560x512
import PrimeComp128072x512
import PrimeComp128584x512
import PrimeComp129096x512
import PrimeComp129608x512
import PrimeComp130120x512
import PrimeComp130632x512
import PrimeComp131144x512
import PrimeComp131656x512
import PrimeComp132168x512
import PrimeComp132680x512
import PrimeComp133192x512
import PrimeComp133704x512
import PrimeComp134216x512
import PrimeComp134728x512
import PrimeComp135240x512
import PrimeComp135752x512
import PrimeComp136264x512
import PrimeComp136776x512
import PrimeComp137288x512
import PrimeComp137800x512
import PrimeComp138312x512
import PrimeComp138824x512
import PrimeComp139336x512
import PrimeComp139848x512
import PrimeComp140360x512
import PrimeComp140872x512
import PrimeComp141384x512
import PrimeComp141896x512
import PrimeComp142408x512
import PrimeComp142920x512
import PrimeComp143432x512
import PrimeComp143944x512
import PrimeComp144456x512
import PrimeComp144968x512
import PrimeComp145480x512
import PrimeComp145992x512
import PrimeComp146504x512
import PrimeComp147016x512
import PrimeComp147528x512
import PrimeComp148040x512
import PrimeComp148552x512
import PrimeComp149064x512
import PrimeComp149576x512
import PrimeComp150088x512
import PrimeComp150600x512
import PrimeComp151112x512
import PrimeComp151624x512
import PrimeComp152136x512
import PrimeComp152648x512
import PrimeComp153160x512
import PrimeComp153672x512
import PrimeComp154184x512
import PrimeComp154696x512
import PrimeComp155208x512
import PrimeComp155720x512
import PrimeComp156232x512
import PrimeComp156744x512
import PrimeComp157256x512
import PrimeComp157768x512
import PrimeComp158280x512
import PrimeComp158792x512
import PrimeComp159304x512
import PrimeComp159816x512
import PrimeComp160328x512
import PrimeComp160840x512
import PrimeComp161352x512
import PrimeComp161864x512
import PrimeComp162376x512
import PrimeComp162888x512
import PrimeComp163400x512
import PrimeComp163912x512
import PrimeComp164424x512
import PrimeComp164936x512
import PrimeComp165448x512
import PrimeComp165960x512
import PrimeComp166472x512
import PrimeComp166984x512
import PrimeComp167496x512
import PrimeComp168008x512
import PrimeComp168520x512
import PrimeComp169032x512
import PrimeComp169544x512
import PrimeComp170056x512
import PrimeComp170568x512
import PrimeComp171080x512
import PrimeComp171592x512
import PrimeComp172104x512
import PrimeComp172616x512
import PrimeComp173128x512
import PrimeComp173640x512
import PrimeComp174152x512
import PrimeComp174664x512
import PrimeComp175176x512
import PrimeComp175688x512
import PrimeComp176200x512
import PrimeComp176712x512
import PrimeComp177224x512
import PrimeComp177736x512
import PrimeComp178248x512
import PrimeComp178760x512
import PrimeComp179272x512
import PrimeComp179784x512
import PrimeComp180296x512
import PrimeComp180808x512
import PrimeComp181320x512
import PrimeComp181832x512
import PrimeComp182344x512
import PrimeComp182856x512
import PrimeComp183368x512
import PrimeComp183880x512
import PrimeComp184392x512
import PrimeComp184904x512
import PrimeComp185416x512
import PrimeComp185928x512
import PrimeComp186440x512
import PrimeComp186952x512
import PrimeComp187464x512
import PrimeComp187976x512
import PrimeComp188488x512
import PrimeComp189000x512
import PrimeComp189512x512
import PrimeComp190024x28
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
theorem factors1000001to1520417 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 1000001≤d) (hi : d<1520417) : ExcludesThrough 4096 d := by
  by_cases h125000 : d<1004097
  · exact primeComp125000 pr mod (by omega) h125000
  by_cases h125512 : d<1008193
  · exact primeComp125512 pr mod (by omega) h125512
  by_cases h126024 : d<1012289
  · exact primeComp126024 pr mod (by omega) h126024
  by_cases h126536 : d<1016385
  · exact primeComp126536 pr mod (by omega) h126536
  by_cases h127048 : d<1020481
  · exact primeComp127048 pr mod (by omega) h127048
  by_cases h127560 : d<1024577
  · exact primeComp127560 pr mod (by omega) h127560
  by_cases h128072 : d<1028673
  · exact primeComp128072 pr mod (by omega) h128072
  by_cases h128584 : d<1032769
  · exact primeComp128584 pr mod (by omega) h128584
  by_cases h129096 : d<1036865
  · exact primeComp129096 pr mod (by omega) h129096
  by_cases h129608 : d<1040961
  · exact primeComp129608 pr mod (by omega) h129608
  by_cases h130120 : d<1045057
  · exact primeComp130120 pr mod (by omega) h130120
  by_cases h130632 : d<1049153
  · exact primeComp130632 pr mod (by omega) h130632
  by_cases h131144 : d<1053249
  · exact primeComp131144 pr mod (by omega) h131144
  by_cases h131656 : d<1057345
  · exact primeComp131656 pr mod (by omega) h131656
  by_cases h132168 : d<1061441
  · exact primeComp132168 pr mod (by omega) h132168
  by_cases h132680 : d<1065537
  · exact primeComp132680 pr mod (by omega) h132680
  by_cases h133192 : d<1069633
  · exact primeComp133192 pr mod (by omega) h133192
  by_cases h133704 : d<1073729
  · exact primeComp133704 pr mod (by omega) h133704
  by_cases h134216 : d<1077825
  · exact primeComp134216 pr mod (by omega) h134216
  by_cases h134728 : d<1081921
  · exact primeComp134728 pr mod (by omega) h134728
  by_cases h135240 : d<1086017
  · exact primeComp135240 pr mod (by omega) h135240
  by_cases h135752 : d<1090113
  · exact primeComp135752 pr mod (by omega) h135752
  by_cases h136264 : d<1094209
  · exact primeComp136264 pr mod (by omega) h136264
  by_cases h136776 : d<1098305
  · exact primeComp136776 pr mod (by omega) h136776
  by_cases h137288 : d<1102401
  · exact primeComp137288 pr mod (by omega) h137288
  by_cases h137800 : d<1106497
  · exact primeComp137800 pr mod (by omega) h137800
  by_cases h138312 : d<1110593
  · exact primeComp138312 pr mod (by omega) h138312
  by_cases h138824 : d<1114689
  · exact primeComp138824 pr mod (by omega) h138824
  by_cases h139336 : d<1118785
  · exact primeComp139336 pr mod (by omega) h139336
  by_cases h139848 : d<1122881
  · exact primeComp139848 pr mod (by omega) h139848
  by_cases h140360 : d<1126977
  · exact primeComp140360 pr mod (by omega) h140360
  by_cases h140872 : d<1131073
  · exact primeComp140872 pr mod (by omega) h140872
  by_cases h141384 : d<1135169
  · exact primeComp141384 pr mod (by omega) h141384
  by_cases h141896 : d<1139265
  · exact primeComp141896 pr mod (by omega) h141896
  by_cases h142408 : d<1143361
  · exact primeComp142408 pr mod (by omega) h142408
  by_cases h142920 : d<1147457
  · exact primeComp142920 pr mod (by omega) h142920
  by_cases h143432 : d<1151553
  · exact primeComp143432 pr mod (by omega) h143432
  by_cases h143944 : d<1155649
  · exact primeComp143944 pr mod (by omega) h143944
  by_cases h144456 : d<1159745
  · exact primeComp144456 pr mod (by omega) h144456
  by_cases h144968 : d<1163841
  · exact primeComp144968 pr mod (by omega) h144968
  by_cases h145480 : d<1167937
  · exact primeComp145480 pr mod (by omega) h145480
  by_cases h145992 : d<1172033
  · exact primeComp145992 pr mod (by omega) h145992
  by_cases h146504 : d<1176129
  · exact primeComp146504 pr mod (by omega) h146504
  by_cases h147016 : d<1180225
  · exact primeComp147016 pr mod (by omega) h147016
  by_cases h147528 : d<1184321
  · exact primeComp147528 pr mod (by omega) h147528
  by_cases h148040 : d<1188417
  · exact primeComp148040 pr mod (by omega) h148040
  by_cases h148552 : d<1192513
  · exact primeComp148552 pr mod (by omega) h148552
  by_cases h149064 : d<1196609
  · exact primeComp149064 pr mod (by omega) h149064
  by_cases h149576 : d<1200705
  · exact primeComp149576 pr mod (by omega) h149576
  by_cases h150088 : d<1204801
  · exact primeComp150088 pr mod (by omega) h150088
  by_cases h150600 : d<1208897
  · exact primeComp150600 pr mod (by omega) h150600
  by_cases h151112 : d<1212993
  · exact primeComp151112 pr mod (by omega) h151112
  by_cases h151624 : d<1217089
  · exact primeComp151624 pr mod (by omega) h151624
  by_cases h152136 : d<1221185
  · exact primeComp152136 pr mod (by omega) h152136
  by_cases h152648 : d<1225281
  · exact primeComp152648 pr mod (by omega) h152648
  by_cases h153160 : d<1229377
  · exact primeComp153160 pr mod (by omega) h153160
  by_cases h153672 : d<1233473
  · exact primeComp153672 pr mod (by omega) h153672
  by_cases h154184 : d<1237569
  · exact primeComp154184 pr mod (by omega) h154184
  by_cases h154696 : d<1241665
  · exact primeComp154696 pr mod (by omega) h154696
  by_cases h155208 : d<1245761
  · exact primeComp155208 pr mod (by omega) h155208
  by_cases h155720 : d<1249857
  · exact primeComp155720 pr mod (by omega) h155720
  by_cases h156232 : d<1253953
  · exact primeComp156232 pr mod (by omega) h156232
  by_cases h156744 : d<1258049
  · exact primeComp156744 pr mod (by omega) h156744
  by_cases h157256 : d<1262145
  · exact primeComp157256 pr mod (by omega) h157256
  by_cases h157768 : d<1266241
  · exact primeComp157768 pr mod (by omega) h157768
  by_cases h158280 : d<1270337
  · exact primeComp158280 pr mod (by omega) h158280
  by_cases h158792 : d<1274433
  · exact primeComp158792 pr mod (by omega) h158792
  by_cases h159304 : d<1278529
  · exact primeComp159304 pr mod (by omega) h159304
  by_cases h159816 : d<1282625
  · exact primeComp159816 pr mod (by omega) h159816
  by_cases h160328 : d<1286721
  · exact primeComp160328 pr mod (by omega) h160328
  by_cases h160840 : d<1290817
  · exact primeComp160840 pr mod (by omega) h160840
  by_cases h161352 : d<1294913
  · exact primeComp161352 pr mod (by omega) h161352
  by_cases h161864 : d<1299009
  · exact primeComp161864 pr mod (by omega) h161864
  by_cases h162376 : d<1303105
  · exact primeComp162376 pr mod (by omega) h162376
  by_cases h162888 : d<1307201
  · exact primeComp162888 pr mod (by omega) h162888
  by_cases h163400 : d<1311297
  · exact primeComp163400 pr mod (by omega) h163400
  by_cases h163912 : d<1315393
  · exact primeComp163912 pr mod (by omega) h163912
  by_cases h164424 : d<1319489
  · exact primeComp164424 pr mod (by omega) h164424
  by_cases h164936 : d<1323585
  · exact primeComp164936 pr mod (by omega) h164936
  by_cases h165448 : d<1327681
  · exact primeComp165448 pr mod (by omega) h165448
  by_cases h165960 : d<1331777
  · exact primeComp165960 pr mod (by omega) h165960
  by_cases h166472 : d<1335873
  · exact primeComp166472 pr mod (by omega) h166472
  by_cases h166984 : d<1339969
  · exact primeComp166984 pr mod (by omega) h166984
  by_cases h167496 : d<1344065
  · exact primeComp167496 pr mod (by omega) h167496
  by_cases h168008 : d<1348161
  · exact primeComp168008 pr mod (by omega) h168008
  by_cases h168520 : d<1352257
  · exact primeComp168520 pr mod (by omega) h168520
  by_cases h169032 : d<1356353
  · exact primeComp169032 pr mod (by omega) h169032
  by_cases h169544 : d<1360449
  · exact primeComp169544 pr mod (by omega) h169544
  by_cases h170056 : d<1364545
  · exact primeComp170056 pr mod (by omega) h170056
  by_cases h170568 : d<1368641
  · exact primeComp170568 pr mod (by omega) h170568
  by_cases h171080 : d<1372737
  · exact primeComp171080 pr mod (by omega) h171080
  by_cases h171592 : d<1376833
  · exact primeComp171592 pr mod (by omega) h171592
  by_cases h172104 : d<1380929
  · exact primeComp172104 pr mod (by omega) h172104
  by_cases h172616 : d<1385025
  · exact primeComp172616 pr mod (by omega) h172616
  by_cases h173128 : d<1389121
  · exact primeComp173128 pr mod (by omega) h173128
  by_cases h173640 : d<1393217
  · exact primeComp173640 pr mod (by omega) h173640
  by_cases h174152 : d<1397313
  · exact primeComp174152 pr mod (by omega) h174152
  by_cases h174664 : d<1401409
  · exact primeComp174664 pr mod (by omega) h174664
  by_cases h175176 : d<1405505
  · exact primeComp175176 pr mod (by omega) h175176
  by_cases h175688 : d<1409601
  · exact primeComp175688 pr mod (by omega) h175688
  by_cases h176200 : d<1413697
  · exact primeComp176200 pr mod (by omega) h176200
  by_cases h176712 : d<1417793
  · exact primeComp176712 pr mod (by omega) h176712
  by_cases h177224 : d<1421889
  · exact primeComp177224 pr mod (by omega) h177224
  by_cases h177736 : d<1425985
  · exact primeComp177736 pr mod (by omega) h177736
  by_cases h178248 : d<1430081
  · exact primeComp178248 pr mod (by omega) h178248
  by_cases h178760 : d<1434177
  · exact primeComp178760 pr mod (by omega) h178760
  by_cases h179272 : d<1438273
  · exact primeComp179272 pr mod (by omega) h179272
  by_cases h179784 : d<1442369
  · exact primeComp179784 pr mod (by omega) h179784
  by_cases h180296 : d<1446465
  · exact primeComp180296 pr mod (by omega) h180296
  by_cases h180808 : d<1450561
  · exact primeComp180808 pr mod (by omega) h180808
  by_cases h181320 : d<1454657
  · exact primeComp181320 pr mod (by omega) h181320
  by_cases h181832 : d<1458753
  · exact primeComp181832 pr mod (by omega) h181832
  by_cases h182344 : d<1462849
  · exact primeComp182344 pr mod (by omega) h182344
  by_cases h182856 : d<1466945
  · exact primeComp182856 pr mod (by omega) h182856
  by_cases h183368 : d<1471041
  · exact primeComp183368 pr mod (by omega) h183368
  by_cases h183880 : d<1475137
  · exact primeComp183880 pr mod (by omega) h183880
  by_cases h184392 : d<1479233
  · exact primeComp184392 pr mod (by omega) h184392
  by_cases h184904 : d<1483329
  · exact primeComp184904 pr mod (by omega) h184904
  by_cases h185416 : d<1487425
  · exact primeComp185416 pr mod (by omega) h185416
  by_cases h185928 : d<1491521
  · exact primeComp185928 pr mod (by omega) h185928
  by_cases h186440 : d<1495617
  · exact primeComp186440 pr mod (by omega) h186440
  by_cases h186952 : d<1499713
  · exact primeComp186952 pr mod (by omega) h186952
  by_cases h187464 : d<1503809
  · exact primeComp187464 pr mod (by omega) h187464
  by_cases h187976 : d<1507905
  · exact primeComp187976 pr mod (by omega) h187976
  by_cases h188488 : d<1512001
  · exact primeComp188488 pr mod (by omega) h188488
  by_cases h189000 : d<1516097
  · exact primeComp189000 pr mod (by omega) h189000
  by_cases h189512 : d<1520193
  · exact primeComp189512 pr mod (by omega) h189512
  exact primeComp190024 pr mod (by omega) (by omega)
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
