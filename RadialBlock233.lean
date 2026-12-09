import FactoredHornerCheck
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open PowerfulEuclid.HornerBounds PowerfulEuclid.RadialLimits PowerfulEuclid.TwistSymbols
namespace RadialBlock233

private theorem tail4660:horner (fastNumer 233) 1000000000 996629184 996640616 4660 0=0:=rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4608:block (fastNumer 233) 1000000000 996629184 996640616 4608 0 52=(-41665230):=by decide +kernel
private theorem tail4608:horner (fastNumer 233) 1000000000 996629184 996640616 4608 52=(-41665230):=append_certificate (j:=4608) (h:=52) (m:=0) tail4660 step4608
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4544:block (fastNumer 233) 1000000000 996629184 996640616 4544 (-41665230) 64=(-208243334):=by decide +kernel
private theorem tail4544:horner (fastNumer 233) 1000000000 996629184 996640616 4544 116=(-208243334):=append_certificate (j:=4544) (h:=64) (m:=52) tail4608 step4544
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4480:block (fastNumer 233) 1000000000 996629184 996640616 4480 (-208243334) 64=(-318627564):=by decide +kernel
private theorem tail4480:horner (fastNumer 233) 1000000000 996629184 996640616 4480 180=(-318627564):=append_certificate (j:=4480) (h:=64) (m:=116) tail4544 step4480
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4416:block (fastNumer 233) 1000000000 996629184 996640616 4416 (-318627564) 64=(-289695836):=by decide +kernel
private theorem tail4416:horner (fastNumer 233) 1000000000 996629184 996640616 4416 244=(-289695836):=append_certificate (j:=4416) (h:=64) (m:=180) tail4480 step4416
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4352:block (fastNumer 233) 1000000000 996629184 996640616 4352 (-289695836) 64=(-334316450):=by decide +kernel
private theorem tail4352:horner (fastNumer 233) 1000000000 996629184 996640616 4352 308=(-334316450):=append_certificate (j:=4352) (h:=64) (m:=244) tail4416 step4352
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4288:block (fastNumer 233) 1000000000 996629184 996640616 4288 (-334316450) 64=(-271578424):=by decide +kernel
private theorem tail4288:horner (fastNumer 233) 1000000000 996629184 996640616 4288 372=(-271578424):=append_certificate (j:=4288) (h:=64) (m:=308) tail4352 step4288
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4224:block (fastNumer 233) 1000000000 996629184 996640616 4224 (-271578424) 64=(-485985093):=by decide +kernel
private theorem tail4224:horner (fastNumer 233) 1000000000 996629184 996640616 4224 436=(-485985093):=append_certificate (j:=4224) (h:=64) (m:=372) tail4288 step4224
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4160:block (fastNumer 233) 1000000000 996629184 996640616 4160 (-485985093) 64=(-534628552):=by decide +kernel
private theorem tail4160:horner (fastNumer 233) 1000000000 996629184 996640616 4160 500=(-534628552):=append_certificate (j:=4160) (h:=64) (m:=436) tail4224 step4160
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4096:block (fastNumer 233) 1000000000 996629184 996640616 4096 (-534628552) 64=(-576445401):=by decide +kernel
private theorem tail4096:horner (fastNumer 233) 1000000000 996629184 996640616 4096 564=(-576445401):=append_certificate (j:=4096) (h:=64) (m:=500) tail4160 step4096
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4032:block (fastNumer 233) 1000000000 996629184 996640616 4032 (-576445401) 64=(-317665912):=by decide +kernel
private theorem tail4032:horner (fastNumer 233) 1000000000 996629184 996640616 4032 628=(-317665912):=append_certificate (j:=4032) (h:=64) (m:=564) tail4096 step4032
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3968:block (fastNumer 233) 1000000000 996629184 996640616 3968 (-317665912) 64=(-85529842):=by decide +kernel
private theorem tail3968:horner (fastNumer 233) 1000000000 996629184 996640616 3968 692=(-85529842):=append_certificate (j:=3968) (h:=64) (m:=628) tail4032 step3968
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3904:block (fastNumer 233) 1000000000 996629184 996640616 3904 (-85529842) 64=(-200193932):=by decide +kernel
private theorem tail3904:horner (fastNumer 233) 1000000000 996629184 996640616 3904 756=(-200193932):=append_certificate (j:=3904) (h:=64) (m:=692) tail3968 step3904
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3840:block (fastNumer 233) 1000000000 996629184 996640616 3840 (-200193932) 64=(-21623940):=by decide +kernel
private theorem tail3840:horner (fastNumer 233) 1000000000 996629184 996640616 3840 820=(-21623940):=append_certificate (j:=3840) (h:=64) (m:=756) tail3904 step3840
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3776:block (fastNumer 233) 1000000000 996629184 996640616 3776 (-21623940) 64=(-225989118):=by decide +kernel
private theorem tail3776:horner (fastNumer 233) 1000000000 996629184 996640616 3776 884=(-225989118):=append_certificate (j:=3776) (h:=64) (m:=820) tail3840 step3776
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3712:block (fastNumer 233) 1000000000 996629184 996640616 3712 (-225989118) 64=(-177157647):=by decide +kernel
private theorem tail3712:horner (fastNumer 233) 1000000000 996629184 996640616 3712 948=(-177157647):=append_certificate (j:=3712) (h:=64) (m:=884) tail3776 step3712
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3648:block (fastNumer 233) 1000000000 996629184 996640616 3648 (-177157647) 64=(-109498679):=by decide +kernel
private theorem tail3648:horner (fastNumer 233) 1000000000 996629184 996640616 3648 1012=(-109498679):=append_certificate (j:=3648) (h:=64) (m:=948) tail3712 step3648
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3584:block (fastNumer 233) 1000000000 996629184 996640616 3584 (-109498679) 64=57453516:=by decide +kernel
private theorem tail3584:horner (fastNumer 233) 1000000000 996629184 996640616 3584 1076=57453516:=append_certificate (j:=3584) (h:=64) (m:=1012) tail3648 step3584
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3520:block (fastNumer 233) 1000000000 996629184 996640616 3520 57453516 64=123594515:=by decide +kernel
private theorem tail3520:horner (fastNumer 233) 1000000000 996629184 996640616 3520 1140=123594515:=append_certificate (j:=3520) (h:=64) (m:=1076) tail3584 step3520
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3456:block (fastNumer 233) 1000000000 996629184 996640616 3456 123594515 64=52408028:=by decide +kernel
private theorem tail3456:horner (fastNumer 233) 1000000000 996629184 996640616 3456 1204=52408028:=append_certificate (j:=3456) (h:=64) (m:=1140) tail3520 step3456
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3392:block (fastNumer 233) 1000000000 996629184 996640616 3392 52408028 64=157136614:=by decide +kernel
private theorem tail3392:horner (fastNumer 233) 1000000000 996629184 996640616 3392 1268=157136614:=append_certificate (j:=3392) (h:=64) (m:=1204) tail3456 step3392
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3328:block (fastNumer 233) 1000000000 996629184 996640616 3328 157136614 64=143052924:=by decide +kernel
private theorem tail3328:horner (fastNumer 233) 1000000000 996629184 996640616 3328 1332=143052924:=append_certificate (j:=3328) (h:=64) (m:=1268) tail3392 step3328
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3264:block (fastNumer 233) 1000000000 996629184 996640616 3264 143052924 64=(-74439165):=by decide +kernel
private theorem tail3264:horner (fastNumer 233) 1000000000 996629184 996640616 3264 1396=(-74439165):=append_certificate (j:=3264) (h:=64) (m:=1332) tail3328 step3264
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3200:block (fastNumer 233) 1000000000 996629184 996640616 3200 (-74439165) 64=(-140701217):=by decide +kernel
private theorem tail3200:horner (fastNumer 233) 1000000000 996629184 996640616 3200 1460=(-140701217):=append_certificate (j:=3200) (h:=64) (m:=1396) tail3264 step3200
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3136:block (fastNumer 233) 1000000000 996629184 996640616 3136 (-140701217) 64=(-153363522):=by decide +kernel
private theorem tail3136:horner (fastNumer 233) 1000000000 996629184 996640616 3136 1524=(-153363522):=append_certificate (j:=3136) (h:=64) (m:=1460) tail3200 step3136
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3072:block (fastNumer 233) 1000000000 996629184 996640616 3072 (-153363522) 64=(-168273248):=by decide +kernel
private theorem tail3072:horner (fastNumer 233) 1000000000 996629184 996640616 3072 1588=(-168273248):=append_certificate (j:=3072) (h:=64) (m:=1524) tail3136 step3072
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3008:block (fastNumer 233) 1000000000 996629184 996640616 3008 (-168273248) 64=(-184868987):=by decide +kernel
private theorem tail3008:horner (fastNumer 233) 1000000000 996629184 996640616 3008 1652=(-184868987):=append_certificate (j:=3008) (h:=64) (m:=1588) tail3072 step3008
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2944:block (fastNumer 233) 1000000000 996629184 996640616 2944 (-184868987) 64=3722859:=by decide +kernel
private theorem tail2944:horner (fastNumer 233) 1000000000 996629184 996640616 2944 1716=3722859:=append_certificate (j:=2944) (h:=64) (m:=1652) tail3008 step2944
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2880:block (fastNumer 233) 1000000000 996629184 996640616 2880 3722859 64=4813267:=by decide +kernel
private theorem tail2880:horner (fastNumer 233) 1000000000 996629184 996640616 2880 1780=4813267:=append_certificate (j:=2880) (h:=64) (m:=1716) tail2944 step2880
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2816:block (fastNumer 233) 1000000000 996629184 996640616 2816 4813267 64=35051102:=by decide +kernel
private theorem tail2816:horner (fastNumer 233) 1000000000 996629184 996640616 2816 1844=35051102:=append_certificate (j:=2816) (h:=64) (m:=1780) tail2880 step2816
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2752:block (fastNumer 233) 1000000000 996629184 996640616 2752 35051102 64=4957349:=by decide +kernel
private theorem tail2752:horner (fastNumer 233) 1000000000 996629184 996640616 2752 1908=4957349:=append_certificate (j:=2752) (h:=64) (m:=1844) tail2816 step2752
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2688:block (fastNumer 233) 1000000000 996629184 996640616 2688 4957349 64=235640658:=by decide +kernel
private theorem tail2688:horner (fastNumer 233) 1000000000 996629184 996640616 2688 1972=235640658:=append_certificate (j:=2688) (h:=64) (m:=1908) tail2752 step2688
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2624:block (fastNumer 233) 1000000000 996629184 996640616 2624 235640658 64=144224517:=by decide +kernel
private theorem tail2624:horner (fastNumer 233) 1000000000 996629184 996640616 2624 2036=144224517:=append_certificate (j:=2624) (h:=64) (m:=1972) tail2688 step2624
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2560:block (fastNumer 233) 1000000000 996629184 996640616 2560 144224517 64=180594415:=by decide +kernel
private theorem tail2560:horner (fastNumer 233) 1000000000 996629184 996640616 2560 2100=180594415:=append_certificate (j:=2560) (h:=64) (m:=2036) tail2624 step2560
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2496:block (fastNumer 233) 1000000000 996629184 996640616 2496 180594415 64=188755913:=by decide +kernel
private theorem tail2496:horner (fastNumer 233) 1000000000 996629184 996640616 2496 2164=188755913:=append_certificate (j:=2496) (h:=64) (m:=2100) tail2560 step2496
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2432:block (fastNumer 233) 1000000000 996629184 996640616 2432 188755913 64=257392142:=by decide +kernel
private theorem tail2432:horner (fastNumer 233) 1000000000 996629184 996640616 2432 2228=257392142:=append_certificate (j:=2432) (h:=64) (m:=2164) tail2496 step2432
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2368:block (fastNumer 233) 1000000000 996629184 996640616 2368 257392142 64=144942166:=by decide +kernel
private theorem tail2368:horner (fastNumer 233) 1000000000 996629184 996640616 2368 2292=144942166:=append_certificate (j:=2368) (h:=64) (m:=2228) tail2432 step2368
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2304:block (fastNumer 233) 1000000000 996629184 996640616 2304 144942166 64=120731874:=by decide +kernel
private theorem tail2304:horner (fastNumer 233) 1000000000 996629184 996640616 2304 2356=120731874:=append_certificate (j:=2304) (h:=64) (m:=2292) tail2368 step2304
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2240:block (fastNumer 233) 1000000000 996629184 996640616 2240 120731874 64=(-119024429):=by decide +kernel
private theorem tail2240:horner (fastNumer 233) 1000000000 996629184 996640616 2240 2420=(-119024429):=append_certificate (j:=2240) (h:=64) (m:=2356) tail2304 step2240
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2176:block (fastNumer 233) 1000000000 996629184 996640616 2176 (-119024429) 64=(-216445123):=by decide +kernel
private theorem tail2176:horner (fastNumer 233) 1000000000 996629184 996640616 2176 2484=(-216445123):=append_certificate (j:=2176) (h:=64) (m:=2420) tail2240 step2176
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2112:block (fastNumer 233) 1000000000 996629184 996640616 2112 (-216445123) 64=(-229973909):=by decide +kernel
private theorem tail2112:horner (fastNumer 233) 1000000000 996629184 996640616 2112 2548=(-229973909):=append_certificate (j:=2112) (h:=64) (m:=2484) tail2176 step2112
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2048:block (fastNumer 233) 1000000000 996629184 996640616 2048 (-229973909) 64=29921977:=by decide +kernel
private theorem tail2048:horner (fastNumer 233) 1000000000 996629184 996640616 2048 2612=29921977:=append_certificate (j:=2048) (h:=64) (m:=2548) tail2112 step2048
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1984:block (fastNumer 233) 1000000000 996629184 996640616 1984 29921977 64=(-50929976):=by decide +kernel
private theorem tail1984:horner (fastNumer 233) 1000000000 996629184 996640616 1984 2676=(-50929976):=append_certificate (j:=1984) (h:=64) (m:=2612) tail2048 step1984
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1920:block (fastNumer 233) 1000000000 996629184 996640616 1920 (-50929976) 64=(-149568264):=by decide +kernel
private theorem tail1920:horner (fastNumer 233) 1000000000 996629184 996640616 1920 2740=(-149568264):=append_certificate (j:=1920) (h:=64) (m:=2676) tail1984 step1920
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1856:block (fastNumer 233) 1000000000 996629184 996640616 1856 (-149568264) 64=73941853:=by decide +kernel
private theorem tail1856:horner (fastNumer 233) 1000000000 996629184 996640616 1856 2804=73941853:=append_certificate (j:=1856) (h:=64) (m:=2740) tail1920 step1856
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1792:block (fastNumer 233) 1000000000 996629184 996640616 1792 73941853 64=(-78040082):=by decide +kernel
private theorem tail1792:horner (fastNumer 233) 1000000000 996629184 996640616 1792 2868=(-78040082):=append_certificate (j:=1792) (h:=64) (m:=2804) tail1856 step1792
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1728:block (fastNumer 233) 1000000000 996629184 996640616 1728 (-78040082) 64=(-203504428):=by decide +kernel
private theorem tail1728:horner (fastNumer 233) 1000000000 996629184 996640616 1728 2932=(-203504428):=append_certificate (j:=1728) (h:=64) (m:=2868) tail1792 step1728
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1664:block (fastNumer 233) 1000000000 996629184 996640616 1664 (-203504428) 64=94776892:=by decide +kernel
private theorem tail1664:horner (fastNumer 233) 1000000000 996629184 996640616 1664 2996=94776892:=append_certificate (j:=1664) (h:=64) (m:=2932) tail1728 step1664
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1600:block (fastNumer 233) 1000000000 996629184 996640616 1600 94776892 64=131050131:=by decide +kernel
private theorem tail1600:horner (fastNumer 233) 1000000000 996629184 996640616 1600 3060=131050131:=append_certificate (j:=1600) (h:=64) (m:=2996) tail1664 step1600
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1536:block (fastNumer 233) 1000000000 996629184 996640616 1536 131050131 64=380694661:=by decide +kernel
private theorem tail1536:horner (fastNumer 233) 1000000000 996629184 996640616 1536 3124=380694661:=append_certificate (j:=1536) (h:=64) (m:=3060) tail1600 step1536
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1472:block (fastNumer 233) 1000000000 996629184 996640616 1472 380694661 64=387986526:=by decide +kernel
private theorem tail1472:horner (fastNumer 233) 1000000000 996629184 996640616 1472 3188=387986526:=append_certificate (j:=1472) (h:=64) (m:=3124) tail1536 step1472
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1408:block (fastNumer 233) 1000000000 996629184 996640616 1408 387986526 64=174972739:=by decide +kernel
private theorem tail1408:horner (fastNumer 233) 1000000000 996629184 996640616 1408 3252=174972739:=append_certificate (j:=1408) (h:=64) (m:=3188) tail1472 step1408
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1344:block (fastNumer 233) 1000000000 996629184 996640616 1344 174972739 64=114701234:=by decide +kernel
private theorem tail1344:horner (fastNumer 233) 1000000000 996629184 996640616 1344 3316=114701234:=append_certificate (j:=1344) (h:=64) (m:=3252) tail1408 step1344
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1280:block (fastNumer 233) 1000000000 996629184 996640616 1280 114701234 64=(-89686622):=by decide +kernel
private theorem tail1280:horner (fastNumer 233) 1000000000 996629184 996640616 1280 3380=(-89686622):=append_certificate (j:=1280) (h:=64) (m:=3316) tail1344 step1280
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1216:block (fastNumer 233) 1000000000 996629184 996640616 1216 (-89686622) 64=(-201445270):=by decide +kernel
private theorem tail1216:horner (fastNumer 233) 1000000000 996629184 996640616 1216 3444=(-201445270):=append_certificate (j:=1216) (h:=64) (m:=3380) tail1280 step1216
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1152:block (fastNumer 233) 1000000000 996629184 996640616 1152 (-201445270) 64=(-247259167):=by decide +kernel
private theorem tail1152:horner (fastNumer 233) 1000000000 996629184 996640616 1152 3508=(-247259167):=append_certificate (j:=1152) (h:=64) (m:=3444) tail1216 step1152
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1088:block (fastNumer 233) 1000000000 996629184 996640616 1088 (-247259167) 64=(-201326902):=by decide +kernel
private theorem tail1088:horner (fastNumer 233) 1000000000 996629184 996640616 1088 3572=(-201326902):=append_certificate (j:=1088) (h:=64) (m:=3508) tail1152 step1088
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1024:block (fastNumer 233) 1000000000 996629184 996640616 1024 (-201326902) 64=(-306107419):=by decide +kernel
private theorem tail1024:horner (fastNumer 233) 1000000000 996629184 996640616 1024 3636=(-306107419):=append_certificate (j:=1024) (h:=64) (m:=3572) tail1088 step1024
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step960:block (fastNumer 233) 1000000000 996629184 996640616 960 (-306107419) 64=(-104237414):=by decide +kernel
private theorem tail960:horner (fastNumer 233) 1000000000 996629184 996640616 960 3700=(-104237414):=append_certificate (j:=960) (h:=64) (m:=3636) tail1024 step960
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step896:block (fastNumer 233) 1000000000 996629184 996640616 896 (-104237414) 64=(-82205917):=by decide +kernel
private theorem tail896:horner (fastNumer 233) 1000000000 996629184 996640616 896 3764=(-82205917):=append_certificate (j:=896) (h:=64) (m:=3700) tail960 step896
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step832:block (fastNumer 233) 1000000000 996629184 996640616 832 (-82205917) 64=212911323:=by decide +kernel
private theorem tail832:horner (fastNumer 233) 1000000000 996629184 996640616 832 3828=212911323:=append_certificate (j:=832) (h:=64) (m:=3764) tail896 step832
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step768:block (fastNumer 233) 1000000000 996629184 996640616 768 212911323 64=281995484:=by decide +kernel
private theorem tail768:horner (fastNumer 233) 1000000000 996629184 996640616 768 3892=281995484:=append_certificate (j:=768) (h:=64) (m:=3828) tail832 step768
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step704:block (fastNumer 233) 1000000000 996629184 996640616 704 281995484 64=216618365:=by decide +kernel
private theorem tail704:horner (fastNumer 233) 1000000000 996629184 996640616 704 3956=216618365:=append_certificate (j:=704) (h:=64) (m:=3892) tail768 step704
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step640:block (fastNumer 233) 1000000000 996629184 996640616 640 216618365 64=121406564:=by decide +kernel
private theorem tail640:horner (fastNumer 233) 1000000000 996629184 996640616 640 4020=121406564:=append_certificate (j:=640) (h:=64) (m:=3956) tail704 step640
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step576:block (fastNumer 233) 1000000000 996629184 996640616 576 121406564 64=269035236:=by decide +kernel
private theorem tail576:horner (fastNumer 233) 1000000000 996629184 996640616 576 4084=269035236:=append_certificate (j:=576) (h:=64) (m:=4020) tail640 step576
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step512:block (fastNumer 233) 1000000000 996629184 996640616 512 269035236 64=147785832:=by decide +kernel
private theorem tail512:horner (fastNumer 233) 1000000000 996629184 996640616 512 4148=147785832:=append_certificate (j:=512) (h:=64) (m:=4084) tail576 step512
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step448:block (fastNumer 233) 1000000000 996629184 996640616 448 147785832 64=329251437:=by decide +kernel
private theorem tail448:horner (fastNumer 233) 1000000000 996629184 996640616 448 4212=329251437:=append_certificate (j:=448) (h:=64) (m:=4148) tail512 step448
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step384:block (fastNumer 233) 1000000000 996629184 996640616 384 329251437 64=483819926:=by decide +kernel
private theorem tail384:horner (fastNumer 233) 1000000000 996629184 996640616 384 4276=483819926:=append_certificate (j:=384) (h:=64) (m:=4212) tail448 step384
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step320:block (fastNumer 233) 1000000000 996629184 996640616 320 483819926 64=506618005:=by decide +kernel
private theorem tail320:horner (fastNumer 233) 1000000000 996629184 996640616 320 4340=506618005:=append_certificate (j:=320) (h:=64) (m:=4276) tail384 step320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step256:block (fastNumer 233) 1000000000 996629184 996640616 256 506618005 64=171554770:=by decide +kernel
private theorem tail256:horner (fastNumer 233) 1000000000 996629184 996640616 256 4404=171554770:=append_certificate (j:=256) (h:=64) (m:=4340) tail320 step256
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step192:block (fastNumer 233) 1000000000 996629184 996640616 192 171554770 64=265121009:=by decide +kernel
private theorem tail192:horner (fastNumer 233) 1000000000 996629184 996640616 192 4468=265121009:=append_certificate (j:=192) (h:=64) (m:=4404) tail256 step192
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step128:block (fastNumer 233) 1000000000 996629184 996640616 128 265121009 64=883543808:=by decide +kernel
private theorem tail128:horner (fastNumer 233) 1000000000 996629184 996640616 128 4532=883543808:=append_certificate (j:=128) (h:=64) (m:=4468) tail192 step128
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step64:block (fastNumer 233) 1000000000 996629184 996640616 64 883543808 64=1405237356:=by decide +kernel
private theorem tail64:horner (fastNumer 233) 1000000000 996629184 996640616 64 4596=1405237356:=append_certificate (j:=64) (h:=64) (m:=4532) tail128 step64
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step0:block (fastNumer 233) 1000000000 996629184 996640616 0 1405237356 64=970717005:=by decide +kernel
private theorem tail0:horner (fastNumer 233) 1000000000 996629184 996640616 0 4660=970717005:=append_certificate (j:=0) (h:=64) (m:=4596) tail64 step0
theorem positive:0<(radialValue (jacChar 233)).re:=by
  apply certified_positive (k:=58) (S:=1000000000) (lo:=996629184) (hi:=996640616) (by decide) (show Nat.Prime 233 by norm_num).squarefree
  · decide
  · decide
  · norm_num
  · norm_num
  · rw [fastNumer_eq,show 20*233=4660 by decide,tail0];decide
#print axioms positive
end RadialBlock233
end PowerfulEuclid.CoefficientGrowth.GaussianShells
