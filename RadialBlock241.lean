import FactoredHornerCheck
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open PowerfulEuclid.HornerBounds PowerfulEuclid.RadialLimits PowerfulEuclid.TwistSymbols
namespace RadialBlock241

private theorem tail4820:horner (fastNumer 241) 1000000000 996741078 996751768 4820 0=0:=rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4800:block (fastNumer 241) 1000000000 996741078 996751768 4800 0 20=6209740:=by decide +kernel
private theorem tail4800:horner (fastNumer 241) 1000000000 996741078 996751768 4800 20=6209740:=append_certificate (j:=4800) (h:=20) (m:=0) tail4820 step4800
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4736:block (fastNumer 241) 1000000000 996741078 996751768 4736 6209740 64=(-29981695):=by decide +kernel
private theorem tail4736:horner (fastNumer 241) 1000000000 996741078 996751768 4736 84=(-29981695):=append_certificate (j:=4736) (h:=64) (m:=20) tail4800 step4736
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4672:block (fastNumer 241) 1000000000 996741078 996751768 4672 (-29981695) 64=(-100811283):=by decide +kernel
private theorem tail4672:horner (fastNumer 241) 1000000000 996741078 996751768 4672 148=(-100811283):=append_certificate (j:=4672) (h:=64) (m:=84) tail4736 step4672
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4608:block (fastNumer 241) 1000000000 996741078 996751768 4608 (-100811283) 64=(-164767773):=by decide +kernel
private theorem tail4608:horner (fastNumer 241) 1000000000 996741078 996751768 4608 212=(-164767773):=append_certificate (j:=4608) (h:=64) (m:=148) tail4672 step4608
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4544:block (fastNumer 241) 1000000000 996741078 996751768 4544 (-164767773) 64=(-41864289):=by decide +kernel
private theorem tail4544:horner (fastNumer 241) 1000000000 996741078 996751768 4544 276=(-41864289):=append_certificate (j:=4544) (h:=64) (m:=212) tail4608 step4544
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4480:block (fastNumer 241) 1000000000 996741078 996751768 4480 (-41864289) 64=88986905:=by decide +kernel
private theorem tail4480:horner (fastNumer 241) 1000000000 996741078 996751768 4480 340=88986905:=append_certificate (j:=4480) (h:=64) (m:=276) tail4544 step4480
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4416:block (fastNumer 241) 1000000000 996741078 996751768 4416 88986905 64=170854060:=by decide +kernel
private theorem tail4416:horner (fastNumer 241) 1000000000 996741078 996751768 4416 404=170854060:=append_certificate (j:=4416) (h:=64) (m:=340) tail4480 step4416
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4352:block (fastNumer 241) 1000000000 996741078 996751768 4352 170854060 64=277932812:=by decide +kernel
private theorem tail4352:horner (fastNumer 241) 1000000000 996741078 996751768 4352 468=277932812:=append_certificate (j:=4352) (h:=64) (m:=404) tail4416 step4352
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4288:block (fastNumer 241) 1000000000 996741078 996751768 4288 277932812 64=437653430:=by decide +kernel
private theorem tail4288:horner (fastNumer 241) 1000000000 996741078 996751768 4288 532=437653430:=append_certificate (j:=4288) (h:=64) (m:=468) tail4352 step4288
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4224:block (fastNumer 241) 1000000000 996741078 996751768 4224 437653430 64=387166248:=by decide +kernel
private theorem tail4224:horner (fastNumer 241) 1000000000 996741078 996751768 4224 596=387166248:=append_certificate (j:=4224) (h:=64) (m:=532) tail4288 step4224
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4160:block (fastNumer 241) 1000000000 996741078 996751768 4160 387166248 64=440186818:=by decide +kernel
private theorem tail4160:horner (fastNumer 241) 1000000000 996741078 996751768 4160 660=440186818:=append_certificate (j:=4160) (h:=64) (m:=596) tail4224 step4160
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4096:block (fastNumer 241) 1000000000 996741078 996751768 4096 440186818 64=289054330:=by decide +kernel
private theorem tail4096:horner (fastNumer 241) 1000000000 996741078 996751768 4096 724=289054330:=append_certificate (j:=4096) (h:=64) (m:=660) tail4160 step4096
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4032:block (fastNumer 241) 1000000000 996741078 996751768 4032 289054330 64=172066066:=by decide +kernel
private theorem tail4032:horner (fastNumer 241) 1000000000 996741078 996751768 4032 788=172066066:=append_certificate (j:=4032) (h:=64) (m:=724) tail4096 step4032
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3968:block (fastNumer 241) 1000000000 996741078 996751768 3968 172066066 64=441120701:=by decide +kernel
private theorem tail3968:horner (fastNumer 241) 1000000000 996741078 996751768 3968 852=441120701:=append_certificate (j:=3968) (h:=64) (m:=788) tail4032 step3968
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3904:block (fastNumer 241) 1000000000 996741078 996751768 3904 441120701 64=467834816:=by decide +kernel
private theorem tail3904:horner (fastNumer 241) 1000000000 996741078 996751768 3904 916=467834816:=append_certificate (j:=3904) (h:=64) (m:=852) tail3968 step3904
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3840:block (fastNumer 241) 1000000000 996741078 996751768 3840 467834816 64=261123186:=by decide +kernel
private theorem tail3840:horner (fastNumer 241) 1000000000 996741078 996751768 3840 980=261123186:=append_certificate (j:=3840) (h:=64) (m:=916) tail3904 step3840
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3776:block (fastNumer 241) 1000000000 996741078 996751768 3776 261123186 64=82798262:=by decide +kernel
private theorem tail3776:horner (fastNumer 241) 1000000000 996741078 996751768 3776 1044=82798262:=append_certificate (j:=3776) (h:=64) (m:=980) tail3840 step3776
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3712:block (fastNumer 241) 1000000000 996741078 996751768 3712 82798262 64=92287966:=by decide +kernel
private theorem tail3712:horner (fastNumer 241) 1000000000 996741078 996751768 3712 1108=92287966:=append_certificate (j:=3712) (h:=64) (m:=1044) tail3776 step3712
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3648:block (fastNumer 241) 1000000000 996741078 996751768 3648 92287966 64=225579905:=by decide +kernel
private theorem tail3648:horner (fastNumer 241) 1000000000 996741078 996751768 3648 1172=225579905:=append_certificate (j:=3648) (h:=64) (m:=1108) tail3712 step3648
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3584:block (fastNumer 241) 1000000000 996741078 996751768 3584 225579905 64=110989395:=by decide +kernel
private theorem tail3584:horner (fastNumer 241) 1000000000 996741078 996751768 3584 1236=110989395:=append_certificate (j:=3584) (h:=64) (m:=1172) tail3648 step3584
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3520:block (fastNumer 241) 1000000000 996741078 996751768 3520 110989395 64=177189632:=by decide +kernel
private theorem tail3520:horner (fastNumer 241) 1000000000 996741078 996751768 3520 1300=177189632:=append_certificate (j:=3520) (h:=64) (m:=1236) tail3584 step3520
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3456:block (fastNumer 241) 1000000000 996741078 996751768 3456 177189632 64=(-183507162):=by decide +kernel
private theorem tail3456:horner (fastNumer 241) 1000000000 996741078 996751768 3456 1364=(-183507162):=append_certificate (j:=3456) (h:=64) (m:=1300) tail3520 step3456
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3392:block (fastNumer 241) 1000000000 996741078 996751768 3392 (-183507162) 64=(-409688643):=by decide +kernel
private theorem tail3392:horner (fastNumer 241) 1000000000 996741078 996751768 3392 1428=(-409688643):=append_certificate (j:=3392) (h:=64) (m:=1364) tail3456 step3392
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3328:block (fastNumer 241) 1000000000 996741078 996751768 3328 (-409688643) 64=(-349029738):=by decide +kernel
private theorem tail3328:horner (fastNumer 241) 1000000000 996741078 996751768 3328 1492=(-349029738):=append_certificate (j:=3328) (h:=64) (m:=1428) tail3392 step3328
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3264:block (fastNumer 241) 1000000000 996741078 996751768 3264 (-349029738) 64=(-392237817):=by decide +kernel
private theorem tail3264:horner (fastNumer 241) 1000000000 996741078 996751768 3264 1556=(-392237817):=append_certificate (j:=3264) (h:=64) (m:=1492) tail3328 step3264
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3200:block (fastNumer 241) 1000000000 996741078 996751768 3200 (-392237817) 64=(-276164116):=by decide +kernel
private theorem tail3200:horner (fastNumer 241) 1000000000 996741078 996751768 3200 1620=(-276164116):=append_certificate (j:=3200) (h:=64) (m:=1556) tail3264 step3200
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3136:block (fastNumer 241) 1000000000 996741078 996751768 3136 (-276164116) 64=(-204094498):=by decide +kernel
private theorem tail3136:horner (fastNumer 241) 1000000000 996741078 996751768 3136 1684=(-204094498):=append_certificate (j:=3136) (h:=64) (m:=1620) tail3200 step3136
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3072:block (fastNumer 241) 1000000000 996741078 996751768 3072 (-204094498) 64=(-252973081):=by decide +kernel
private theorem tail3072:horner (fastNumer 241) 1000000000 996741078 996751768 3072 1748=(-252973081):=append_certificate (j:=3072) (h:=64) (m:=1684) tail3136 step3072
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3008:block (fastNumer 241) 1000000000 996741078 996751768 3008 (-252973081) 64=(-232380410):=by decide +kernel
private theorem tail3008:horner (fastNumer 241) 1000000000 996741078 996751768 3008 1812=(-232380410):=append_certificate (j:=3008) (h:=64) (m:=1748) tail3072 step3008
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2944:block (fastNumer 241) 1000000000 996741078 996751768 2944 (-232380410) 64=(-110283868):=by decide +kernel
private theorem tail2944:horner (fastNumer 241) 1000000000 996741078 996751768 2944 1876=(-110283868):=append_certificate (j:=2944) (h:=64) (m:=1812) tail3008 step2944
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2880:block (fastNumer 241) 1000000000 996741078 996751768 2880 (-110283868) 64=(-169897077):=by decide +kernel
private theorem tail2880:horner (fastNumer 241) 1000000000 996741078 996751768 2880 1940=(-169897077):=append_certificate (j:=2880) (h:=64) (m:=1876) tail2944 step2880
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2816:block (fastNumer 241) 1000000000 996741078 996751768 2816 (-169897077) 64=(-217174653):=by decide +kernel
private theorem tail2816:horner (fastNumer 241) 1000000000 996741078 996751768 2816 2004=(-217174653):=append_certificate (j:=2816) (h:=64) (m:=1940) tail2880 step2816
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2752:block (fastNumer 241) 1000000000 996741078 996751768 2752 (-217174653) 64=36792500:=by decide +kernel
private theorem tail2752:horner (fastNumer 241) 1000000000 996741078 996751768 2752 2068=36792500:=append_certificate (j:=2752) (h:=64) (m:=2004) tail2816 step2752
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2688:block (fastNumer 241) 1000000000 996741078 996751768 2688 36792500 64=36714425:=by decide +kernel
private theorem tail2688:horner (fastNumer 241) 1000000000 996741078 996751768 2688 2132=36714425:=append_certificate (j:=2688) (h:=64) (m:=2068) tail2752 step2688
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2624:block (fastNumer 241) 1000000000 996741078 996751768 2624 36714425 64=173586396:=by decide +kernel
private theorem tail2624:horner (fastNumer 241) 1000000000 996741078 996751768 2624 2196=173586396:=append_certificate (j:=2624) (h:=64) (m:=2132) tail2688 step2624
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2560:block (fastNumer 241) 1000000000 996741078 996751768 2560 173586396 64=317361341:=by decide +kernel
private theorem tail2560:horner (fastNumer 241) 1000000000 996741078 996751768 2560 2260=317361341:=append_certificate (j:=2560) (h:=64) (m:=2196) tail2624 step2560
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2496:block (fastNumer 241) 1000000000 996741078 996751768 2496 317361341 64=333305765:=by decide +kernel
private theorem tail2496:horner (fastNumer 241) 1000000000 996741078 996751768 2496 2324=333305765:=append_certificate (j:=2496) (h:=64) (m:=2260) tail2560 step2496
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2432:block (fastNumer 241) 1000000000 996741078 996751768 2432 333305765 64=193921929:=by decide +kernel
private theorem tail2432:horner (fastNumer 241) 1000000000 996741078 996751768 2432 2388=193921929:=append_certificate (j:=2432) (h:=64) (m:=2324) tail2496 step2432
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2368:block (fastNumer 241) 1000000000 996741078 996751768 2368 193921929 64=28970851:=by decide +kernel
private theorem tail2368:horner (fastNumer 241) 1000000000 996741078 996751768 2368 2452=28970851:=append_certificate (j:=2368) (h:=64) (m:=2388) tail2432 step2368
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2304:block (fastNumer 241) 1000000000 996741078 996751768 2304 28970851 64=288041842:=by decide +kernel
private theorem tail2304:horner (fastNumer 241) 1000000000 996741078 996751768 2304 2516=288041842:=append_certificate (j:=2304) (h:=64) (m:=2452) tail2368 step2304
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2240:block (fastNumer 241) 1000000000 996741078 996751768 2240 288041842 64=241128075:=by decide +kernel
private theorem tail2240:horner (fastNumer 241) 1000000000 996741078 996751768 2240 2580=241128075:=append_certificate (j:=2240) (h:=64) (m:=2516) tail2304 step2240
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2176:block (fastNumer 241) 1000000000 996741078 996751768 2176 241128075 64=272208311:=by decide +kernel
private theorem tail2176:horner (fastNumer 241) 1000000000 996741078 996751768 2176 2644=272208311:=append_certificate (j:=2176) (h:=64) (m:=2580) tail2240 step2176
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2112:block (fastNumer 241) 1000000000 996741078 996751768 2112 272208311 64=220404972:=by decide +kernel
private theorem tail2112:horner (fastNumer 241) 1000000000 996741078 996751768 2112 2708=220404972:=append_certificate (j:=2112) (h:=64) (m:=2644) tail2176 step2112
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2048:block (fastNumer 241) 1000000000 996741078 996751768 2048 220404972 64=254933792:=by decide +kernel
private theorem tail2048:horner (fastNumer 241) 1000000000 996741078 996751768 2048 2772=254933792:=append_certificate (j:=2048) (h:=64) (m:=2708) tail2112 step2048
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1984:block (fastNumer 241) 1000000000 996741078 996751768 1984 254933792 64=303047760:=by decide +kernel
private theorem tail1984:horner (fastNumer 241) 1000000000 996741078 996751768 1984 2836=303047760:=append_certificate (j:=1984) (h:=64) (m:=2772) tail2048 step1984
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1920:block (fastNumer 241) 1000000000 996741078 996751768 1920 303047760 64=384397675:=by decide +kernel
private theorem tail1920:horner (fastNumer 241) 1000000000 996741078 996751768 1920 2900=384397675:=append_certificate (j:=1920) (h:=64) (m:=2836) tail1984 step1920
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1856:block (fastNumer 241) 1000000000 996741078 996751768 1856 384397675 64=72544347:=by decide +kernel
private theorem tail1856:horner (fastNumer 241) 1000000000 996741078 996751768 1856 2964=72544347:=append_certificate (j:=1856) (h:=64) (m:=2900) tail1920 step1856
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1792:block (fastNumer 241) 1000000000 996741078 996751768 1792 72544347 64=(-1446716):=by decide +kernel
private theorem tail1792:horner (fastNumer 241) 1000000000 996741078 996751768 1792 3028=(-1446716):=append_certificate (j:=1792) (h:=64) (m:=2964) tail1856 step1792
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1728:block (fastNumer 241) 1000000000 996741078 996751768 1728 (-1446716) 64=226668425:=by decide +kernel
private theorem tail1728:horner (fastNumer 241) 1000000000 996741078 996751768 1728 3092=226668425:=append_certificate (j:=1728) (h:=64) (m:=3028) tail1792 step1728
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1664:block (fastNumer 241) 1000000000 996741078 996751768 1664 226668425 64=531407929:=by decide +kernel
private theorem tail1664:horner (fastNumer 241) 1000000000 996741078 996751768 1664 3156=531407929:=append_certificate (j:=1664) (h:=64) (m:=3092) tail1728 step1664
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1600:block (fastNumer 241) 1000000000 996741078 996751768 1600 531407929 64=210534334:=by decide +kernel
private theorem tail1600:horner (fastNumer 241) 1000000000 996741078 996751768 1600 3220=210534334:=append_certificate (j:=1600) (h:=64) (m:=3156) tail1664 step1600
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1536:block (fastNumer 241) 1000000000 996741078 996751768 1536 210534334 64=189898804:=by decide +kernel
private theorem tail1536:horner (fastNumer 241) 1000000000 996741078 996751768 1536 3284=189898804:=append_certificate (j:=1536) (h:=64) (m:=3220) tail1600 step1536
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1472:block (fastNumer 241) 1000000000 996741078 996751768 1472 189898804 64=56521205:=by decide +kernel
private theorem tail1472:horner (fastNumer 241) 1000000000 996741078 996751768 1472 3348=56521205:=append_certificate (j:=1472) (h:=64) (m:=3284) tail1536 step1472
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1408:block (fastNumer 241) 1000000000 996741078 996751768 1408 56521205 64=(-392603748):=by decide +kernel
private theorem tail1408:horner (fastNumer 241) 1000000000 996741078 996751768 1408 3412=(-392603748):=append_certificate (j:=1408) (h:=64) (m:=3348) tail1472 step1408
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1344:block (fastNumer 241) 1000000000 996741078 996751768 1344 (-392603748) 64=(-368325549):=by decide +kernel
private theorem tail1344:horner (fastNumer 241) 1000000000 996741078 996751768 1344 3476=(-368325549):=append_certificate (j:=1344) (h:=64) (m:=3412) tail1408 step1344
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1280:block (fastNumer 241) 1000000000 996741078 996751768 1280 (-368325549) 64=(-239666610):=by decide +kernel
private theorem tail1280:horner (fastNumer 241) 1000000000 996741078 996751768 1280 3540=(-239666610):=append_certificate (j:=1280) (h:=64) (m:=3476) tail1344 step1280
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1216:block (fastNumer 241) 1000000000 996741078 996751768 1216 (-239666610) 64=(-323356699):=by decide +kernel
private theorem tail1216:horner (fastNumer 241) 1000000000 996741078 996751768 1216 3604=(-323356699):=append_certificate (j:=1216) (h:=64) (m:=3540) tail1280 step1216
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1152:block (fastNumer 241) 1000000000 996741078 996751768 1152 (-323356699) 64=(-192486063):=by decide +kernel
private theorem tail1152:horner (fastNumer 241) 1000000000 996741078 996751768 1152 3668=(-192486063):=append_certificate (j:=1152) (h:=64) (m:=3604) tail1216 step1152
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1088:block (fastNumer 241) 1000000000 996741078 996751768 1088 (-192486063) 64=(-83946467):=by decide +kernel
private theorem tail1088:horner (fastNumer 241) 1000000000 996741078 996751768 1088 3732=(-83946467):=append_certificate (j:=1088) (h:=64) (m:=3668) tail1152 step1088
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1024:block (fastNumer 241) 1000000000 996741078 996751768 1024 (-83946467) 64=(-214975734):=by decide +kernel
private theorem tail1024:horner (fastNumer 241) 1000000000 996741078 996751768 1024 3796=(-214975734):=append_certificate (j:=1024) (h:=64) (m:=3732) tail1088 step1024
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step960:block (fastNumer 241) 1000000000 996741078 996751768 960 (-214975734) 64=(-130555034):=by decide +kernel
private theorem tail960:horner (fastNumer 241) 1000000000 996741078 996751768 960 3860=(-130555034):=append_certificate (j:=960) (h:=64) (m:=3796) tail1024 step960
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step896:block (fastNumer 241) 1000000000 996741078 996751768 896 (-130555034) 64=(-21003020):=by decide +kernel
private theorem tail896:horner (fastNumer 241) 1000000000 996741078 996751768 896 3924=(-21003020):=append_certificate (j:=896) (h:=64) (m:=3860) tail960 step896
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step832:block (fastNumer 241) 1000000000 996741078 996751768 832 (-21003020) 64=504985735:=by decide +kernel
private theorem tail832:horner (fastNumer 241) 1000000000 996741078 996751768 832 3988=504985735:=append_certificate (j:=832) (h:=64) (m:=3924) tail896 step832
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step768:block (fastNumer 241) 1000000000 996741078 996751768 768 504985735 64=703773558:=by decide +kernel
private theorem tail768:horner (fastNumer 241) 1000000000 996741078 996751768 768 4052=703773558:=append_certificate (j:=768) (h:=64) (m:=3988) tail832 step768
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step704:block (fastNumer 241) 1000000000 996741078 996751768 704 703773558 64=560657794:=by decide +kernel
private theorem tail704:horner (fastNumer 241) 1000000000 996741078 996751768 704 4116=560657794:=append_certificate (j:=704) (h:=64) (m:=4052) tail768 step704
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step640:block (fastNumer 241) 1000000000 996741078 996751768 640 560657794 64=45138018:=by decide +kernel
private theorem tail640:horner (fastNumer 241) 1000000000 996741078 996751768 640 4180=45138018:=append_certificate (j:=640) (h:=64) (m:=4116) tail704 step640
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step576:block (fastNumer 241) 1000000000 996741078 996751768 576 45138018 64=(-333898100):=by decide +kernel
private theorem tail576:horner (fastNumer 241) 1000000000 996741078 996751768 576 4244=(-333898100):=append_certificate (j:=576) (h:=64) (m:=4180) tail640 step576
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step512:block (fastNumer 241) 1000000000 996741078 996751768 512 (-333898100) 64=(-102535102):=by decide +kernel
private theorem tail512:horner (fastNumer 241) 1000000000 996741078 996751768 512 4308=(-102535102):=append_certificate (j:=512) (h:=64) (m:=4244) tail576 step512
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step448:block (fastNumer 241) 1000000000 996741078 996751768 448 (-102535102) 64=511375982:=by decide +kernel
private theorem tail448:horner (fastNumer 241) 1000000000 996741078 996751768 448 4372=511375982:=append_certificate (j:=448) (h:=64) (m:=4308) tail512 step448
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step384:block (fastNumer 241) 1000000000 996741078 996751768 384 511375982 64=567116608:=by decide +kernel
private theorem tail384:horner (fastNumer 241) 1000000000 996741078 996751768 384 4436=567116608:=append_certificate (j:=384) (h:=64) (m:=4372) tail448 step384
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step320:block (fastNumer 241) 1000000000 996741078 996751768 320 567116608 64=592165667:=by decide +kernel
private theorem tail320:horner (fastNumer 241) 1000000000 996741078 996751768 320 4500=592165667:=append_certificate (j:=320) (h:=64) (m:=4436) tail384 step320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step256:block (fastNumer 241) 1000000000 996741078 996751768 256 592165667 64=143318523:=by decide +kernel
private theorem tail256:horner (fastNumer 241) 1000000000 996741078 996751768 256 4564=143318523:=append_certificate (j:=256) (h:=64) (m:=4500) tail320 step256
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step192:block (fastNumer 241) 1000000000 996741078 996751768 192 143318523 64=(-69239955):=by decide +kernel
private theorem tail192:horner (fastNumer 241) 1000000000 996741078 996751768 192 4628=(-69239955):=append_certificate (j:=192) (h:=64) (m:=4564) tail256 step192
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step128:block (fastNumer 241) 1000000000 996741078 996751768 128 (-69239955) 64=1129308952:=by decide +kernel
private theorem tail128:horner (fastNumer 241) 1000000000 996741078 996751768 128 4692=1129308952:=append_certificate (j:=128) (h:=64) (m:=4628) tail192 step128
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step64:block (fastNumer 241) 1000000000 996741078 996751768 64 1129308952 64=974215015:=by decide +kernel
private theorem tail64:horner (fastNumer 241) 1000000000 996741078 996751768 64 4756=974215015:=append_certificate (j:=64) (h:=64) (m:=4692) tail128 step64
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step0:block (fastNumer 241) 1000000000 996741078 996751768 0 974215015 64=3820947978:=by decide +kernel
private theorem tail0:horner (fastNumer 241) 1000000000 996741078 996751768 0 4820=3820947978:=append_certificate (j:=0) (h:=64) (m:=4756) tail64 step0
theorem positive:0<(radialValue (jacChar 241)).re:=by
  apply certified_positive (k:=60) (S:=1000000000) (lo:=996741078) (hi:=996751768) (by decide) (show Nat.Prime 241 by norm_num).squarefree
  · decide
  · decide
  · norm_num
  · norm_num
  · rw [fastNumer_eq,show 20*241=4820 by decide,tail0];decide
#print axioms positive
end RadialBlock241
end PowerfulEuclid.CoefficientGrowth.GaussianShells
