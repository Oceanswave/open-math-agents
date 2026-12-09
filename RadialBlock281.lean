import FactoredHornerCheck
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open PowerfulEuclid.HornerBounds PowerfulEuclid.RadialLimits PowerfulEuclid.TwistSymbols
namespace RadialBlock281

private theorem tail5620:horner (fastNumer 281) 1000000000 997204982 997212862 5620 0=0:=rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5568:block (fastNumer 281) 1000000000 997204982 997212862 5568 0 52=197304405:=by decide +kernel
private theorem tail5568:horner (fastNumer 281) 1000000000 997204982 997212862 5568 52=197304405:=append_certificate (j:=5568) (h:=52) (m:=0) tail5620 step5568
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5504:block (fastNumer 281) 1000000000 997204982 997212862 5504 197304405 64=66860669:=by decide +kernel
private theorem tail5504:horner (fastNumer 281) 1000000000 997204982 997212862 5504 116=66860669:=append_certificate (j:=5504) (h:=64) (m:=52) tail5568 step5504
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5440:block (fastNumer 281) 1000000000 997204982 997212862 5440 66860669 64=114129552:=by decide +kernel
private theorem tail5440:horner (fastNumer 281) 1000000000 997204982 997212862 5440 180=114129552:=append_certificate (j:=5440) (h:=64) (m:=116) tail5504 step5440
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5376:block (fastNumer 281) 1000000000 997204982 997212862 5376 114129552 64=47964308:=by decide +kernel
private theorem tail5376:horner (fastNumer 281) 1000000000 997204982 997212862 5376 244=47964308:=append_certificate (j:=5376) (h:=64) (m:=180) tail5440 step5376
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5312:block (fastNumer 281) 1000000000 997204982 997212862 5312 47964308 64=3731675:=by decide +kernel
private theorem tail5312:horner (fastNumer 281) 1000000000 997204982 997212862 5312 308=3731675:=append_certificate (j:=5312) (h:=64) (m:=244) tail5376 step5312
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5248:block (fastNumer 281) 1000000000 997204982 997212862 5248 3731675 64=50838469:=by decide +kernel
private theorem tail5248:horner (fastNumer 281) 1000000000 997204982 997212862 5248 372=50838469:=append_certificate (j:=5248) (h:=64) (m:=308) tail5312 step5248
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5184:block (fastNumer 281) 1000000000 997204982 997212862 5184 50838469 64=22756443:=by decide +kernel
private theorem tail5184:horner (fastNumer 281) 1000000000 997204982 997212862 5184 436=22756443:=append_certificate (j:=5184) (h:=64) (m:=372) tail5248 step5184
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5120:block (fastNumer 281) 1000000000 997204982 997212862 5120 22756443 64=68856444:=by decide +kernel
private theorem tail5120:horner (fastNumer 281) 1000000000 997204982 997212862 5120 500=68856444:=append_certificate (j:=5120) (h:=64) (m:=436) tail5184 step5120
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5056:block (fastNumer 281) 1000000000 997204982 997212862 5056 68856444 64=(-31564094):=by decide +kernel
private theorem tail5056:horner (fastNumer 281) 1000000000 997204982 997212862 5056 564=(-31564094):=append_certificate (j:=5056) (h:=64) (m:=500) tail5120 step5056
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4992:block (fastNumer 281) 1000000000 997204982 997212862 4992 (-31564094) 64=23689461:=by decide +kernel
private theorem tail4992:horner (fastNumer 281) 1000000000 997204982 997212862 4992 628=23689461:=append_certificate (j:=4992) (h:=64) (m:=564) tail5056 step4992
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4928:block (fastNumer 281) 1000000000 997204982 997212862 4928 23689461 64=65213092:=by decide +kernel
private theorem tail4928:horner (fastNumer 281) 1000000000 997204982 997212862 4928 692=65213092:=append_certificate (j:=4928) (h:=64) (m:=628) tail4992 step4928
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4864:block (fastNumer 281) 1000000000 997204982 997212862 4864 65213092 64=225501954:=by decide +kernel
private theorem tail4864:horner (fastNumer 281) 1000000000 997204982 997212862 4864 756=225501954:=append_certificate (j:=4864) (h:=64) (m:=692) tail4928 step4864
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4800:block (fastNumer 281) 1000000000 997204982 997212862 4800 225501954 64=64766395:=by decide +kernel
private theorem tail4800:horner (fastNumer 281) 1000000000 997204982 997212862 4800 820=64766395:=append_certificate (j:=4800) (h:=64) (m:=756) tail4864 step4800
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4736:block (fastNumer 281) 1000000000 997204982 997212862 4736 64766395 64=253317611:=by decide +kernel
private theorem tail4736:horner (fastNumer 281) 1000000000 997204982 997212862 4736 884=253317611:=append_certificate (j:=4736) (h:=64) (m:=820) tail4800 step4736
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4672:block (fastNumer 281) 1000000000 997204982 997212862 4672 253317611 64=247114437:=by decide +kernel
private theorem tail4672:horner (fastNumer 281) 1000000000 997204982 997212862 4672 948=247114437:=append_certificate (j:=4672) (h:=64) (m:=884) tail4736 step4672
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4608:block (fastNumer 281) 1000000000 997204982 997212862 4608 247114437 64=161444702:=by decide +kernel
private theorem tail4608:horner (fastNumer 281) 1000000000 997204982 997212862 4608 1012=161444702:=append_certificate (j:=4608) (h:=64) (m:=948) tail4672 step4608
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4544:block (fastNumer 281) 1000000000 997204982 997212862 4544 161444702 64=194115977:=by decide +kernel
private theorem tail4544:horner (fastNumer 281) 1000000000 997204982 997212862 4544 1076=194115977:=append_certificate (j:=4544) (h:=64) (m:=1012) tail4608 step4544
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4480:block (fastNumer 281) 1000000000 997204982 997212862 4480 194115977 64=48076904:=by decide +kernel
private theorem tail4480:horner (fastNumer 281) 1000000000 997204982 997212862 4480 1140=48076904:=append_certificate (j:=4480) (h:=64) (m:=1076) tail4544 step4480
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4416:block (fastNumer 281) 1000000000 997204982 997212862 4416 48076904 64=(-75727503):=by decide +kernel
private theorem tail4416:horner (fastNumer 281) 1000000000 997204982 997212862 4416 1204=(-75727503):=append_certificate (j:=4416) (h:=64) (m:=1140) tail4480 step4416
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4352:block (fastNumer 281) 1000000000 997204982 997212862 4352 (-75727503) 64=(-42195629):=by decide +kernel
private theorem tail4352:horner (fastNumer 281) 1000000000 997204982 997212862 4352 1268=(-42195629):=append_certificate (j:=4352) (h:=64) (m:=1204) tail4416 step4352
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4288:block (fastNumer 281) 1000000000 997204982 997212862 4288 (-42195629) 64=(-248485447):=by decide +kernel
private theorem tail4288:horner (fastNumer 281) 1000000000 997204982 997212862 4288 1332=(-248485447):=append_certificate (j:=4288) (h:=64) (m:=1268) tail4352 step4288
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4224:block (fastNumer 281) 1000000000 997204982 997212862 4224 (-248485447) 64=(-263808100):=by decide +kernel
private theorem tail4224:horner (fastNumer 281) 1000000000 997204982 997212862 4224 1396=(-263808100):=append_certificate (j:=4224) (h:=64) (m:=1332) tail4288 step4224
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4160:block (fastNumer 281) 1000000000 997204982 997212862 4160 (-263808100) 64=(-247405250):=by decide +kernel
private theorem tail4160:horner (fastNumer 281) 1000000000 997204982 997212862 4160 1460=(-247405250):=append_certificate (j:=4160) (h:=64) (m:=1396) tail4224 step4160
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4096:block (fastNumer 281) 1000000000 997204982 997212862 4096 (-247405250) 64=(-409910476):=by decide +kernel
private theorem tail4096:horner (fastNumer 281) 1000000000 997204982 997212862 4096 1524=(-409910476):=append_certificate (j:=4096) (h:=64) (m:=1460) tail4160 step4096
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4032:block (fastNumer 281) 1000000000 997204982 997212862 4032 (-409910476) 64=(-291089310):=by decide +kernel
private theorem tail4032:horner (fastNumer 281) 1000000000 997204982 997212862 4032 1588=(-291089310):=append_certificate (j:=4032) (h:=64) (m:=1524) tail4096 step4032
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3968:block (fastNumer 281) 1000000000 997204982 997212862 3968 (-291089310) 64=(-271414664):=by decide +kernel
private theorem tail3968:horner (fastNumer 281) 1000000000 997204982 997212862 3968 1652=(-271414664):=append_certificate (j:=3968) (h:=64) (m:=1588) tail4032 step3968
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3904:block (fastNumer 281) 1000000000 997204982 997212862 3904 (-271414664) 64=(-263050474):=by decide +kernel
private theorem tail3904:horner (fastNumer 281) 1000000000 997204982 997212862 3904 1716=(-263050474):=append_certificate (j:=3904) (h:=64) (m:=1652) tail3968 step3904
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3840:block (fastNumer 281) 1000000000 997204982 997212862 3840 (-263050474) 64=(-278142963):=by decide +kernel
private theorem tail3840:horner (fastNumer 281) 1000000000 997204982 997212862 3840 1780=(-278142963):=append_certificate (j:=3840) (h:=64) (m:=1716) tail3904 step3840
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3776:block (fastNumer 281) 1000000000 997204982 997212862 3776 (-278142963) 64=(-161617033):=by decide +kernel
private theorem tail3776:horner (fastNumer 281) 1000000000 997204982 997212862 3776 1844=(-161617033):=append_certificate (j:=3776) (h:=64) (m:=1780) tail3840 step3776
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3712:block (fastNumer 281) 1000000000 997204982 997212862 3712 (-161617033) 64=(-99929193):=by decide +kernel
private theorem tail3712:horner (fastNumer 281) 1000000000 997204982 997212862 3712 1908=(-99929193):=append_certificate (j:=3712) (h:=64) (m:=1844) tail3776 step3712
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3648:block (fastNumer 281) 1000000000 997204982 997212862 3648 (-99929193) 64=186185116:=by decide +kernel
private theorem tail3648:horner (fastNumer 281) 1000000000 997204982 997212862 3648 1972=186185116:=append_certificate (j:=3648) (h:=64) (m:=1908) tail3712 step3648
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3584:block (fastNumer 281) 1000000000 997204982 997212862 3584 186185116 64=54652426:=by decide +kernel
private theorem tail3584:horner (fastNumer 281) 1000000000 997204982 997212862 3584 2036=54652426:=append_certificate (j:=3584) (h:=64) (m:=1972) tail3648 step3584
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3520:block (fastNumer 281) 1000000000 997204982 997212862 3520 54652426 64=(-19248465):=by decide +kernel
private theorem tail3520:horner (fastNumer 281) 1000000000 997204982 997212862 3520 2100=(-19248465):=append_certificate (j:=3520) (h:=64) (m:=2036) tail3584 step3520
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3456:block (fastNumer 281) 1000000000 997204982 997212862 3456 (-19248465) 64=(-277399191):=by decide +kernel
private theorem tail3456:horner (fastNumer 281) 1000000000 997204982 997212862 3456 2164=(-277399191):=append_certificate (j:=3456) (h:=64) (m:=2100) tail3520 step3456
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3392:block (fastNumer 281) 1000000000 997204982 997212862 3392 (-277399191) 64=(-331902810):=by decide +kernel
private theorem tail3392:horner (fastNumer 281) 1000000000 997204982 997212862 3392 2228=(-331902810):=append_certificate (j:=3392) (h:=64) (m:=2164) tail3456 step3392
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3328:block (fastNumer 281) 1000000000 997204982 997212862 3328 (-331902810) 64=(-313122022):=by decide +kernel
private theorem tail3328:horner (fastNumer 281) 1000000000 997204982 997212862 3328 2292=(-313122022):=append_certificate (j:=3328) (h:=64) (m:=2228) tail3392 step3328
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3264:block (fastNumer 281) 1000000000 997204982 997212862 3264 (-313122022) 64=(-298183464):=by decide +kernel
private theorem tail3264:horner (fastNumer 281) 1000000000 997204982 997212862 3264 2356=(-298183464):=append_certificate (j:=3264) (h:=64) (m:=2292) tail3328 step3264
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3200:block (fastNumer 281) 1000000000 997204982 997212862 3200 (-298183464) 64=102353829:=by decide +kernel
private theorem tail3200:horner (fastNumer 281) 1000000000 997204982 997212862 3200 2420=102353829:=append_certificate (j:=3200) (h:=64) (m:=2356) tail3264 step3200
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3136:block (fastNumer 281) 1000000000 997204982 997212862 3136 102353829 64=(-91560418):=by decide +kernel
private theorem tail3136:horner (fastNumer 281) 1000000000 997204982 997212862 3136 2484=(-91560418):=append_certificate (j:=3136) (h:=64) (m:=2420) tail3200 step3136
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3072:block (fastNumer 281) 1000000000 997204982 997212862 3072 (-91560418) 64=(-169628108):=by decide +kernel
private theorem tail3072:horner (fastNumer 281) 1000000000 997204982 997212862 3072 2548=(-169628108):=append_certificate (j:=3072) (h:=64) (m:=2484) tail3136 step3072
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3008:block (fastNumer 281) 1000000000 997204982 997212862 3008 (-169628108) 64=(-346419775):=by decide +kernel
private theorem tail3008:horner (fastNumer 281) 1000000000 997204982 997212862 3008 2612=(-346419775):=append_certificate (j:=3008) (h:=64) (m:=2548) tail3072 step3008
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2944:block (fastNumer 281) 1000000000 997204982 997212862 2944 (-346419775) 64=(-303070187):=by decide +kernel
private theorem tail2944:horner (fastNumer 281) 1000000000 997204982 997212862 2944 2676=(-303070187):=append_certificate (j:=2944) (h:=64) (m:=2612) tail3008 step2944
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2880:block (fastNumer 281) 1000000000 997204982 997212862 2880 (-303070187) 64=(-290916724):=by decide +kernel
private theorem tail2880:horner (fastNumer 281) 1000000000 997204982 997212862 2880 2740=(-290916724):=append_certificate (j:=2880) (h:=64) (m:=2676) tail2944 step2880
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2816:block (fastNumer 281) 1000000000 997204982 997212862 2816 (-290916724) 64=(-141899881):=by decide +kernel
private theorem tail2816:horner (fastNumer 281) 1000000000 997204982 997212862 2816 2804=(-141899881):=append_certificate (j:=2816) (h:=64) (m:=2740) tail2880 step2816
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2752:block (fastNumer 281) 1000000000 997204982 997212862 2752 (-141899881) 64=(-57383269):=by decide +kernel
private theorem tail2752:horner (fastNumer 281) 1000000000 997204982 997212862 2752 2868=(-57383269):=append_certificate (j:=2752) (h:=64) (m:=2804) tail2816 step2752
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2688:block (fastNumer 281) 1000000000 997204982 997212862 2688 (-57383269) 64=138128739:=by decide +kernel
private theorem tail2688:horner (fastNumer 281) 1000000000 997204982 997212862 2688 2932=138128739:=append_certificate (j:=2688) (h:=64) (m:=2868) tail2752 step2688
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2624:block (fastNumer 281) 1000000000 997204982 997212862 2624 138128739 64=229111387:=by decide +kernel
private theorem tail2624:horner (fastNumer 281) 1000000000 997204982 997212862 2624 2996=229111387:=append_certificate (j:=2624) (h:=64) (m:=2932) tail2688 step2624
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2560:block (fastNumer 281) 1000000000 997204982 997212862 2560 229111387 64=275389340:=by decide +kernel
private theorem tail2560:horner (fastNumer 281) 1000000000 997204982 997212862 2560 3060=275389340:=append_certificate (j:=2560) (h:=64) (m:=2996) tail2624 step2560
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2496:block (fastNumer 281) 1000000000 997204982 997212862 2496 275389340 64=332400403:=by decide +kernel
private theorem tail2496:horner (fastNumer 281) 1000000000 997204982 997212862 2496 3124=332400403:=append_certificate (j:=2496) (h:=64) (m:=3060) tail2560 step2496
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2432:block (fastNumer 281) 1000000000 997204982 997212862 2432 332400403 64=191104758:=by decide +kernel
private theorem tail2432:horner (fastNumer 281) 1000000000 997204982 997212862 2432 3188=191104758:=append_certificate (j:=2432) (h:=64) (m:=3124) tail2496 step2432
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2368:block (fastNumer 281) 1000000000 997204982 997212862 2368 191104758 64=504433263:=by decide +kernel
private theorem tail2368:horner (fastNumer 281) 1000000000 997204982 997212862 2368 3252=504433263:=append_certificate (j:=2368) (h:=64) (m:=3188) tail2432 step2368
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2304:block (fastNumer 281) 1000000000 997204982 997212862 2304 504433263 64=568773770:=by decide +kernel
private theorem tail2304:horner (fastNumer 281) 1000000000 997204982 997212862 2304 3316=568773770:=append_certificate (j:=2304) (h:=64) (m:=3252) tail2368 step2304
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2240:block (fastNumer 281) 1000000000 997204982 997212862 2240 568773770 64=188894405:=by decide +kernel
private theorem tail2240:horner (fastNumer 281) 1000000000 997204982 997212862 2240 3380=188894405:=append_certificate (j:=2240) (h:=64) (m:=3316) tail2304 step2240
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2176:block (fastNumer 281) 1000000000 997204982 997212862 2176 188894405 64=82113442:=by decide +kernel
private theorem tail2176:horner (fastNumer 281) 1000000000 997204982 997212862 2176 3444=82113442:=append_certificate (j:=2176) (h:=64) (m:=3380) tail2240 step2176
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2112:block (fastNumer 281) 1000000000 997204982 997212862 2112 82113442 64=129401679:=by decide +kernel
private theorem tail2112:horner (fastNumer 281) 1000000000 997204982 997212862 2112 3508=129401679:=append_certificate (j:=2112) (h:=64) (m:=3444) tail2176 step2112
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2048:block (fastNumer 281) 1000000000 997204982 997212862 2048 129401679 64=1481248:=by decide +kernel
private theorem tail2048:horner (fastNumer 281) 1000000000 997204982 997212862 2048 3572=1481248:=append_certificate (j:=2048) (h:=64) (m:=3508) tail2112 step2048
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1984:block (fastNumer 281) 1000000000 997204982 997212862 1984 1481248 64=(-55083672):=by decide +kernel
private theorem tail1984:horner (fastNumer 281) 1000000000 997204982 997212862 1984 3636=(-55083672):=append_certificate (j:=1984) (h:=64) (m:=3572) tail2048 step1984
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1920:block (fastNumer 281) 1000000000 997204982 997212862 1920 (-55083672) 64=(-154687288):=by decide +kernel
private theorem tail1920:horner (fastNumer 281) 1000000000 997204982 997212862 1920 3700=(-154687288):=append_certificate (j:=1920) (h:=64) (m:=3636) tail1984 step1920
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1856:block (fastNumer 281) 1000000000 997204982 997212862 1856 (-154687288) 64=11355692:=by decide +kernel
private theorem tail1856:horner (fastNumer 281) 1000000000 997204982 997212862 1856 3764=11355692:=append_certificate (j:=1856) (h:=64) (m:=3700) tail1920 step1856
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1792:block (fastNumer 281) 1000000000 997204982 997212862 1792 11355692 64=58760591:=by decide +kernel
private theorem tail1792:horner (fastNumer 281) 1000000000 997204982 997212862 1792 3828=58760591:=append_certificate (j:=1792) (h:=64) (m:=3764) tail1856 step1792
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1728:block (fastNumer 281) 1000000000 997204982 997212862 1728 58760591 64=(-107730920):=by decide +kernel
private theorem tail1728:horner (fastNumer 281) 1000000000 997204982 997212862 1728 3892=(-107730920):=append_certificate (j:=1728) (h:=64) (m:=3828) tail1792 step1728
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1664:block (fastNumer 281) 1000000000 997204982 997212862 1664 (-107730920) 64=42995157:=by decide +kernel
private theorem tail1664:horner (fastNumer 281) 1000000000 997204982 997212862 1664 3956=42995157:=append_certificate (j:=1664) (h:=64) (m:=3892) tail1728 step1664
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1600:block (fastNumer 281) 1000000000 997204982 997212862 1600 42995157 64=(-183911200):=by decide +kernel
private theorem tail1600:horner (fastNumer 281) 1000000000 997204982 997212862 1600 4020=(-183911200):=append_certificate (j:=1600) (h:=64) (m:=3956) tail1664 step1600
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1536:block (fastNumer 281) 1000000000 997204982 997212862 1536 (-183911200) 64=(-378852493):=by decide +kernel
private theorem tail1536:horner (fastNumer 281) 1000000000 997204982 997212862 1536 4084=(-378852493):=append_certificate (j:=1536) (h:=64) (m:=4020) tail1600 step1536
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1472:block (fastNumer 281) 1000000000 997204982 997212862 1472 (-378852493) 64=(-359693604):=by decide +kernel
private theorem tail1472:horner (fastNumer 281) 1000000000 997204982 997212862 1472 4148=(-359693604):=append_certificate (j:=1472) (h:=64) (m:=4084) tail1536 step1472
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1408:block (fastNumer 281) 1000000000 997204982 997212862 1408 (-359693604) 64=(-133374531):=by decide +kernel
private theorem tail1408:horner (fastNumer 281) 1000000000 997204982 997212862 1408 4212=(-133374531):=append_certificate (j:=1408) (h:=64) (m:=4148) tail1472 step1408
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1344:block (fastNumer 281) 1000000000 997204982 997212862 1344 (-133374531) 64=62041059:=by decide +kernel
private theorem tail1344:horner (fastNumer 281) 1000000000 997204982 997212862 1344 4276=62041059:=append_certificate (j:=1344) (h:=64) (m:=4212) tail1408 step1344
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1280:block (fastNumer 281) 1000000000 997204982 997212862 1280 62041059 64=(-146745883):=by decide +kernel
private theorem tail1280:horner (fastNumer 281) 1000000000 997204982 997212862 1280 4340=(-146745883):=append_certificate (j:=1280) (h:=64) (m:=4276) tail1344 step1280
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1216:block (fastNumer 281) 1000000000 997204982 997212862 1216 (-146745883) 64=(-31398860):=by decide +kernel
private theorem tail1216:horner (fastNumer 281) 1000000000 997204982 997212862 1216 4404=(-31398860):=append_certificate (j:=1216) (h:=64) (m:=4340) tail1280 step1216
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1152:block (fastNumer 281) 1000000000 997204982 997212862 1152 (-31398860) 64=(-281097306):=by decide +kernel
private theorem tail1152:horner (fastNumer 281) 1000000000 997204982 997212862 1152 4468=(-281097306):=append_certificate (j:=1152) (h:=64) (m:=4404) tail1216 step1152
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1088:block (fastNumer 281) 1000000000 997204982 997212862 1088 (-281097306) 64=(-71167283):=by decide +kernel
private theorem tail1088:horner (fastNumer 281) 1000000000 997204982 997212862 1088 4532=(-71167283):=append_certificate (j:=1088) (h:=64) (m:=4468) tail1152 step1088
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1024:block (fastNumer 281) 1000000000 997204982 997212862 1024 (-71167283) 64=(-169948874):=by decide +kernel
private theorem tail1024:horner (fastNumer 281) 1000000000 997204982 997212862 1024 4596=(-169948874):=append_certificate (j:=1024) (h:=64) (m:=4532) tail1088 step1024
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step960:block (fastNumer 281) 1000000000 997204982 997212862 960 (-169948874) 64=50407863:=by decide +kernel
private theorem tail960:horner (fastNumer 281) 1000000000 997204982 997212862 960 4660=50407863:=append_certificate (j:=960) (h:=64) (m:=4596) tail1024 step960
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step896:block (fastNumer 281) 1000000000 997204982 997212862 896 50407863 64=159286023:=by decide +kernel
private theorem tail896:horner (fastNumer 281) 1000000000 997204982 997212862 896 4724=159286023:=append_certificate (j:=896) (h:=64) (m:=4660) tail960 step896
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step832:block (fastNumer 281) 1000000000 997204982 997212862 832 159286023 64=412116233:=by decide +kernel
private theorem tail832:horner (fastNumer 281) 1000000000 997204982 997212862 832 4788=412116233:=append_certificate (j:=832) (h:=64) (m:=4724) tail896 step832
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step768:block (fastNumer 281) 1000000000 997204982 997212862 768 412116233 64=(-19990026):=by decide +kernel
private theorem tail768:horner (fastNumer 281) 1000000000 997204982 997212862 768 4852=(-19990026):=append_certificate (j:=768) (h:=64) (m:=4788) tail832 step768
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step704:block (fastNumer 281) 1000000000 997204982 997212862 704 (-19990026) 64=140184652:=by decide +kernel
private theorem tail704:horner (fastNumer 281) 1000000000 997204982 997212862 704 4916=140184652:=append_certificate (j:=704) (h:=64) (m:=4852) tail768 step704
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step640:block (fastNumer 281) 1000000000 997204982 997212862 640 140184652 64=(-527891260):=by decide +kernel
private theorem tail640:horner (fastNumer 281) 1000000000 997204982 997212862 640 4980=(-527891260):=append_certificate (j:=640) (h:=64) (m:=4916) tail704 step640
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step576:block (fastNumer 281) 1000000000 997204982 997212862 576 (-527891260) 64=(-917877556):=by decide +kernel
private theorem tail576:horner (fastNumer 281) 1000000000 997204982 997212862 576 5044=(-917877556):=append_certificate (j:=576) (h:=64) (m:=4980) tail640 step576
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step512:block (fastNumer 281) 1000000000 997204982 997212862 512 (-917877556) 64=(-1022321525):=by decide +kernel
private theorem tail512:horner (fastNumer 281) 1000000000 997204982 997212862 512 5108=(-1022321525):=append_certificate (j:=512) (h:=64) (m:=5044) tail576 step512
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step448:block (fastNumer 281) 1000000000 997204982 997212862 448 (-1022321525) 64=(-1029906898):=by decide +kernel
private theorem tail448:horner (fastNumer 281) 1000000000 997204982 997212862 448 5172=(-1029906898):=append_certificate (j:=448) (h:=64) (m:=5108) tail512 step448
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step384:block (fastNumer 281) 1000000000 997204982 997212862 384 (-1029906898) 64=(-1439963568):=by decide +kernel
private theorem tail384:horner (fastNumer 281) 1000000000 997204982 997212862 384 5236=(-1439963568):=append_certificate (j:=384) (h:=64) (m:=5172) tail448 step384
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step320:block (fastNumer 281) 1000000000 997204982 997212862 320 (-1439963568) 64=(-433500859):=by decide +kernel
private theorem tail320:horner (fastNumer 281) 1000000000 997204982 997212862 320 5300=(-433500859):=append_certificate (j:=320) (h:=64) (m:=5236) tail384 step320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step256:block (fastNumer 281) 1000000000 997204982 997212862 256 (-433500859) 64=(-1255859564):=by decide +kernel
private theorem tail256:horner (fastNumer 281) 1000000000 997204982 997212862 256 5364=(-1255859564):=append_certificate (j:=256) (h:=64) (m:=5300) tail320 step256
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step192:block (fastNumer 281) 1000000000 997204982 997212862 192 (-1255859564) 64=(-1267923212):=by decide +kernel
private theorem tail192:horner (fastNumer 281) 1000000000 997204982 997212862 192 5428=(-1267923212):=append_certificate (j:=192) (h:=64) (m:=5364) tail256 step192
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step128:block (fastNumer 281) 1000000000 997204982 997212862 128 (-1267923212) 64=(-1507148468):=by decide +kernel
private theorem tail128:horner (fastNumer 281) 1000000000 997204982 997212862 128 5492=(-1507148468):=append_certificate (j:=128) (h:=64) (m:=5428) tail192 step128
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step64:block (fastNumer 281) 1000000000 997204982 997212862 64 (-1507148468) 64=(-1407134144):=by decide +kernel
private theorem tail64:horner (fastNumer 281) 1000000000 997204982 997212862 64 5556=(-1407134144):=append_certificate (j:=64) (h:=64) (m:=5492) tail128 step64
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step0:block (fastNumer 281) 1000000000 997204982 997212862 0 (-1407134144) 64=883104018:=by decide +kernel
private theorem tail0:horner (fastNumer 281) 1000000000 997204982 997212862 0 5620=883104018:=append_certificate (j:=0) (h:=64) (m:=5556) tail64 step0
theorem positive:0<(radialValue (jacChar 281)).re:=by
  apply certified_positive (k:=70) (S:=1000000000) (lo:=997204982) (hi:=997212862) (by decide) (show Nat.Prime 281 by norm_num).squarefree
  · decide
  · decide
  · norm_num
  · norm_num
  · rw [fastNumer_eq,show 20*281=5620 by decide,tail0];decide
#print axioms positive
end RadialBlock281
end PowerfulEuclid.CoefficientGrowth.GaussianShells
