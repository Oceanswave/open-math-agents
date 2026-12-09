import FactoredHornerCheck
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open PowerfulEuclid.HornerBounds PowerfulEuclid.RadialLimits PowerfulEuclid.TwistSymbols
namespace RadialBlock353

private theorem tail7060:horner (fastNumer 353) 1000000000 997775070 997780081 7060 0=0:=rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step7040:block (fastNumer 353) 1000000000 997775070 997780081 7040 0 20=27528719:=by decide +kernel
private theorem tail7040:horner (fastNumer 353) 1000000000 997775070 997780081 7040 20=27528719:=append_certificate (j:=7040) (h:=20) (m:=0) tail7060 step7040
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6976:block (fastNumer 353) 1000000000 997775070 997780081 6976 27528719 64=176340297:=by decide +kernel
private theorem tail6976:horner (fastNumer 353) 1000000000 997775070 997780081 6976 84=176340297:=append_certificate (j:=6976) (h:=64) (m:=20) tail7040 step6976
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6912:block (fastNumer 353) 1000000000 997775070 997780081 6912 176340297 64=362904975:=by decide +kernel
private theorem tail6912:horner (fastNumer 353) 1000000000 997775070 997780081 6912 148=362904975:=append_certificate (j:=6912) (h:=64) (m:=84) tail6976 step6912
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6848:block (fastNumer 353) 1000000000 997775070 997780081 6848 362904975 64=53216692:=by decide +kernel
private theorem tail6848:horner (fastNumer 353) 1000000000 997775070 997780081 6848 212=53216692:=append_certificate (j:=6848) (h:=64) (m:=148) tail6912 step6848
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6784:block (fastNumer 353) 1000000000 997775070 997780081 6784 53216692 64=57956952:=by decide +kernel
private theorem tail6784:horner (fastNumer 353) 1000000000 997775070 997780081 6784 276=57956952:=append_certificate (j:=6784) (h:=64) (m:=212) tail6848 step6784
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6720:block (fastNumer 353) 1000000000 997775070 997780081 6720 57956952 64=90618150:=by decide +kernel
private theorem tail6720:horner (fastNumer 353) 1000000000 997775070 997780081 6720 340=90618150:=append_certificate (j:=6720) (h:=64) (m:=276) tail6784 step6720
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6656:block (fastNumer 353) 1000000000 997775070 997780081 6656 90618150 64=104153209:=by decide +kernel
private theorem tail6656:horner (fastNumer 353) 1000000000 997775070 997780081 6656 404=104153209:=append_certificate (j:=6656) (h:=64) (m:=340) tail6720 step6656
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6592:block (fastNumer 353) 1000000000 997775070 997780081 6592 104153209 64=190314816:=by decide +kernel
private theorem tail6592:horner (fastNumer 353) 1000000000 997775070 997780081 6592 468=190314816:=append_certificate (j:=6592) (h:=64) (m:=404) tail6656 step6592
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6528:block (fastNumer 353) 1000000000 997775070 997780081 6528 190314816 64=148407279:=by decide +kernel
private theorem tail6528:horner (fastNumer 353) 1000000000 997775070 997780081 6528 532=148407279:=append_certificate (j:=6528) (h:=64) (m:=468) tail6592 step6528
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6464:block (fastNumer 353) 1000000000 997775070 997780081 6464 148407279 64=190966805:=by decide +kernel
private theorem tail6464:horner (fastNumer 353) 1000000000 997775070 997780081 6464 596=190966805:=append_certificate (j:=6464) (h:=64) (m:=532) tail6528 step6464
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6400:block (fastNumer 353) 1000000000 997775070 997780081 6400 190966805 64=97272108:=by decide +kernel
private theorem tail6400:horner (fastNumer 353) 1000000000 997775070 997780081 6400 660=97272108:=append_certificate (j:=6400) (h:=64) (m:=596) tail6464 step6400
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6336:block (fastNumer 353) 1000000000 997775070 997780081 6336 97272108 64=(-14560325):=by decide +kernel
private theorem tail6336:horner (fastNumer 353) 1000000000 997775070 997780081 6336 724=(-14560325):=append_certificate (j:=6336) (h:=64) (m:=660) tail6400 step6336
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6272:block (fastNumer 353) 1000000000 997775070 997780081 6272 (-14560325) 64=34051145:=by decide +kernel
private theorem tail6272:horner (fastNumer 353) 1000000000 997775070 997780081 6272 788=34051145:=append_certificate (j:=6272) (h:=64) (m:=724) tail6336 step6272
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6208:block (fastNumer 353) 1000000000 997775070 997780081 6208 34051145 64=(-186998554):=by decide +kernel
private theorem tail6208:horner (fastNumer 353) 1000000000 997775070 997780081 6208 852=(-186998554):=append_certificate (j:=6208) (h:=64) (m:=788) tail6272 step6208
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6144:block (fastNumer 353) 1000000000 997775070 997780081 6144 (-186998554) 64=(-235813931):=by decide +kernel
private theorem tail6144:horner (fastNumer 353) 1000000000 997775070 997780081 6144 916=(-235813931):=append_certificate (j:=6144) (h:=64) (m:=852) tail6208 step6144
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6080:block (fastNumer 353) 1000000000 997775070 997780081 6080 (-235813931) 64=(-280508005):=by decide +kernel
private theorem tail6080:horner (fastNumer 353) 1000000000 997775070 997780081 6080 980=(-280508005):=append_certificate (j:=6080) (h:=64) (m:=916) tail6144 step6080
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6016:block (fastNumer 353) 1000000000 997775070 997780081 6016 (-280508005) 64=(-277032923):=by decide +kernel
private theorem tail6016:horner (fastNumer 353) 1000000000 997775070 997780081 6016 1044=(-277032923):=append_certificate (j:=6016) (h:=64) (m:=980) tail6080 step6016
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5952:block (fastNumer 353) 1000000000 997775070 997780081 5952 (-277032923) 64=(-185804254):=by decide +kernel
private theorem tail5952:horner (fastNumer 353) 1000000000 997775070 997780081 5952 1108=(-185804254):=append_certificate (j:=5952) (h:=64) (m:=1044) tail6016 step5952
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5888:block (fastNumer 353) 1000000000 997775070 997780081 5888 (-185804254) 64=(-181451166):=by decide +kernel
private theorem tail5888:horner (fastNumer 353) 1000000000 997775070 997780081 5888 1172=(-181451166):=append_certificate (j:=5888) (h:=64) (m:=1108) tail5952 step5888
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5824:block (fastNumer 353) 1000000000 997775070 997780081 5824 (-181451166) 64=(-223854630):=by decide +kernel
private theorem tail5824:horner (fastNumer 353) 1000000000 997775070 997780081 5824 1236=(-223854630):=append_certificate (j:=5824) (h:=64) (m:=1172) tail5888 step5824
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5760:block (fastNumer 353) 1000000000 997775070 997780081 5760 (-223854630) 64=(-172806130):=by decide +kernel
private theorem tail5760:horner (fastNumer 353) 1000000000 997775070 997780081 5760 1300=(-172806130):=append_certificate (j:=5760) (h:=64) (m:=1236) tail5824 step5760
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5696:block (fastNumer 353) 1000000000 997775070 997780081 5696 (-172806130) 64=(-27502973):=by decide +kernel
private theorem tail5696:horner (fastNumer 353) 1000000000 997775070 997780081 5696 1364=(-27502973):=append_certificate (j:=5696) (h:=64) (m:=1300) tail5760 step5696
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5632:block (fastNumer 353) 1000000000 997775070 997780081 5632 (-27502973) 64=83085033:=by decide +kernel
private theorem tail5632:horner (fastNumer 353) 1000000000 997775070 997780081 5632 1428=83085033:=append_certificate (j:=5632) (h:=64) (m:=1364) tail5696 step5632
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5568:block (fastNumer 353) 1000000000 997775070 997780081 5568 83085033 64=217671459:=by decide +kernel
private theorem tail5568:horner (fastNumer 353) 1000000000 997775070 997780081 5568 1492=217671459:=append_certificate (j:=5568) (h:=64) (m:=1428) tail5632 step5568
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5504:block (fastNumer 353) 1000000000 997775070 997780081 5504 217671459 64=152984453:=by decide +kernel
private theorem tail5504:horner (fastNumer 353) 1000000000 997775070 997780081 5504 1556=152984453:=append_certificate (j:=5504) (h:=64) (m:=1492) tail5568 step5504
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5440:block (fastNumer 353) 1000000000 997775070 997780081 5440 152984453 64=(-60029058):=by decide +kernel
private theorem tail5440:horner (fastNumer 353) 1000000000 997775070 997780081 5440 1620=(-60029058):=append_certificate (j:=5440) (h:=64) (m:=1556) tail5504 step5440
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5376:block (fastNumer 353) 1000000000 997775070 997780081 5376 (-60029058) 64=(-31671823):=by decide +kernel
private theorem tail5376:horner (fastNumer 353) 1000000000 997775070 997780081 5376 1684=(-31671823):=append_certificate (j:=5376) (h:=64) (m:=1620) tail5440 step5376
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5312:block (fastNumer 353) 1000000000 997775070 997780081 5312 (-31671823) 64=91086033:=by decide +kernel
private theorem tail5312:horner (fastNumer 353) 1000000000 997775070 997780081 5312 1748=91086033:=append_certificate (j:=5312) (h:=64) (m:=1684) tail5376 step5312
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5248:block (fastNumer 353) 1000000000 997775070 997780081 5248 91086033 64=(-24809691):=by decide +kernel
private theorem tail5248:horner (fastNumer 353) 1000000000 997775070 997780081 5248 1812=(-24809691):=append_certificate (j:=5248) (h:=64) (m:=1748) tail5312 step5248
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5184:block (fastNumer 353) 1000000000 997775070 997780081 5184 (-24809691) 64=(-63355481):=by decide +kernel
private theorem tail5184:horner (fastNumer 353) 1000000000 997775070 997780081 5184 1876=(-63355481):=append_certificate (j:=5184) (h:=64) (m:=1812) tail5248 step5184
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5120:block (fastNumer 353) 1000000000 997775070 997780081 5120 (-63355481) 64=47042372:=by decide +kernel
private theorem tail5120:horner (fastNumer 353) 1000000000 997775070 997780081 5120 1940=47042372:=append_certificate (j:=5120) (h:=64) (m:=1876) tail5184 step5120
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5056:block (fastNumer 353) 1000000000 997775070 997780081 5056 47042372 64=115409549:=by decide +kernel
private theorem tail5056:horner (fastNumer 353) 1000000000 997775070 997780081 5056 2004=115409549:=append_certificate (j:=5056) (h:=64) (m:=1940) tail5120 step5056
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4992:block (fastNumer 353) 1000000000 997775070 997780081 4992 115409549 64=(-36892169):=by decide +kernel
private theorem tail4992:horner (fastNumer 353) 1000000000 997775070 997780081 4992 2068=(-36892169):=append_certificate (j:=4992) (h:=64) (m:=2004) tail5056 step4992
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4928:block (fastNumer 353) 1000000000 997775070 997780081 4928 (-36892169) 64=25227139:=by decide +kernel
private theorem tail4928:horner (fastNumer 353) 1000000000 997775070 997780081 4928 2132=25227139:=append_certificate (j:=4928) (h:=64) (m:=2068) tail4992 step4928
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4864:block (fastNumer 353) 1000000000 997775070 997780081 4864 25227139 64=172229141:=by decide +kernel
private theorem tail4864:horner (fastNumer 353) 1000000000 997775070 997780081 4864 2196=172229141:=append_certificate (j:=4864) (h:=64) (m:=2132) tail4928 step4864
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4800:block (fastNumer 353) 1000000000 997775070 997780081 4800 172229141 64=217285036:=by decide +kernel
private theorem tail4800:horner (fastNumer 353) 1000000000 997775070 997780081 4800 2260=217285036:=append_certificate (j:=4800) (h:=64) (m:=2196) tail4864 step4800
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4736:block (fastNumer 353) 1000000000 997775070 997780081 4736 217285036 64=106740329:=by decide +kernel
private theorem tail4736:horner (fastNumer 353) 1000000000 997775070 997780081 4736 2324=106740329:=append_certificate (j:=4736) (h:=64) (m:=2260) tail4800 step4736
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4672:block (fastNumer 353) 1000000000 997775070 997780081 4672 106740329 64=146867082:=by decide +kernel
private theorem tail4672:horner (fastNumer 353) 1000000000 997775070 997780081 4672 2388=146867082:=append_certificate (j:=4672) (h:=64) (m:=2324) tail4736 step4672
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4608:block (fastNumer 353) 1000000000 997775070 997780081 4608 146867082 64=169576731:=by decide +kernel
private theorem tail4608:horner (fastNumer 353) 1000000000 997775070 997780081 4608 2452=169576731:=append_certificate (j:=4608) (h:=64) (m:=2388) tail4672 step4608
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4544:block (fastNumer 353) 1000000000 997775070 997780081 4544 169576731 64=57672001:=by decide +kernel
private theorem tail4544:horner (fastNumer 353) 1000000000 997775070 997780081 4544 2516=57672001:=append_certificate (j:=4544) (h:=64) (m:=2452) tail4608 step4544
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4480:block (fastNumer 353) 1000000000 997775070 997780081 4480 57672001 64=14641186:=by decide +kernel
private theorem tail4480:horner (fastNumer 353) 1000000000 997775070 997780081 4480 2580=14641186:=append_certificate (j:=4480) (h:=64) (m:=2516) tail4544 step4480
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4416:block (fastNumer 353) 1000000000 997775070 997780081 4416 14641186 64=(-4201744):=by decide +kernel
private theorem tail4416:horner (fastNumer 353) 1000000000 997775070 997780081 4416 2644=(-4201744):=append_certificate (j:=4416) (h:=64) (m:=2580) tail4480 step4416
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4352:block (fastNumer 353) 1000000000 997775070 997780081 4352 (-4201744) 64=39963809:=by decide +kernel
private theorem tail4352:horner (fastNumer 353) 1000000000 997775070 997780081 4352 2708=39963809:=append_certificate (j:=4352) (h:=64) (m:=2644) tail4416 step4352
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4288:block (fastNumer 353) 1000000000 997775070 997780081 4288 39963809 64=99288873:=by decide +kernel
private theorem tail4288:horner (fastNumer 353) 1000000000 997775070 997780081 4288 2772=99288873:=append_certificate (j:=4288) (h:=64) (m:=2708) tail4352 step4288
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4224:block (fastNumer 353) 1000000000 997775070 997780081 4224 99288873 64=18373009:=by decide +kernel
private theorem tail4224:horner (fastNumer 353) 1000000000 997775070 997780081 4224 2836=18373009:=append_certificate (j:=4224) (h:=64) (m:=2772) tail4288 step4224
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4160:block (fastNumer 353) 1000000000 997775070 997780081 4160 18373009 64=(-80917335):=by decide +kernel
private theorem tail4160:horner (fastNumer 353) 1000000000 997775070 997780081 4160 2900=(-80917335):=append_certificate (j:=4160) (h:=64) (m:=2836) tail4224 step4160
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4096:block (fastNumer 353) 1000000000 997775070 997780081 4096 (-80917335) 64=(-80494385):=by decide +kernel
private theorem tail4096:horner (fastNumer 353) 1000000000 997775070 997780081 4096 2964=(-80494385):=append_certificate (j:=4096) (h:=64) (m:=2900) tail4160 step4096
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4032:block (fastNumer 353) 1000000000 997775070 997780081 4032 (-80494385) 64=(-152701082):=by decide +kernel
private theorem tail4032:horner (fastNumer 353) 1000000000 997775070 997780081 4032 3028=(-152701082):=append_certificate (j:=4032) (h:=64) (m:=2964) tail4096 step4032
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3968:block (fastNumer 353) 1000000000 997775070 997780081 3968 (-152701082) 64=4546890:=by decide +kernel
private theorem tail3968:horner (fastNumer 353) 1000000000 997775070 997780081 3968 3092=4546890:=append_certificate (j:=3968) (h:=64) (m:=3028) tail4032 step3968
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3904:block (fastNumer 353) 1000000000 997775070 997780081 3904 4546890 64=11730346:=by decide +kernel
private theorem tail3904:horner (fastNumer 353) 1000000000 997775070 997780081 3904 3156=11730346:=append_certificate (j:=3904) (h:=64) (m:=3092) tail3968 step3904
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3840:block (fastNumer 353) 1000000000 997775070 997780081 3840 11730346 64=82934380:=by decide +kernel
private theorem tail3840:horner (fastNumer 353) 1000000000 997775070 997780081 3840 3220=82934380:=append_certificate (j:=3840) (h:=64) (m:=3156) tail3904 step3840
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3776:block (fastNumer 353) 1000000000 997775070 997780081 3776 82934380 64=200256247:=by decide +kernel
private theorem tail3776:horner (fastNumer 353) 1000000000 997775070 997780081 3776 3284=200256247:=append_certificate (j:=3776) (h:=64) (m:=3220) tail3840 step3776
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3712:block (fastNumer 353) 1000000000 997775070 997780081 3712 200256247 64=104758549:=by decide +kernel
private theorem tail3712:horner (fastNumer 353) 1000000000 997775070 997780081 3712 3348=104758549:=append_certificate (j:=3712) (h:=64) (m:=3284) tail3776 step3712
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3648:block (fastNumer 353) 1000000000 997775070 997780081 3648 104758549 64=(-30325328):=by decide +kernel
private theorem tail3648:horner (fastNumer 353) 1000000000 997775070 997780081 3648 3412=(-30325328):=append_certificate (j:=3648) (h:=64) (m:=3348) tail3712 step3648
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3584:block (fastNumer 353) 1000000000 997775070 997780081 3584 (-30325328) 64=(-5415159):=by decide +kernel
private theorem tail3584:horner (fastNumer 353) 1000000000 997775070 997780081 3584 3476=(-5415159):=append_certificate (j:=3584) (h:=64) (m:=3412) tail3648 step3584
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3520:block (fastNumer 353) 1000000000 997775070 997780081 3520 (-5415159) 64=21231939:=by decide +kernel
private theorem tail3520:horner (fastNumer 353) 1000000000 997775070 997780081 3520 3540=21231939:=append_certificate (j:=3520) (h:=64) (m:=3476) tail3584 step3520
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3456:block (fastNumer 353) 1000000000 997775070 997780081 3456 21231939 64=47457390:=by decide +kernel
private theorem tail3456:horner (fastNumer 353) 1000000000 997775070 997780081 3456 3604=47457390:=append_certificate (j:=3456) (h:=64) (m:=3540) tail3520 step3456
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3392:block (fastNumer 353) 1000000000 997775070 997780081 3392 47457390 64=(-228160680):=by decide +kernel
private theorem tail3392:horner (fastNumer 353) 1000000000 997775070 997780081 3392 3668=(-228160680):=append_certificate (j:=3392) (h:=64) (m:=3604) tail3456 step3392
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3328:block (fastNumer 353) 1000000000 997775070 997780081 3328 (-228160680) 64=(-273506382):=by decide +kernel
private theorem tail3328:horner (fastNumer 353) 1000000000 997775070 997780081 3328 3732=(-273506382):=append_certificate (j:=3328) (h:=64) (m:=3668) tail3392 step3328
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3264:block (fastNumer 353) 1000000000 997775070 997780081 3264 (-273506382) 64=(-171541524):=by decide +kernel
private theorem tail3264:horner (fastNumer 353) 1000000000 997775070 997780081 3264 3796=(-171541524):=append_certificate (j:=3264) (h:=64) (m:=3732) tail3328 step3264
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3200:block (fastNumer 353) 1000000000 997775070 997780081 3200 (-171541524) 64=(-4210672):=by decide +kernel
private theorem tail3200:horner (fastNumer 353) 1000000000 997775070 997780081 3200 3860=(-4210672):=append_certificate (j:=3200) (h:=64) (m:=3796) tail3264 step3200
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3136:block (fastNumer 353) 1000000000 997775070 997780081 3136 (-4210672) 64=(-20755659):=by decide +kernel
private theorem tail3136:horner (fastNumer 353) 1000000000 997775070 997780081 3136 3924=(-20755659):=append_certificate (j:=3136) (h:=64) (m:=3860) tail3200 step3136
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3072:block (fastNumer 353) 1000000000 997775070 997780081 3072 (-20755659) 64=(-34374722):=by decide +kernel
private theorem tail3072:horner (fastNumer 353) 1000000000 997775070 997780081 3072 3988=(-34374722):=append_certificate (j:=3072) (h:=64) (m:=3924) tail3136 step3072
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3008:block (fastNumer 353) 1000000000 997775070 997780081 3008 (-34374722) 64=(-88087280):=by decide +kernel
private theorem tail3008:horner (fastNumer 353) 1000000000 997775070 997780081 3008 4052=(-88087280):=append_certificate (j:=3008) (h:=64) (m:=3988) tail3072 step3008
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2944:block (fastNumer 353) 1000000000 997775070 997780081 2944 (-88087280) 64=(-197721749):=by decide +kernel
private theorem tail2944:horner (fastNumer 353) 1000000000 997775070 997780081 2944 4116=(-197721749):=append_certificate (j:=2944) (h:=64) (m:=4052) tail3008 step2944
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2880:block (fastNumer 353) 1000000000 997775070 997780081 2880 (-197721749) 64=(-309036949):=by decide +kernel
private theorem tail2880:horner (fastNumer 353) 1000000000 997775070 997780081 2880 4180=(-309036949):=append_certificate (j:=2880) (h:=64) (m:=4116) tail2944 step2880
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2816:block (fastNumer 353) 1000000000 997775070 997780081 2816 (-309036949) 64=(-95214467):=by decide +kernel
private theorem tail2816:horner (fastNumer 353) 1000000000 997775070 997780081 2816 4244=(-95214467):=append_certificate (j:=2816) (h:=64) (m:=4180) tail2880 step2816
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2752:block (fastNumer 353) 1000000000 997775070 997780081 2752 (-95214467) 64=268947158:=by decide +kernel
private theorem tail2752:horner (fastNumer 353) 1000000000 997775070 997780081 2752 4308=268947158:=append_certificate (j:=2752) (h:=64) (m:=4244) tail2816 step2752
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2688:block (fastNumer 353) 1000000000 997775070 997780081 2688 268947158 64=280715683:=by decide +kernel
private theorem tail2688:horner (fastNumer 353) 1000000000 997775070 997780081 2688 4372=280715683:=append_certificate (j:=2688) (h:=64) (m:=4308) tail2752 step2688
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2624:block (fastNumer 353) 1000000000 997775070 997780081 2624 280715683 64=145734158:=by decide +kernel
private theorem tail2624:horner (fastNumer 353) 1000000000 997775070 997780081 2624 4436=145734158:=append_certificate (j:=2624) (h:=64) (m:=4372) tail2688 step2624
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2560:block (fastNumer 353) 1000000000 997775070 997780081 2560 145734158 64=85174438:=by decide +kernel
private theorem tail2560:horner (fastNumer 353) 1000000000 997775070 997780081 2560 4500=85174438:=append_certificate (j:=2560) (h:=64) (m:=4436) tail2624 step2560
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2496:block (fastNumer 353) 1000000000 997775070 997780081 2496 85174438 64=170087452:=by decide +kernel
private theorem tail2496:horner (fastNumer 353) 1000000000 997775070 997780081 2496 4564=170087452:=append_certificate (j:=2496) (h:=64) (m:=4500) tail2560 step2496
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2432:block (fastNumer 353) 1000000000 997775070 997780081 2432 170087452 64=252580035:=by decide +kernel
private theorem tail2432:horner (fastNumer 353) 1000000000 997775070 997780081 2432 4628=252580035:=append_certificate (j:=2432) (h:=64) (m:=4564) tail2496 step2432
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2368:block (fastNumer 353) 1000000000 997775070 997780081 2368 252580035 64=390305306:=by decide +kernel
private theorem tail2368:horner (fastNumer 353) 1000000000 997775070 997780081 2368 4692=390305306:=append_certificate (j:=2368) (h:=64) (m:=4628) tail2432 step2368
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2304:block (fastNumer 353) 1000000000 997775070 997780081 2304 390305306 64=368261393:=by decide +kernel
private theorem tail2304:horner (fastNumer 353) 1000000000 997775070 997780081 2304 4756=368261393:=append_certificate (j:=2304) (h:=64) (m:=4692) tail2368 step2304
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2240:block (fastNumer 353) 1000000000 997775070 997780081 2240 368261393 64=62913306:=by decide +kernel
private theorem tail2240:horner (fastNumer 353) 1000000000 997775070 997780081 2240 4820=62913306:=append_certificate (j:=2240) (h:=64) (m:=4756) tail2304 step2240
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2176:block (fastNumer 353) 1000000000 997775070 997780081 2176 62913306 64=61575342:=by decide +kernel
private theorem tail2176:horner (fastNumer 353) 1000000000 997775070 997780081 2176 4884=61575342:=append_certificate (j:=2176) (h:=64) (m:=4820) tail2240 step2176
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2112:block (fastNumer 353) 1000000000 997775070 997780081 2112 61575342 64=108503484:=by decide +kernel
private theorem tail2112:horner (fastNumer 353) 1000000000 997775070 997780081 2112 4948=108503484:=append_certificate (j:=2112) (h:=64) (m:=4884) tail2176 step2112
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2048:block (fastNumer 353) 1000000000 997775070 997780081 2048 108503484 64=56089529:=by decide +kernel
private theorem tail2048:horner (fastNumer 353) 1000000000 997775070 997780081 2048 5012=56089529:=append_certificate (j:=2048) (h:=64) (m:=4948) tail2112 step2048
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1984:block (fastNumer 353) 1000000000 997775070 997780081 1984 56089529 64=(-61007546):=by decide +kernel
private theorem tail1984:horner (fastNumer 353) 1000000000 997775070 997780081 1984 5076=(-61007546):=append_certificate (j:=1984) (h:=64) (m:=5012) tail2048 step1984
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1920:block (fastNumer 353) 1000000000 997775070 997780081 1920 (-61007546) 64=(-105862032):=by decide +kernel
private theorem tail1920:horner (fastNumer 353) 1000000000 997775070 997780081 1920 5140=(-105862032):=append_certificate (j:=1920) (h:=64) (m:=5076) tail1984 step1920
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1856:block (fastNumer 353) 1000000000 997775070 997780081 1856 (-105862032) 64=(-346865764):=by decide +kernel
private theorem tail1856:horner (fastNumer 353) 1000000000 997775070 997780081 1856 5204=(-346865764):=append_certificate (j:=1856) (h:=64) (m:=5140) tail1920 step1856
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1792:block (fastNumer 353) 1000000000 997775070 997780081 1792 (-346865764) 64=(-309790821):=by decide +kernel
private theorem tail1792:horner (fastNumer 353) 1000000000 997775070 997780081 1792 5268=(-309790821):=append_certificate (j:=1792) (h:=64) (m:=5204) tail1856 step1792
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1728:block (fastNumer 353) 1000000000 997775070 997780081 1728 (-309790821) 64=(-8030106):=by decide +kernel
private theorem tail1728:horner (fastNumer 353) 1000000000 997775070 997780081 1728 5332=(-8030106):=append_certificate (j:=1728) (h:=64) (m:=5268) tail1792 step1728
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1664:block (fastNumer 353) 1000000000 997775070 997780081 1664 (-8030106) 64=260204939:=by decide +kernel
private theorem tail1664:horner (fastNumer 353) 1000000000 997775070 997780081 1664 5396=260204939:=append_certificate (j:=1664) (h:=64) (m:=5332) tail1728 step1664
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1600:block (fastNumer 353) 1000000000 997775070 997780081 1600 260204939 64=191750071:=by decide +kernel
private theorem tail1600:horner (fastNumer 353) 1000000000 997775070 997780081 1600 5460=191750071:=append_certificate (j:=1600) (h:=64) (m:=5396) tail1664 step1600
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1536:block (fastNumer 353) 1000000000 997775070 997780081 1536 191750071 64=669211547:=by decide +kernel
private theorem tail1536:horner (fastNumer 353) 1000000000 997775070 997780081 1536 5524=669211547:=append_certificate (j:=1536) (h:=64) (m:=5460) tail1600 step1536
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1472:block (fastNumer 353) 1000000000 997775070 997780081 1472 669211547 64=428715733:=by decide +kernel
private theorem tail1472:horner (fastNumer 353) 1000000000 997775070 997780081 1472 5588=428715733:=append_certificate (j:=1472) (h:=64) (m:=5524) tail1536 step1472
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1408:block (fastNumer 353) 1000000000 997775070 997780081 1408 428715733 64=128129975:=by decide +kernel
private theorem tail1408:horner (fastNumer 353) 1000000000 997775070 997780081 1408 5652=128129975:=append_certificate (j:=1408) (h:=64) (m:=5588) tail1472 step1408
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1344:block (fastNumer 353) 1000000000 997775070 997780081 1344 128129975 64=169130154:=by decide +kernel
private theorem tail1344:horner (fastNumer 353) 1000000000 997775070 997780081 1344 5716=169130154:=append_certificate (j:=1344) (h:=64) (m:=5652) tail1408 step1344
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1280:block (fastNumer 353) 1000000000 997775070 997780081 1280 169130154 64=339664408:=by decide +kernel
private theorem tail1280:horner (fastNumer 353) 1000000000 997775070 997780081 1280 5780=339664408:=append_certificate (j:=1280) (h:=64) (m:=5716) tail1344 step1280
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1216:block (fastNumer 353) 1000000000 997775070 997780081 1216 339664408 64=538433307:=by decide +kernel
private theorem tail1216:horner (fastNumer 353) 1000000000 997775070 997780081 1216 5844=538433307:=append_certificate (j:=1216) (h:=64) (m:=5780) tail1280 step1216
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1152:block (fastNumer 353) 1000000000 997775070 997780081 1152 538433307 64=437403107:=by decide +kernel
private theorem tail1152:horner (fastNumer 353) 1000000000 997775070 997780081 1152 5908=437403107:=append_certificate (j:=1152) (h:=64) (m:=5844) tail1216 step1152
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1088:block (fastNumer 353) 1000000000 997775070 997780081 1088 437403107 64=539004268:=by decide +kernel
private theorem tail1088:horner (fastNumer 353) 1000000000 997775070 997780081 1088 5972=539004268:=append_certificate (j:=1088) (h:=64) (m:=5908) tail1152 step1088
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1024:block (fastNumer 353) 1000000000 997775070 997780081 1024 539004268 64=389843288:=by decide +kernel
private theorem tail1024:horner (fastNumer 353) 1000000000 997775070 997780081 1024 6036=389843288:=append_certificate (j:=1024) (h:=64) (m:=5972) tail1088 step1024
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step960:block (fastNumer 353) 1000000000 997775070 997780081 960 389843288 64=137062107:=by decide +kernel
private theorem tail960:horner (fastNumer 353) 1000000000 997775070 997780081 960 6100=137062107:=append_certificate (j:=960) (h:=64) (m:=6036) tail1024 step960
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step896:block (fastNumer 353) 1000000000 997775070 997780081 896 137062107 64=(-273879113):=by decide +kernel
private theorem tail896:horner (fastNumer 353) 1000000000 997775070 997780081 896 6164=(-273879113):=append_certificate (j:=896) (h:=64) (m:=6100) tail960 step896
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step832:block (fastNumer 353) 1000000000 997775070 997780081 832 (-273879113) 64=(-219806116):=by decide +kernel
private theorem tail832:horner (fastNumer 353) 1000000000 997775070 997780081 832 6228=(-219806116):=append_certificate (j:=832) (h:=64) (m:=6164) tail896 step832
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step768:block (fastNumer 353) 1000000000 997775070 997780081 768 (-219806116) 64=(-155551674):=by decide +kernel
private theorem tail768:horner (fastNumer 353) 1000000000 997775070 997780081 768 6292=(-155551674):=append_certificate (j:=768) (h:=64) (m:=6228) tail832 step768
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step704:block (fastNumer 353) 1000000000 997775070 997780081 704 (-155551674) 64=(-5005535):=by decide +kernel
private theorem tail704:horner (fastNumer 353) 1000000000 997775070 997780081 704 6356=(-5005535):=append_certificate (j:=704) (h:=64) (m:=6292) tail768 step704
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step640:block (fastNumer 353) 1000000000 997775070 997780081 640 (-5005535) 64=242844341:=by decide +kernel
private theorem tail640:horner (fastNumer 353) 1000000000 997775070 997780081 640 6420=242844341:=append_certificate (j:=640) (h:=64) (m:=6356) tail704 step640
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step576:block (fastNumer 353) 1000000000 997775070 997780081 576 242844341 64=245271056:=by decide +kernel
private theorem tail576:horner (fastNumer 353) 1000000000 997775070 997780081 576 6484=245271056:=append_certificate (j:=576) (h:=64) (m:=6420) tail640 step576
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step512:block (fastNumer 353) 1000000000 997775070 997780081 512 245271056 64=477880643:=by decide +kernel
private theorem tail512:horner (fastNumer 353) 1000000000 997775070 997780081 512 6548=477880643:=append_certificate (j:=512) (h:=64) (m:=6484) tail576 step512
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step448:block (fastNumer 353) 1000000000 997775070 997780081 448 477880643 64=230102663:=by decide +kernel
private theorem tail448:horner (fastNumer 353) 1000000000 997775070 997780081 448 6612=230102663:=append_certificate (j:=448) (h:=64) (m:=6548) tail512 step448
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step384:block (fastNumer 353) 1000000000 997775070 997780081 384 230102663 64=1453982:=by decide +kernel
private theorem tail384:horner (fastNumer 353) 1000000000 997775070 997780081 384 6676=1453982:=append_certificate (j:=384) (h:=64) (m:=6612) tail448 step384
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step320:block (fastNumer 353) 1000000000 997775070 997780081 320 1453982 64=321007324:=by decide +kernel
private theorem tail320:horner (fastNumer 353) 1000000000 997775070 997780081 320 6740=321007324:=append_certificate (j:=320) (h:=64) (m:=6676) tail384 step320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step256:block (fastNumer 353) 1000000000 997775070 997780081 256 321007324 64=(-47456235):=by decide +kernel
private theorem tail256:horner (fastNumer 353) 1000000000 997775070 997780081 256 6804=(-47456235):=append_certificate (j:=256) (h:=64) (m:=6740) tail320 step256
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step192:block (fastNumer 353) 1000000000 997775070 997780081 192 (-47456235) 64=830468578:=by decide +kernel
private theorem tail192:horner (fastNumer 353) 1000000000 997775070 997780081 192 6868=830468578:=append_certificate (j:=192) (h:=64) (m:=6804) tail256 step192
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step128:block (fastNumer 353) 1000000000 997775070 997780081 128 830468578 64=803097124:=by decide +kernel
private theorem tail128:horner (fastNumer 353) 1000000000 997775070 997780081 128 6932=803097124:=append_certificate (j:=128) (h:=64) (m:=6868) tail192 step128
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step64:block (fastNumer 353) 1000000000 997775070 997780081 64 803097124 64=(-200892484):=by decide +kernel
private theorem tail64:horner (fastNumer 353) 1000000000 997775070 997780081 64 6996=(-200892484):=append_certificate (j:=64) (h:=64) (m:=6932) tail128 step64
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step0:block (fastNumer 353) 1000000000 997775070 997780081 0 (-200892484) 64=3157326938:=by decide +kernel
private theorem tail0:horner (fastNumer 353) 1000000000 997775070 997780081 0 7060=3157326938:=append_certificate (j:=0) (h:=64) (m:=6996) tail64 step0
theorem positive:0<(radialValue (jacChar 353)).re:=by
  apply certified_positive (k:=88) (S:=1000000000) (lo:=997775070) (hi:=997780081) (by decide) (show Nat.Prime 353 by norm_num).squarefree
  · decide
  · decide
  · norm_num
  · norm_num
  · rw [fastNumer_eq,show 20*353=7060 by decide,tail0];decide
#print axioms positive
end RadialBlock353
end PowerfulEuclid.CoefficientGrowth.GaussianShells
