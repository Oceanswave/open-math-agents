import FactoredHornerCheck
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open PowerfulEuclid.HornerBounds PowerfulEuclid.RadialLimits PowerfulEuclid.TwistSymbols
namespace RadialBlock401

private theorem tail8020:horner (fastNumer 401) 1000000000 998041396 998045288 8020 0=0:=rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step8000:block (fastNumer 401) 1000000000 998041396 998045288 8000 0 20=55680243:=by decide +kernel
private theorem tail8000:horner (fastNumer 401) 1000000000 998041396 998045288 8000 20=55680243:=append_certificate (j:=8000) (h:=20) (m:=0) tail8020 step8000
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step7936:block (fastNumer 401) 1000000000 998041396 998045288 7936 55680243 64=67134880:=by decide +kernel
private theorem tail7936:horner (fastNumer 401) 1000000000 998041396 998045288 7936 84=67134880:=append_certificate (j:=7936) (h:=64) (m:=20) tail8000 step7936
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step7872:block (fastNumer 401) 1000000000 998041396 998045288 7872 67134880 64=43311538:=by decide +kernel
private theorem tail7872:horner (fastNumer 401) 1000000000 998041396 998045288 7872 148=43311538:=append_certificate (j:=7872) (h:=64) (m:=84) tail7936 step7872
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step7808:block (fastNumer 401) 1000000000 998041396 998045288 7808 43311538 64=(-50479536):=by decide +kernel
private theorem tail7808:horner (fastNumer 401) 1000000000 998041396 998045288 7808 212=(-50479536):=append_certificate (j:=7808) (h:=64) (m:=148) tail7872 step7808
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step7744:block (fastNumer 401) 1000000000 998041396 998045288 7744 (-50479536) 64=(-186299650):=by decide +kernel
private theorem tail7744:horner (fastNumer 401) 1000000000 998041396 998045288 7744 276=(-186299650):=append_certificate (j:=7744) (h:=64) (m:=212) tail7808 step7744
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step7680:block (fastNumer 401) 1000000000 998041396 998045288 7680 (-186299650) 64=(-45431875):=by decide +kernel
private theorem tail7680:horner (fastNumer 401) 1000000000 998041396 998045288 7680 340=(-45431875):=append_certificate (j:=7680) (h:=64) (m:=276) tail7744 step7680
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step7616:block (fastNumer 401) 1000000000 998041396 998045288 7616 (-45431875) 64=32610510:=by decide +kernel
private theorem tail7616:horner (fastNumer 401) 1000000000 998041396 998045288 7616 404=32610510:=append_certificate (j:=7616) (h:=64) (m:=340) tail7680 step7616
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step7552:block (fastNumer 401) 1000000000 998041396 998045288 7552 32610510 64=(-75673794):=by decide +kernel
private theorem tail7552:horner (fastNumer 401) 1000000000 998041396 998045288 7552 468=(-75673794):=append_certificate (j:=7552) (h:=64) (m:=404) tail7616 step7552
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step7488:block (fastNumer 401) 1000000000 998041396 998045288 7488 (-75673794) 64=(-92096238):=by decide +kernel
private theorem tail7488:horner (fastNumer 401) 1000000000 998041396 998045288 7488 532=(-92096238):=append_certificate (j:=7488) (h:=64) (m:=468) tail7552 step7488
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step7424:block (fastNumer 401) 1000000000 998041396 998045288 7424 (-92096238) 64=(-72581742):=by decide +kernel
private theorem tail7424:horner (fastNumer 401) 1000000000 998041396 998045288 7424 596=(-72581742):=append_certificate (j:=7424) (h:=64) (m:=532) tail7488 step7424
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step7360:block (fastNumer 401) 1000000000 998041396 998045288 7360 (-72581742) 64=56762657:=by decide +kernel
private theorem tail7360:horner (fastNumer 401) 1000000000 998041396 998045288 7360 660=56762657:=append_certificate (j:=7360) (h:=64) (m:=596) tail7424 step7360
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step7296:block (fastNumer 401) 1000000000 998041396 998045288 7296 56762657 64=135307692:=by decide +kernel
private theorem tail7296:horner (fastNumer 401) 1000000000 998041396 998045288 7296 724=135307692:=append_certificate (j:=7296) (h:=64) (m:=660) tail7360 step7296
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step7232:block (fastNumer 401) 1000000000 998041396 998045288 7232 135307692 64=69556826:=by decide +kernel
private theorem tail7232:horner (fastNumer 401) 1000000000 998041396 998045288 7232 788=69556826:=append_certificate (j:=7232) (h:=64) (m:=724) tail7296 step7232
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step7168:block (fastNumer 401) 1000000000 998041396 998045288 7168 69556826 64=63926201:=by decide +kernel
private theorem tail7168:horner (fastNumer 401) 1000000000 998041396 998045288 7168 852=63926201:=append_certificate (j:=7168) (h:=64) (m:=788) tail7232 step7168
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step7104:block (fastNumer 401) 1000000000 998041396 998045288 7104 63926201 64=1007295:=by decide +kernel
private theorem tail7104:horner (fastNumer 401) 1000000000 998041396 998045288 7104 916=1007295:=append_certificate (j:=7104) (h:=64) (m:=852) tail7168 step7104
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step7040:block (fastNumer 401) 1000000000 998041396 998045288 7040 1007295 64=28395294:=by decide +kernel
private theorem tail7040:horner (fastNumer 401) 1000000000 998041396 998045288 7040 980=28395294:=append_certificate (j:=7040) (h:=64) (m:=916) tail7104 step7040
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6976:block (fastNumer 401) 1000000000 998041396 998045288 6976 28395294 64=(-25933644):=by decide +kernel
private theorem tail6976:horner (fastNumer 401) 1000000000 998041396 998045288 6976 1044=(-25933644):=append_certificate (j:=6976) (h:=64) (m:=980) tail7040 step6976
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6912:block (fastNumer 401) 1000000000 998041396 998045288 6912 (-25933644) 64=70401654:=by decide +kernel
private theorem tail6912:horner (fastNumer 401) 1000000000 998041396 998045288 6912 1108=70401654:=append_certificate (j:=6912) (h:=64) (m:=1044) tail6976 step6912
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6848:block (fastNumer 401) 1000000000 998041396 998045288 6848 70401654 64=71090854:=by decide +kernel
private theorem tail6848:horner (fastNumer 401) 1000000000 998041396 998045288 6848 1172=71090854:=append_certificate (j:=6848) (h:=64) (m:=1108) tail6912 step6848
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6784:block (fastNumer 401) 1000000000 998041396 998045288 6784 71090854 64=27086279:=by decide +kernel
private theorem tail6784:horner (fastNumer 401) 1000000000 998041396 998045288 6784 1236=27086279:=append_certificate (j:=6784) (h:=64) (m:=1172) tail6848 step6784
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6720:block (fastNumer 401) 1000000000 998041396 998045288 6720 27086279 64=(-49315069):=by decide +kernel
private theorem tail6720:horner (fastNumer 401) 1000000000 998041396 998045288 6720 1300=(-49315069):=append_certificate (j:=6720) (h:=64) (m:=1236) tail6784 step6720
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6656:block (fastNumer 401) 1000000000 998041396 998045288 6656 (-49315069) 64=(-83106046):=by decide +kernel
private theorem tail6656:horner (fastNumer 401) 1000000000 998041396 998045288 6656 1364=(-83106046):=append_certificate (j:=6656) (h:=64) (m:=1300) tail6720 step6656
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6592:block (fastNumer 401) 1000000000 998041396 998045288 6592 (-83106046) 64=(-79670267):=by decide +kernel
private theorem tail6592:horner (fastNumer 401) 1000000000 998041396 998045288 6592 1428=(-79670267):=append_certificate (j:=6592) (h:=64) (m:=1364) tail6656 step6592
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6528:block (fastNumer 401) 1000000000 998041396 998045288 6528 (-79670267) 64=(-110238980):=by decide +kernel
private theorem tail6528:horner (fastNumer 401) 1000000000 998041396 998045288 6528 1492=(-110238980):=append_certificate (j:=6528) (h:=64) (m:=1428) tail6592 step6528
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6464:block (fastNumer 401) 1000000000 998041396 998045288 6464 (-110238980) 64=(-63728628):=by decide +kernel
private theorem tail6464:horner (fastNumer 401) 1000000000 998041396 998045288 6464 1556=(-63728628):=append_certificate (j:=6464) (h:=64) (m:=1492) tail6528 step6464
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6400:block (fastNumer 401) 1000000000 998041396 998045288 6400 (-63728628) 64=(-152225357):=by decide +kernel
private theorem tail6400:horner (fastNumer 401) 1000000000 998041396 998045288 6400 1620=(-152225357):=append_certificate (j:=6400) (h:=64) (m:=1556) tail6464 step6400
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6336:block (fastNumer 401) 1000000000 998041396 998045288 6336 (-152225357) 64=116999674:=by decide +kernel
private theorem tail6336:horner (fastNumer 401) 1000000000 998041396 998045288 6336 1684=116999674:=append_certificate (j:=6336) (h:=64) (m:=1620) tail6400 step6336
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6272:block (fastNumer 401) 1000000000 998041396 998045288 6272 116999674 64=135039861:=by decide +kernel
private theorem tail6272:horner (fastNumer 401) 1000000000 998041396 998045288 6272 1748=135039861:=append_certificate (j:=6272) (h:=64) (m:=1684) tail6336 step6272
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6208:block (fastNumer 401) 1000000000 998041396 998045288 6208 135039861 64=12933896:=by decide +kernel
private theorem tail6208:horner (fastNumer 401) 1000000000 998041396 998045288 6208 1812=12933896:=append_certificate (j:=6208) (h:=64) (m:=1748) tail6272 step6208
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6144:block (fastNumer 401) 1000000000 998041396 998045288 6144 12933896 64=(-45643367):=by decide +kernel
private theorem tail6144:horner (fastNumer 401) 1000000000 998041396 998045288 6144 1876=(-45643367):=append_certificate (j:=6144) (h:=64) (m:=1812) tail6208 step6144
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6080:block (fastNumer 401) 1000000000 998041396 998045288 6080 (-45643367) 64=(-8930602):=by decide +kernel
private theorem tail6080:horner (fastNumer 401) 1000000000 998041396 998045288 6080 1940=(-8930602):=append_certificate (j:=6080) (h:=64) (m:=1876) tail6144 step6080
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6016:block (fastNumer 401) 1000000000 998041396 998045288 6016 (-8930602) 64=77616348:=by decide +kernel
private theorem tail6016:horner (fastNumer 401) 1000000000 998041396 998045288 6016 2004=77616348:=append_certificate (j:=6016) (h:=64) (m:=1940) tail6080 step6016
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5952:block (fastNumer 401) 1000000000 998041396 998045288 5952 77616348 64=144456627:=by decide +kernel
private theorem tail5952:horner (fastNumer 401) 1000000000 998041396 998045288 5952 2068=144456627:=append_certificate (j:=5952) (h:=64) (m:=2004) tail6016 step5952
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5888:block (fastNumer 401) 1000000000 998041396 998045288 5888 144456627 64=392908872:=by decide +kernel
private theorem tail5888:horner (fastNumer 401) 1000000000 998041396 998045288 5888 2132=392908872:=append_certificate (j:=5888) (h:=64) (m:=2068) tail5952 step5888
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5824:block (fastNumer 401) 1000000000 998041396 998045288 5824 392908872 64=385088581:=by decide +kernel
private theorem tail5824:horner (fastNumer 401) 1000000000 998041396 998045288 5824 2196=385088581:=append_certificate (j:=5824) (h:=64) (m:=2132) tail5888 step5824
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5760:block (fastNumer 401) 1000000000 998041396 998045288 5760 385088581 64=431003534:=by decide +kernel
private theorem tail5760:horner (fastNumer 401) 1000000000 998041396 998045288 5760 2260=431003534:=append_certificate (j:=5760) (h:=64) (m:=2196) tail5824 step5760
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5696:block (fastNumer 401) 1000000000 998041396 998045288 5696 431003534 64=367269448:=by decide +kernel
private theorem tail5696:horner (fastNumer 401) 1000000000 998041396 998045288 5696 2324=367269448:=append_certificate (j:=5696) (h:=64) (m:=2260) tail5760 step5696
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5632:block (fastNumer 401) 1000000000 998041396 998045288 5632 367269448 64=616767398:=by decide +kernel
private theorem tail5632:horner (fastNumer 401) 1000000000 998041396 998045288 5632 2388=616767398:=append_certificate (j:=5632) (h:=64) (m:=2324) tail5696 step5632
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5568:block (fastNumer 401) 1000000000 998041396 998045288 5568 616767398 64=719875213:=by decide +kernel
private theorem tail5568:horner (fastNumer 401) 1000000000 998041396 998045288 5568 2452=719875213:=append_certificate (j:=5568) (h:=64) (m:=2388) tail5632 step5568
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5504:block (fastNumer 401) 1000000000 998041396 998045288 5504 719875213 64=765735206:=by decide +kernel
private theorem tail5504:horner (fastNumer 401) 1000000000 998041396 998045288 5504 2516=765735206:=append_certificate (j:=5504) (h:=64) (m:=2452) tail5568 step5504
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5440:block (fastNumer 401) 1000000000 998041396 998045288 5440 765735206 64=626525668:=by decide +kernel
private theorem tail5440:horner (fastNumer 401) 1000000000 998041396 998045288 5440 2580=626525668:=append_certificate (j:=5440) (h:=64) (m:=2516) tail5504 step5440
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5376:block (fastNumer 401) 1000000000 998041396 998045288 5376 626525668 64=459190556:=by decide +kernel
private theorem tail5376:horner (fastNumer 401) 1000000000 998041396 998045288 5376 2644=459190556:=append_certificate (j:=5376) (h:=64) (m:=2580) tail5440 step5376
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5312:block (fastNumer 401) 1000000000 998041396 998045288 5312 459190556 64=230739149:=by decide +kernel
private theorem tail5312:horner (fastNumer 401) 1000000000 998041396 998045288 5312 2708=230739149:=append_certificate (j:=5312) (h:=64) (m:=2644) tail5376 step5312
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5248:block (fastNumer 401) 1000000000 998041396 998045288 5248 230739149 64=400107033:=by decide +kernel
private theorem tail5248:horner (fastNumer 401) 1000000000 998041396 998045288 5248 2772=400107033:=append_certificate (j:=5248) (h:=64) (m:=2708) tail5312 step5248
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5184:block (fastNumer 401) 1000000000 998041396 998045288 5184 400107033 64=429276100:=by decide +kernel
private theorem tail5184:horner (fastNumer 401) 1000000000 998041396 998045288 5184 2836=429276100:=append_certificate (j:=5184) (h:=64) (m:=2772) tail5248 step5184
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5120:block (fastNumer 401) 1000000000 998041396 998045288 5120 429276100 64=208063599:=by decide +kernel
private theorem tail5120:horner (fastNumer 401) 1000000000 998041396 998045288 5120 2900=208063599:=append_certificate (j:=5120) (h:=64) (m:=2836) tail5184 step5120
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5056:block (fastNumer 401) 1000000000 998041396 998045288 5056 208063599 64=267018594:=by decide +kernel
private theorem tail5056:horner (fastNumer 401) 1000000000 998041396 998045288 5056 2964=267018594:=append_certificate (j:=5056) (h:=64) (m:=2900) tail5120 step5056
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4992:block (fastNumer 401) 1000000000 998041396 998045288 4992 267018594 64=381830462:=by decide +kernel
private theorem tail4992:horner (fastNumer 401) 1000000000 998041396 998045288 4992 3028=381830462:=append_certificate (j:=4992) (h:=64) (m:=2964) tail5056 step4992
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4928:block (fastNumer 401) 1000000000 998041396 998045288 4928 381830462 64=369313465:=by decide +kernel
private theorem tail4928:horner (fastNumer 401) 1000000000 998041396 998045288 4928 3092=369313465:=append_certificate (j:=4928) (h:=64) (m:=3028) tail4992 step4928
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4864:block (fastNumer 401) 1000000000 998041396 998045288 4864 369313465 64=249367255:=by decide +kernel
private theorem tail4864:horner (fastNumer 401) 1000000000 998041396 998045288 4864 3156=249367255:=append_certificate (j:=4864) (h:=64) (m:=3092) tail4928 step4864
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4800:block (fastNumer 401) 1000000000 998041396 998045288 4800 249367255 64=240485090:=by decide +kernel
private theorem tail4800:horner (fastNumer 401) 1000000000 998041396 998045288 4800 3220=240485090:=append_certificate (j:=4800) (h:=64) (m:=3156) tail4864 step4800
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4736:block (fastNumer 401) 1000000000 998041396 998045288 4736 240485090 64=254651418:=by decide +kernel
private theorem tail4736:horner (fastNumer 401) 1000000000 998041396 998045288 4736 3284=254651418:=append_certificate (j:=4736) (h:=64) (m:=3220) tail4800 step4736
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4672:block (fastNumer 401) 1000000000 998041396 998045288 4672 254651418 64=197777446:=by decide +kernel
private theorem tail4672:horner (fastNumer 401) 1000000000 998041396 998045288 4672 3348=197777446:=append_certificate (j:=4672) (h:=64) (m:=3284) tail4736 step4672
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4608:block (fastNumer 401) 1000000000 998041396 998045288 4608 197777446 64=90693238:=by decide +kernel
private theorem tail4608:horner (fastNumer 401) 1000000000 998041396 998045288 4608 3412=90693238:=append_certificate (j:=4608) (h:=64) (m:=3348) tail4672 step4608
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4544:block (fastNumer 401) 1000000000 998041396 998045288 4544 90693238 64=247532280:=by decide +kernel
private theorem tail4544:horner (fastNumer 401) 1000000000 998041396 998045288 4544 3476=247532280:=append_certificate (j:=4544) (h:=64) (m:=3412) tail4608 step4544
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4480:block (fastNumer 401) 1000000000 998041396 998045288 4480 247532280 64=54764180:=by decide +kernel
private theorem tail4480:horner (fastNumer 401) 1000000000 998041396 998045288 4480 3540=54764180:=append_certificate (j:=4480) (h:=64) (m:=3476) tail4544 step4480
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4416:block (fastNumer 401) 1000000000 998041396 998045288 4416 54764180 64=132942368:=by decide +kernel
private theorem tail4416:horner (fastNumer 401) 1000000000 998041396 998045288 4416 3604=132942368:=append_certificate (j:=4416) (h:=64) (m:=3540) tail4480 step4416
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4352:block (fastNumer 401) 1000000000 998041396 998045288 4352 132942368 64=201342735:=by decide +kernel
private theorem tail4352:horner (fastNumer 401) 1000000000 998041396 998045288 4352 3668=201342735:=append_certificate (j:=4352) (h:=64) (m:=3604) tail4416 step4352
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4288:block (fastNumer 401) 1000000000 998041396 998045288 4288 201342735 64=168480700:=by decide +kernel
private theorem tail4288:horner (fastNumer 401) 1000000000 998041396 998045288 4288 3732=168480700:=append_certificate (j:=4288) (h:=64) (m:=3668) tail4352 step4288
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4224:block (fastNumer 401) 1000000000 998041396 998045288 4224 168480700 64=(-29571085):=by decide +kernel
private theorem tail4224:horner (fastNumer 401) 1000000000 998041396 998045288 4224 3796=(-29571085):=append_certificate (j:=4224) (h:=64) (m:=3732) tail4288 step4224
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4160:block (fastNumer 401) 1000000000 998041396 998045288 4160 (-29571085) 64=107721712:=by decide +kernel
private theorem tail4160:horner (fastNumer 401) 1000000000 998041396 998045288 4160 3860=107721712:=append_certificate (j:=4160) (h:=64) (m:=3796) tail4224 step4160
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4096:block (fastNumer 401) 1000000000 998041396 998045288 4096 107721712 64=160077244:=by decide +kernel
private theorem tail4096:horner (fastNumer 401) 1000000000 998041396 998045288 4096 3924=160077244:=append_certificate (j:=4096) (h:=64) (m:=3860) tail4160 step4096
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4032:block (fastNumer 401) 1000000000 998041396 998045288 4032 160077244 64=109844726:=by decide +kernel
private theorem tail4032:horner (fastNumer 401) 1000000000 998041396 998045288 4032 3988=109844726:=append_certificate (j:=4032) (h:=64) (m:=3924) tail4096 step4032
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3968:block (fastNumer 401) 1000000000 998041396 998045288 3968 109844726 64=11741592:=by decide +kernel
private theorem tail3968:horner (fastNumer 401) 1000000000 998041396 998045288 3968 4052=11741592:=append_certificate (j:=3968) (h:=64) (m:=3988) tail4032 step3968
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3904:block (fastNumer 401) 1000000000 998041396 998045288 3904 11741592 64=(-3837373):=by decide +kernel
private theorem tail3904:horner (fastNumer 401) 1000000000 998041396 998045288 3904 4116=(-3837373):=append_certificate (j:=3904) (h:=64) (m:=4052) tail3968 step3904
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3840:block (fastNumer 401) 1000000000 998041396 998045288 3840 (-3837373) 64=23334874:=by decide +kernel
private theorem tail3840:horner (fastNumer 401) 1000000000 998041396 998045288 3840 4180=23334874:=append_certificate (j:=3840) (h:=64) (m:=4116) tail3904 step3840
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3776:block (fastNumer 401) 1000000000 998041396 998045288 3776 23334874 64=(-56636480):=by decide +kernel
private theorem tail3776:horner (fastNumer 401) 1000000000 998041396 998045288 3776 4244=(-56636480):=append_certificate (j:=3776) (h:=64) (m:=4180) tail3840 step3776
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3712:block (fastNumer 401) 1000000000 998041396 998045288 3712 (-56636480) 64=(-128465730):=by decide +kernel
private theorem tail3712:horner (fastNumer 401) 1000000000 998041396 998045288 3712 4308=(-128465730):=append_certificate (j:=3712) (h:=64) (m:=4244) tail3776 step3712
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3648:block (fastNumer 401) 1000000000 998041396 998045288 3648 (-128465730) 64=112470218:=by decide +kernel
private theorem tail3648:horner (fastNumer 401) 1000000000 998041396 998045288 3648 4372=112470218:=append_certificate (j:=3648) (h:=64) (m:=4308) tail3712 step3648
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3584:block (fastNumer 401) 1000000000 998041396 998045288 3584 112470218 64=(-9494288):=by decide +kernel
private theorem tail3584:horner (fastNumer 401) 1000000000 998041396 998045288 3584 4436=(-9494288):=append_certificate (j:=3584) (h:=64) (m:=4372) tail3648 step3584
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3520:block (fastNumer 401) 1000000000 998041396 998045288 3520 (-9494288) 64=(-152255407):=by decide +kernel
private theorem tail3520:horner (fastNumer 401) 1000000000 998041396 998045288 3520 4500=(-152255407):=append_certificate (j:=3520) (h:=64) (m:=4436) tail3584 step3520
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3456:block (fastNumer 401) 1000000000 998041396 998045288 3456 (-152255407) 64=(-93522005):=by decide +kernel
private theorem tail3456:horner (fastNumer 401) 1000000000 998041396 998045288 3456 4564=(-93522005):=append_certificate (j:=3456) (h:=64) (m:=4500) tail3520 step3456
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3392:block (fastNumer 401) 1000000000 998041396 998045288 3392 (-93522005) 64=(-194040605):=by decide +kernel
private theorem tail3392:horner (fastNumer 401) 1000000000 998041396 998045288 3392 4628=(-194040605):=append_certificate (j:=3392) (h:=64) (m:=4564) tail3456 step3392
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3328:block (fastNumer 401) 1000000000 998041396 998045288 3328 (-194040605) 64=(-34662403):=by decide +kernel
private theorem tail3328:horner (fastNumer 401) 1000000000 998041396 998045288 3328 4692=(-34662403):=append_certificate (j:=3328) (h:=64) (m:=4628) tail3392 step3328
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3264:block (fastNumer 401) 1000000000 998041396 998045288 3264 (-34662403) 64=(-103709233):=by decide +kernel
private theorem tail3264:horner (fastNumer 401) 1000000000 998041396 998045288 3264 4756=(-103709233):=append_certificate (j:=3264) (h:=64) (m:=4692) tail3328 step3264
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3200:block (fastNumer 401) 1000000000 998041396 998045288 3200 (-103709233) 64=21379279:=by decide +kernel
private theorem tail3200:horner (fastNumer 401) 1000000000 998041396 998045288 3200 4820=21379279:=append_certificate (j:=3200) (h:=64) (m:=4756) tail3264 step3200
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3136:block (fastNumer 401) 1000000000 998041396 998045288 3136 21379279 64=(-100208164):=by decide +kernel
private theorem tail3136:horner (fastNumer 401) 1000000000 998041396 998045288 3136 4884=(-100208164):=append_certificate (j:=3136) (h:=64) (m:=4820) tail3200 step3136
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3072:block (fastNumer 401) 1000000000 998041396 998045288 3072 (-100208164) 64=(-94778976):=by decide +kernel
private theorem tail3072:horner (fastNumer 401) 1000000000 998041396 998045288 3072 4948=(-94778976):=append_certificate (j:=3072) (h:=64) (m:=4884) tail3136 step3072
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3008:block (fastNumer 401) 1000000000 998041396 998045288 3008 (-94778976) 64=(-48260097):=by decide +kernel
private theorem tail3008:horner (fastNumer 401) 1000000000 998041396 998045288 3008 5012=(-48260097):=append_certificate (j:=3008) (h:=64) (m:=4948) tail3072 step3008
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2944:block (fastNumer 401) 1000000000 998041396 998045288 2944 (-48260097) 64=51623266:=by decide +kernel
private theorem tail2944:horner (fastNumer 401) 1000000000 998041396 998045288 2944 5076=51623266:=append_certificate (j:=2944) (h:=64) (m:=5012) tail3008 step2944
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2880:block (fastNumer 401) 1000000000 998041396 998045288 2880 51623266 64=44493121:=by decide +kernel
private theorem tail2880:horner (fastNumer 401) 1000000000 998041396 998045288 2880 5140=44493121:=append_certificate (j:=2880) (h:=64) (m:=5076) tail2944 step2880
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2816:block (fastNumer 401) 1000000000 998041396 998045288 2816 44493121 64=(-178137301):=by decide +kernel
private theorem tail2816:horner (fastNumer 401) 1000000000 998041396 998045288 2816 5204=(-178137301):=append_certificate (j:=2816) (h:=64) (m:=5140) tail2880 step2816
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2752:block (fastNumer 401) 1000000000 998041396 998045288 2752 (-178137301) 64=(-368157958):=by decide +kernel
private theorem tail2752:horner (fastNumer 401) 1000000000 998041396 998045288 2752 5268=(-368157958):=append_certificate (j:=2752) (h:=64) (m:=5204) tail2816 step2752
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2688:block (fastNumer 401) 1000000000 998041396 998045288 2688 (-368157958) 64=(-416879556):=by decide +kernel
private theorem tail2688:horner (fastNumer 401) 1000000000 998041396 998045288 2688 5332=(-416879556):=append_certificate (j:=2688) (h:=64) (m:=5268) tail2752 step2688
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2624:block (fastNumer 401) 1000000000 998041396 998045288 2624 (-416879556) 64=(-225292010):=by decide +kernel
private theorem tail2624:horner (fastNumer 401) 1000000000 998041396 998045288 2624 5396=(-225292010):=append_certificate (j:=2624) (h:=64) (m:=5332) tail2688 step2624
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2560:block (fastNumer 401) 1000000000 998041396 998045288 2560 (-225292010) 64=(-161871046):=by decide +kernel
private theorem tail2560:horner (fastNumer 401) 1000000000 998041396 998045288 2560 5460=(-161871046):=append_certificate (j:=2560) (h:=64) (m:=5396) tail2624 step2560
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2496:block (fastNumer 401) 1000000000 998041396 998045288 2496 (-161871046) 64=(-34770135):=by decide +kernel
private theorem tail2496:horner (fastNumer 401) 1000000000 998041396 998045288 2496 5524=(-34770135):=append_certificate (j:=2496) (h:=64) (m:=5460) tail2560 step2496
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2432:block (fastNumer 401) 1000000000 998041396 998045288 2432 (-34770135) 64=(-46919088):=by decide +kernel
private theorem tail2432:horner (fastNumer 401) 1000000000 998041396 998045288 2432 5588=(-46919088):=append_certificate (j:=2432) (h:=64) (m:=5524) tail2496 step2432
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2368:block (fastNumer 401) 1000000000 998041396 998045288 2368 (-46919088) 64=(-66466860):=by decide +kernel
private theorem tail2368:horner (fastNumer 401) 1000000000 998041396 998045288 2368 5652=(-66466860):=append_certificate (j:=2368) (h:=64) (m:=5588) tail2432 step2368
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2304:block (fastNumer 401) 1000000000 998041396 998045288 2304 (-66466860) 64=217181266:=by decide +kernel
private theorem tail2304:horner (fastNumer 401) 1000000000 998041396 998045288 2304 5716=217181266:=append_certificate (j:=2304) (h:=64) (m:=5652) tail2368 step2304
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2240:block (fastNumer 401) 1000000000 998041396 998045288 2240 217181266 64=460003703:=by decide +kernel
private theorem tail2240:horner (fastNumer 401) 1000000000 998041396 998045288 2240 5780=460003703:=append_certificate (j:=2240) (h:=64) (m:=5716) tail2304 step2240
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2176:block (fastNumer 401) 1000000000 998041396 998045288 2176 460003703 64=433468834:=by decide +kernel
private theorem tail2176:horner (fastNumer 401) 1000000000 998041396 998045288 2176 5844=433468834:=append_certificate (j:=2176) (h:=64) (m:=5780) tail2240 step2176
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2112:block (fastNumer 401) 1000000000 998041396 998045288 2112 433468834 64=423687547:=by decide +kernel
private theorem tail2112:horner (fastNumer 401) 1000000000 998041396 998045288 2112 5908=423687547:=append_certificate (j:=2112) (h:=64) (m:=5844) tail2176 step2112
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2048:block (fastNumer 401) 1000000000 998041396 998045288 2048 423687547 64=356681250:=by decide +kernel
private theorem tail2048:horner (fastNumer 401) 1000000000 998041396 998045288 2048 5972=356681250:=append_certificate (j:=2048) (h:=64) (m:=5908) tail2112 step2048
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1984:block (fastNumer 401) 1000000000 998041396 998045288 1984 356681250 64=348211689:=by decide +kernel
private theorem tail1984:horner (fastNumer 401) 1000000000 998041396 998045288 1984 6036=348211689:=append_certificate (j:=1984) (h:=64) (m:=5972) tail2048 step1984
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1920:block (fastNumer 401) 1000000000 998041396 998045288 1920 348211689 64=60249768:=by decide +kernel
private theorem tail1920:horner (fastNumer 401) 1000000000 998041396 998045288 1920 6100=60249768:=append_certificate (j:=1920) (h:=64) (m:=6036) tail1984 step1920
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1856:block (fastNumer 401) 1000000000 998041396 998045288 1856 60249768 64=275204615:=by decide +kernel
private theorem tail1856:horner (fastNumer 401) 1000000000 998041396 998045288 1856 6164=275204615:=append_certificate (j:=1856) (h:=64) (m:=6100) tail1920 step1856
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1792:block (fastNumer 401) 1000000000 998041396 998045288 1792 275204615 64=57592491:=by decide +kernel
private theorem tail1792:horner (fastNumer 401) 1000000000 998041396 998045288 1792 6228=57592491:=append_certificate (j:=1792) (h:=64) (m:=6164) tail1856 step1792
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1728:block (fastNumer 401) 1000000000 998041396 998045288 1728 57592491 64=(-319628022):=by decide +kernel
private theorem tail1728:horner (fastNumer 401) 1000000000 998041396 998045288 1728 6292=(-319628022):=append_certificate (j:=1728) (h:=64) (m:=6228) tail1792 step1728
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1664:block (fastNumer 401) 1000000000 998041396 998045288 1664 (-319628022) 64=152158351:=by decide +kernel
private theorem tail1664:horner (fastNumer 401) 1000000000 998041396 998045288 1664 6356=152158351:=append_certificate (j:=1664) (h:=64) (m:=6292) tail1728 step1664
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1600:block (fastNumer 401) 1000000000 998041396 998045288 1600 152158351 64=252293762:=by decide +kernel
private theorem tail1600:horner (fastNumer 401) 1000000000 998041396 998045288 1600 6420=252293762:=append_certificate (j:=1600) (h:=64) (m:=6356) tail1664 step1600
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1536:block (fastNumer 401) 1000000000 998041396 998045288 1536 252293762 64=244644419:=by decide +kernel
private theorem tail1536:horner (fastNumer 401) 1000000000 998041396 998045288 1536 6484=244644419:=append_certificate (j:=1536) (h:=64) (m:=6420) tail1600 step1536
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1472:block (fastNumer 401) 1000000000 998041396 998045288 1472 244644419 64=85795195:=by decide +kernel
private theorem tail1472:horner (fastNumer 401) 1000000000 998041396 998045288 1472 6548=85795195:=append_certificate (j:=1472) (h:=64) (m:=6484) tail1536 step1472
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1408:block (fastNumer 401) 1000000000 998041396 998045288 1408 85795195 64=(-477658215):=by decide +kernel
private theorem tail1408:horner (fastNumer 401) 1000000000 998041396 998045288 1408 6612=(-477658215):=append_certificate (j:=1408) (h:=64) (m:=6548) tail1472 step1408
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1344:block (fastNumer 401) 1000000000 998041396 998045288 1344 (-477658215) 64=(-696403388):=by decide +kernel
private theorem tail1344:horner (fastNumer 401) 1000000000 998041396 998045288 1344 6676=(-696403388):=append_certificate (j:=1344) (h:=64) (m:=6612) tail1408 step1344
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1280:block (fastNumer 401) 1000000000 998041396 998045288 1280 (-696403388) 64=(-720665361):=by decide +kernel
private theorem tail1280:horner (fastNumer 401) 1000000000 998041396 998045288 1280 6740=(-720665361):=append_certificate (j:=1280) (h:=64) (m:=6676) tail1344 step1280
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1216:block (fastNumer 401) 1000000000 998041396 998045288 1216 (-720665361) 64=(-809561682):=by decide +kernel
private theorem tail1216:horner (fastNumer 401) 1000000000 998041396 998045288 1216 6804=(-809561682):=append_certificate (j:=1216) (h:=64) (m:=6740) tail1280 step1216
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1152:block (fastNumer 401) 1000000000 998041396 998045288 1152 (-809561682) 64=(-464789488):=by decide +kernel
private theorem tail1152:horner (fastNumer 401) 1000000000 998041396 998045288 1152 6868=(-464789488):=append_certificate (j:=1152) (h:=64) (m:=6804) tail1216 step1152
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1088:block (fastNumer 401) 1000000000 998041396 998045288 1088 (-464789488) 64=(-164250649):=by decide +kernel
private theorem tail1088:horner (fastNumer 401) 1000000000 998041396 998045288 1088 6932=(-164250649):=append_certificate (j:=1088) (h:=64) (m:=6868) tail1152 step1088
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1024:block (fastNumer 401) 1000000000 998041396 998045288 1024 (-164250649) 64=29980040:=by decide +kernel
private theorem tail1024:horner (fastNumer 401) 1000000000 998041396 998045288 1024 6996=29980040:=append_certificate (j:=1024) (h:=64) (m:=6932) tail1088 step1024
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step960:block (fastNumer 401) 1000000000 998041396 998045288 960 29980040 64=72015601:=by decide +kernel
private theorem tail960:horner (fastNumer 401) 1000000000 998041396 998045288 960 7060=72015601:=append_certificate (j:=960) (h:=64) (m:=6996) tail1024 step960
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step896:block (fastNumer 401) 1000000000 998041396 998045288 896 72015601 64=132318997:=by decide +kernel
private theorem tail896:horner (fastNumer 401) 1000000000 998041396 998045288 896 7124=132318997:=append_certificate (j:=896) (h:=64) (m:=7060) tail960 step896
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step832:block (fastNumer 401) 1000000000 998041396 998045288 832 132318997 64=450313326:=by decide +kernel
private theorem tail832:horner (fastNumer 401) 1000000000 998041396 998045288 832 7188=450313326:=append_certificate (j:=832) (h:=64) (m:=7124) tail896 step832
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step768:block (fastNumer 401) 1000000000 998041396 998045288 768 450313326 64=225133868:=by decide +kernel
private theorem tail768:horner (fastNumer 401) 1000000000 998041396 998045288 768 7252=225133868:=append_certificate (j:=768) (h:=64) (m:=7188) tail832 step768
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step704:block (fastNumer 401) 1000000000 998041396 998045288 704 225133868 64=(-209402047):=by decide +kernel
private theorem tail704:horner (fastNumer 401) 1000000000 998041396 998045288 704 7316=(-209402047):=append_certificate (j:=704) (h:=64) (m:=7252) tail768 step704
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step640:block (fastNumer 401) 1000000000 998041396 998045288 640 (-209402047) 64=41132033:=by decide +kernel
private theorem tail640:horner (fastNumer 401) 1000000000 998041396 998045288 640 7380=41132033:=append_certificate (j:=640) (h:=64) (m:=7316) tail704 step640
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step576:block (fastNumer 401) 1000000000 998041396 998045288 576 41132033 64=(-114987461):=by decide +kernel
private theorem tail576:horner (fastNumer 401) 1000000000 998041396 998045288 576 7444=(-114987461):=append_certificate (j:=576) (h:=64) (m:=7380) tail640 step576
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step512:block (fastNumer 401) 1000000000 998041396 998045288 512 (-114987461) 64=24526164:=by decide +kernel
private theorem tail512:horner (fastNumer 401) 1000000000 998041396 998045288 512 7508=24526164:=append_certificate (j:=512) (h:=64) (m:=7444) tail576 step512
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step448:block (fastNumer 401) 1000000000 998041396 998045288 448 24526164 64=(-49392530):=by decide +kernel
private theorem tail448:horner (fastNumer 401) 1000000000 998041396 998045288 448 7572=(-49392530):=append_certificate (j:=448) (h:=64) (m:=7508) tail512 step448
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step384:block (fastNumer 401) 1000000000 998041396 998045288 384 (-49392530) 64=(-162202534):=by decide +kernel
private theorem tail384:horner (fastNumer 401) 1000000000 998041396 998045288 384 7636=(-162202534):=append_certificate (j:=384) (h:=64) (m:=7572) tail448 step384
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step320:block (fastNumer 401) 1000000000 998041396 998045288 320 (-162202534) 64=(-364010022):=by decide +kernel
private theorem tail320:horner (fastNumer 401) 1000000000 998041396 998045288 320 7700=(-364010022):=append_certificate (j:=320) (h:=64) (m:=7636) tail384 step320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step256:block (fastNumer 401) 1000000000 998041396 998045288 256 (-364010022) 64=(-854194333):=by decide +kernel
private theorem tail256:horner (fastNumer 401) 1000000000 998041396 998045288 256 7764=(-854194333):=append_certificate (j:=256) (h:=64) (m:=7700) tail320 step256
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step192:block (fastNumer 401) 1000000000 998041396 998045288 192 (-854194333) 64=(-1255052763):=by decide +kernel
private theorem tail192:horner (fastNumer 401) 1000000000 998041396 998045288 192 7828=(-1255052763):=append_certificate (j:=192) (h:=64) (m:=7764) tail256 step192
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step128:block (fastNumer 401) 1000000000 998041396 998045288 128 (-1255052763) 64=301258368:=by decide +kernel
private theorem tail128:horner (fastNumer 401) 1000000000 998041396 998045288 128 7892=301258368:=append_certificate (j:=128) (h:=64) (m:=7828) tail192 step128
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step64:block (fastNumer 401) 1000000000 998041396 998045288 64 301258368 64=(-509720162):=by decide +kernel
private theorem tail64:horner (fastNumer 401) 1000000000 998041396 998045288 64 7956=(-509720162):=append_certificate (j:=64) (h:=64) (m:=7892) tail128 step64
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step0:block (fastNumer 401) 1000000000 998041396 998045288 0 (-509720162) 64=2962362176:=by decide +kernel
private theorem tail0:horner (fastNumer 401) 1000000000 998041396 998045288 0 8020=2962362176:=append_certificate (j:=0) (h:=64) (m:=7956) tail64 step0
theorem positive:0<(radialValue (jacChar 401)).re:=by
  apply certified_positive (k:=100) (S:=1000000000) (lo:=998041396) (hi:=998045288) (by decide) (show Nat.Prime 401 by norm_num).squarefree
  · decide
  · decide
  · norm_num
  · norm_num
  · rw [fastNumer_eq,show 20*401=8020 by decide,tail0];decide
#print axioms positive
end RadialBlock401
end PowerfulEuclid.CoefficientGrowth.GaussianShells
