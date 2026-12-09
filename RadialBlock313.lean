import FactoredHornerCheck
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open PowerfulEuclid.HornerBounds PowerfulEuclid.RadialLimits PowerfulEuclid.TwistSymbols
namespace RadialBlock313

private theorem tail6260:horner (fastNumer 313) 1000000000 997490734 997497095 6260 0=0:=rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6208:block (fastNumer 313) 1000000000 997490734 997497095 6208 0 52=(-83324134):=by decide +kernel
private theorem tail6208:horner (fastNumer 313) 1000000000 997490734 997497095 6208 52=(-83324134):=append_certificate (j:=6208) (h:=52) (m:=0) tail6260 step6208
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6144:block (fastNumer 313) 1000000000 997490734 997497095 6144 (-83324134) 64=8813177:=by decide +kernel
private theorem tail6144:horner (fastNumer 313) 1000000000 997490734 997497095 6144 116=8813177:=append_certificate (j:=6144) (h:=64) (m:=52) tail6208 step6144
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6080:block (fastNumer 313) 1000000000 997490734 997497095 6080 8813177 64=9191620:=by decide +kernel
private theorem tail6080:horner (fastNumer 313) 1000000000 997490734 997497095 6080 180=9191620:=append_certificate (j:=6080) (h:=64) (m:=116) tail6144 step6080
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step6016:block (fastNumer 313) 1000000000 997490734 997497095 6016 9191620 64=(-82932224):=by decide +kernel
private theorem tail6016:horner (fastNumer 313) 1000000000 997490734 997497095 6016 244=(-82932224):=append_certificate (j:=6016) (h:=64) (m:=180) tail6080 step6016
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5952:block (fastNumer 313) 1000000000 997490734 997497095 5952 (-82932224) 64=(-57979199):=by decide +kernel
private theorem tail5952:horner (fastNumer 313) 1000000000 997490734 997497095 5952 308=(-57979199):=append_certificate (j:=5952) (h:=64) (m:=244) tail6016 step5952
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5888:block (fastNumer 313) 1000000000 997490734 997497095 5888 (-57979199) 64=(-144415780):=by decide +kernel
private theorem tail5888:horner (fastNumer 313) 1000000000 997490734 997497095 5888 372=(-144415780):=append_certificate (j:=5888) (h:=64) (m:=308) tail5952 step5888
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5824:block (fastNumer 313) 1000000000 997490734 997497095 5824 (-144415780) 64=(-190892929):=by decide +kernel
private theorem tail5824:horner (fastNumer 313) 1000000000 997490734 997497095 5824 436=(-190892929):=append_certificate (j:=5824) (h:=64) (m:=372) tail5888 step5824
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5760:block (fastNumer 313) 1000000000 997490734 997497095 5760 (-190892929) 64=(-157551069):=by decide +kernel
private theorem tail5760:horner (fastNumer 313) 1000000000 997490734 997497095 5760 500=(-157551069):=append_certificate (j:=5760) (h:=64) (m:=436) tail5824 step5760
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5696:block (fastNumer 313) 1000000000 997490734 997497095 5696 (-157551069) 64=(-204919803):=by decide +kernel
private theorem tail5696:horner (fastNumer 313) 1000000000 997490734 997497095 5696 564=(-204919803):=append_certificate (j:=5696) (h:=64) (m:=500) tail5760 step5696
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5632:block (fastNumer 313) 1000000000 997490734 997497095 5632 (-204919803) 64=(-41598911):=by decide +kernel
private theorem tail5632:horner (fastNumer 313) 1000000000 997490734 997497095 5632 628=(-41598911):=append_certificate (j:=5632) (h:=64) (m:=564) tail5696 step5632
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5568:block (fastNumer 313) 1000000000 997490734 997497095 5568 (-41598911) 64=291647828:=by decide +kernel
private theorem tail5568:horner (fastNumer 313) 1000000000 997490734 997497095 5568 692=291647828:=append_certificate (j:=5568) (h:=64) (m:=628) tail5632 step5568
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5504:block (fastNumer 313) 1000000000 997490734 997497095 5504 291647828 64=274288449:=by decide +kernel
private theorem tail5504:horner (fastNumer 313) 1000000000 997490734 997497095 5504 756=274288449:=append_certificate (j:=5504) (h:=64) (m:=692) tail5568 step5504
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5440:block (fastNumer 313) 1000000000 997490734 997497095 5440 274288449 64=296494497:=by decide +kernel
private theorem tail5440:horner (fastNumer 313) 1000000000 997490734 997497095 5440 820=296494497:=append_certificate (j:=5440) (h:=64) (m:=756) tail5504 step5440
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5376:block (fastNumer 313) 1000000000 997490734 997497095 5376 296494497 64=341131733:=by decide +kernel
private theorem tail5376:horner (fastNumer 313) 1000000000 997490734 997497095 5376 884=341131733:=append_certificate (j:=5376) (h:=64) (m:=820) tail5440 step5376
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5312:block (fastNumer 313) 1000000000 997490734 997497095 5312 341131733 64=397936662:=by decide +kernel
private theorem tail5312:horner (fastNumer 313) 1000000000 997490734 997497095 5312 948=397936662:=append_certificate (j:=5312) (h:=64) (m:=884) tail5376 step5312
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5248:block (fastNumer 313) 1000000000 997490734 997497095 5248 397936662 64=330561956:=by decide +kernel
private theorem tail5248:horner (fastNumer 313) 1000000000 997490734 997497095 5248 1012=330561956:=append_certificate (j:=5248) (h:=64) (m:=948) tail5312 step5248
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5184:block (fastNumer 313) 1000000000 997490734 997497095 5184 330561956 64=296544871:=by decide +kernel
private theorem tail5184:horner (fastNumer 313) 1000000000 997490734 997497095 5184 1076=296544871:=append_certificate (j:=5184) (h:=64) (m:=1012) tail5248 step5184
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5120:block (fastNumer 313) 1000000000 997490734 997497095 5120 296544871 64=201440623:=by decide +kernel
private theorem tail5120:horner (fastNumer 313) 1000000000 997490734 997497095 5120 1140=201440623:=append_certificate (j:=5120) (h:=64) (m:=1076) tail5184 step5120
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step5056:block (fastNumer 313) 1000000000 997490734 997497095 5056 201440623 64=194702350:=by decide +kernel
private theorem tail5056:horner (fastNumer 313) 1000000000 997490734 997497095 5056 1204=194702350:=append_certificate (j:=5056) (h:=64) (m:=1140) tail5120 step5056
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4992:block (fastNumer 313) 1000000000 997490734 997497095 4992 194702350 64=307823106:=by decide +kernel
private theorem tail4992:horner (fastNumer 313) 1000000000 997490734 997497095 4992 1268=307823106:=append_certificate (j:=4992) (h:=64) (m:=1204) tail5056 step4992
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4928:block (fastNumer 313) 1000000000 997490734 997497095 4928 307823106 64=316405638:=by decide +kernel
private theorem tail4928:horner (fastNumer 313) 1000000000 997490734 997497095 4928 1332=316405638:=append_certificate (j:=4928) (h:=64) (m:=1268) tail4992 step4928
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4864:block (fastNumer 313) 1000000000 997490734 997497095 4864 316405638 64=284039220:=by decide +kernel
private theorem tail4864:horner (fastNumer 313) 1000000000 997490734 997497095 4864 1396=284039220:=append_certificate (j:=4864) (h:=64) (m:=1332) tail4928 step4864
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4800:block (fastNumer 313) 1000000000 997490734 997497095 4800 284039220 64=247213134:=by decide +kernel
private theorem tail4800:horner (fastNumer 313) 1000000000 997490734 997497095 4800 1460=247213134:=append_certificate (j:=4800) (h:=64) (m:=1396) tail4864 step4800
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4736:block (fastNumer 313) 1000000000 997490734 997497095 4736 247213134 64=214549307:=by decide +kernel
private theorem tail4736:horner (fastNumer 313) 1000000000 997490734 997497095 4736 1524=214549307:=append_certificate (j:=4736) (h:=64) (m:=1460) tail4800 step4736
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4672:block (fastNumer 313) 1000000000 997490734 997497095 4672 214549307 64=181404287:=by decide +kernel
private theorem tail4672:horner (fastNumer 313) 1000000000 997490734 997497095 4672 1588=181404287:=append_certificate (j:=4672) (h:=64) (m:=1524) tail4736 step4672
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4608:block (fastNumer 313) 1000000000 997490734 997497095 4608 181404287 64=33252847:=by decide +kernel
private theorem tail4608:horner (fastNumer 313) 1000000000 997490734 997497095 4608 1652=33252847:=append_certificate (j:=4608) (h:=64) (m:=1588) tail4672 step4608
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4544:block (fastNumer 313) 1000000000 997490734 997497095 4544 33252847 64=(-24272362):=by decide +kernel
private theorem tail4544:horner (fastNumer 313) 1000000000 997490734 997497095 4544 1716=(-24272362):=append_certificate (j:=4544) (h:=64) (m:=1652) tail4608 step4544
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4480:block (fastNumer 313) 1000000000 997490734 997497095 4480 (-24272362) 64=57869721:=by decide +kernel
private theorem tail4480:horner (fastNumer 313) 1000000000 997490734 997497095 4480 1780=57869721:=append_certificate (j:=4480) (h:=64) (m:=1716) tail4544 step4480
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4416:block (fastNumer 313) 1000000000 997490734 997497095 4416 57869721 64=53462626:=by decide +kernel
private theorem tail4416:horner (fastNumer 313) 1000000000 997490734 997497095 4416 1844=53462626:=append_certificate (j:=4416) (h:=64) (m:=1780) tail4480 step4416
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4352:block (fastNumer 313) 1000000000 997490734 997497095 4352 53462626 64=62728101:=by decide +kernel
private theorem tail4352:horner (fastNumer 313) 1000000000 997490734 997497095 4352 1908=62728101:=append_certificate (j:=4352) (h:=64) (m:=1844) tail4416 step4352
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4288:block (fastNumer 313) 1000000000 997490734 997497095 4288 62728101 64=66217890:=by decide +kernel
private theorem tail4288:horner (fastNumer 313) 1000000000 997490734 997497095 4288 1972=66217890:=append_certificate (j:=4288) (h:=64) (m:=1908) tail4352 step4288
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4224:block (fastNumer 313) 1000000000 997490734 997497095 4224 66217890 64=(-104329294):=by decide +kernel
private theorem tail4224:horner (fastNumer 313) 1000000000 997490734 997497095 4224 2036=(-104329294):=append_certificate (j:=4224) (h:=64) (m:=1972) tail4288 step4224
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4160:block (fastNumer 313) 1000000000 997490734 997497095 4160 (-104329294) 64=(-176289825):=by decide +kernel
private theorem tail4160:horner (fastNumer 313) 1000000000 997490734 997497095 4160 2100=(-176289825):=append_certificate (j:=4160) (h:=64) (m:=2036) tail4224 step4160
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4096:block (fastNumer 313) 1000000000 997490734 997497095 4096 (-176289825) 64=(-134747414):=by decide +kernel
private theorem tail4096:horner (fastNumer 313) 1000000000 997490734 997497095 4096 2164=(-134747414):=append_certificate (j:=4096) (h:=64) (m:=2100) tail4160 step4096
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step4032:block (fastNumer 313) 1000000000 997490734 997497095 4032 (-134747414) 64=(-123894863):=by decide +kernel
private theorem tail4032:horner (fastNumer 313) 1000000000 997490734 997497095 4032 2228=(-123894863):=append_certificate (j:=4032) (h:=64) (m:=2164) tail4096 step4032
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3968:block (fastNumer 313) 1000000000 997490734 997497095 3968 (-123894863) 64=(-455649856):=by decide +kernel
private theorem tail3968:horner (fastNumer 313) 1000000000 997490734 997497095 3968 2292=(-455649856):=append_certificate (j:=3968) (h:=64) (m:=2228) tail4032 step3968
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3904:block (fastNumer 313) 1000000000 997490734 997497095 3904 (-455649856) 64=(-379854372):=by decide +kernel
private theorem tail3904:horner (fastNumer 313) 1000000000 997490734 997497095 3904 2356=(-379854372):=append_certificate (j:=3904) (h:=64) (m:=2292) tail3968 step3904
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3840:block (fastNumer 313) 1000000000 997490734 997497095 3840 (-379854372) 64=(-341975697):=by decide +kernel
private theorem tail3840:horner (fastNumer 313) 1000000000 997490734 997497095 3840 2420=(-341975697):=append_certificate (j:=3840) (h:=64) (m:=2356) tail3904 step3840
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3776:block (fastNumer 313) 1000000000 997490734 997497095 3776 (-341975697) 64=(-347349134):=by decide +kernel
private theorem tail3776:horner (fastNumer 313) 1000000000 997490734 997497095 3776 2484=(-347349134):=append_certificate (j:=3776) (h:=64) (m:=2420) tail3840 step3776
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3712:block (fastNumer 313) 1000000000 997490734 997497095 3712 (-347349134) 64=(-313054815):=by decide +kernel
private theorem tail3712:horner (fastNumer 313) 1000000000 997490734 997497095 3712 2548=(-313054815):=append_certificate (j:=3712) (h:=64) (m:=2484) tail3776 step3712
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3648:block (fastNumer 313) 1000000000 997490734 997497095 3648 (-313054815) 64=(-244683465):=by decide +kernel
private theorem tail3648:horner (fastNumer 313) 1000000000 997490734 997497095 3648 2612=(-244683465):=append_certificate (j:=3648) (h:=64) (m:=2548) tail3712 step3648
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3584:block (fastNumer 313) 1000000000 997490734 997497095 3584 (-244683465) 64=(-186065693):=by decide +kernel
private theorem tail3584:horner (fastNumer 313) 1000000000 997490734 997497095 3584 2676=(-186065693):=append_certificate (j:=3584) (h:=64) (m:=2612) tail3648 step3584
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3520:block (fastNumer 313) 1000000000 997490734 997497095 3520 (-186065693) 64=(-44814401):=by decide +kernel
private theorem tail3520:horner (fastNumer 313) 1000000000 997490734 997497095 3520 2740=(-44814401):=append_certificate (j:=3520) (h:=64) (m:=2676) tail3584 step3520
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3456:block (fastNumer 313) 1000000000 997490734 997497095 3456 (-44814401) 64=(-171468037):=by decide +kernel
private theorem tail3456:horner (fastNumer 313) 1000000000 997490734 997497095 3456 2804=(-171468037):=append_certificate (j:=3456) (h:=64) (m:=2740) tail3520 step3456
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3392:block (fastNumer 313) 1000000000 997490734 997497095 3392 (-171468037) 64=49944288:=by decide +kernel
private theorem tail3392:horner (fastNumer 313) 1000000000 997490734 997497095 3392 2868=49944288:=append_certificate (j:=3392) (h:=64) (m:=2804) tail3456 step3392
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3328:block (fastNumer 313) 1000000000 997490734 997497095 3328 49944288 64=24448936:=by decide +kernel
private theorem tail3328:horner (fastNumer 313) 1000000000 997490734 997497095 3328 2932=24448936:=append_certificate (j:=3328) (h:=64) (m:=2868) tail3392 step3328
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3264:block (fastNumer 313) 1000000000 997490734 997497095 3264 24448936 64=(-186260502):=by decide +kernel
private theorem tail3264:horner (fastNumer 313) 1000000000 997490734 997497095 3264 2996=(-186260502):=append_certificate (j:=3264) (h:=64) (m:=2932) tail3328 step3264
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3200:block (fastNumer 313) 1000000000 997490734 997497095 3200 (-186260502) 64=(-86381518):=by decide +kernel
private theorem tail3200:horner (fastNumer 313) 1000000000 997490734 997497095 3200 3060=(-86381518):=append_certificate (j:=3200) (h:=64) (m:=2996) tail3264 step3200
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3136:block (fastNumer 313) 1000000000 997490734 997497095 3136 (-86381518) 64=(-166208115):=by decide +kernel
private theorem tail3136:horner (fastNumer 313) 1000000000 997490734 997497095 3136 3124=(-166208115):=append_certificate (j:=3136) (h:=64) (m:=3060) tail3200 step3136
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3072:block (fastNumer 313) 1000000000 997490734 997497095 3072 (-166208115) 64=48444053:=by decide +kernel
private theorem tail3072:horner (fastNumer 313) 1000000000 997490734 997497095 3072 3188=48444053:=append_certificate (j:=3072) (h:=64) (m:=3124) tail3136 step3072
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step3008:block (fastNumer 313) 1000000000 997490734 997497095 3008 48444053 64=270262647:=by decide +kernel
private theorem tail3008:horner (fastNumer 313) 1000000000 997490734 997497095 3008 3252=270262647:=append_certificate (j:=3008) (h:=64) (m:=3188) tail3072 step3008
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2944:block (fastNumer 313) 1000000000 997490734 997497095 2944 270262647 64=235633094:=by decide +kernel
private theorem tail2944:horner (fastNumer 313) 1000000000 997490734 997497095 2944 3316=235633094:=append_certificate (j:=2944) (h:=64) (m:=3252) tail3008 step2944
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2880:block (fastNumer 313) 1000000000 997490734 997497095 2880 235633094 64=118997767:=by decide +kernel
private theorem tail2880:horner (fastNumer 313) 1000000000 997490734 997497095 2880 3380=118997767:=append_certificate (j:=2880) (h:=64) (m:=3316) tail2944 step2880
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2816:block (fastNumer 313) 1000000000 997490734 997497095 2816 118997767 64=46173057:=by decide +kernel
private theorem tail2816:horner (fastNumer 313) 1000000000 997490734 997497095 2816 3444=46173057:=append_certificate (j:=2816) (h:=64) (m:=3380) tail2880 step2816
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2752:block (fastNumer 313) 1000000000 997490734 997497095 2752 46173057 64=242519721:=by decide +kernel
private theorem tail2752:horner (fastNumer 313) 1000000000 997490734 997497095 2752 3508=242519721:=append_certificate (j:=2752) (h:=64) (m:=3444) tail2816 step2752
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2688:block (fastNumer 313) 1000000000 997490734 997497095 2688 242519721 64=302465909:=by decide +kernel
private theorem tail2688:horner (fastNumer 313) 1000000000 997490734 997497095 2688 3572=302465909:=append_certificate (j:=2688) (h:=64) (m:=3508) tail2752 step2688
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2624:block (fastNumer 313) 1000000000 997490734 997497095 2624 302465909 64=258571616:=by decide +kernel
private theorem tail2624:horner (fastNumer 313) 1000000000 997490734 997497095 2624 3636=258571616:=append_certificate (j:=2624) (h:=64) (m:=3572) tail2688 step2624
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2560:block (fastNumer 313) 1000000000 997490734 997497095 2560 258571616 64=(-44046023):=by decide +kernel
private theorem tail2560:horner (fastNumer 313) 1000000000 997490734 997497095 2560 3700=(-44046023):=append_certificate (j:=2560) (h:=64) (m:=3636) tail2624 step2560
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2496:block (fastNumer 313) 1000000000 997490734 997497095 2496 (-44046023) 64=(-44194002):=by decide +kernel
private theorem tail2496:horner (fastNumer 313) 1000000000 997490734 997497095 2496 3764=(-44194002):=append_certificate (j:=2496) (h:=64) (m:=3700) tail2560 step2496
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2432:block (fastNumer 313) 1000000000 997490734 997497095 2432 (-44194002) 64=(-217217911):=by decide +kernel
private theorem tail2432:horner (fastNumer 313) 1000000000 997490734 997497095 2432 3828=(-217217911):=append_certificate (j:=2432) (h:=64) (m:=3764) tail2496 step2432
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2368:block (fastNumer 313) 1000000000 997490734 997497095 2368 (-217217911) 64=(-91725861):=by decide +kernel
private theorem tail2368:horner (fastNumer 313) 1000000000 997490734 997497095 2368 3892=(-91725861):=append_certificate (j:=2368) (h:=64) (m:=3828) tail2432 step2368
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2304:block (fastNumer 313) 1000000000 997490734 997497095 2304 (-91725861) 64=(-66668286):=by decide +kernel
private theorem tail2304:horner (fastNumer 313) 1000000000 997490734 997497095 2304 3956=(-66668286):=append_certificate (j:=2304) (h:=64) (m:=3892) tail2368 step2304
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2240:block (fastNumer 313) 1000000000 997490734 997497095 2240 (-66668286) 64=(-136350964):=by decide +kernel
private theorem tail2240:horner (fastNumer 313) 1000000000 997490734 997497095 2240 4020=(-136350964):=append_certificate (j:=2240) (h:=64) (m:=3956) tail2304 step2240
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2176:block (fastNumer 313) 1000000000 997490734 997497095 2176 (-136350964) 64=(-367566184):=by decide +kernel
private theorem tail2176:horner (fastNumer 313) 1000000000 997490734 997497095 2176 4084=(-367566184):=append_certificate (j:=2176) (h:=64) (m:=4020) tail2240 step2176
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2112:block (fastNumer 313) 1000000000 997490734 997497095 2112 (-367566184) 64=(-12644929):=by decide +kernel
private theorem tail2112:horner (fastNumer 313) 1000000000 997490734 997497095 2112 4148=(-12644929):=append_certificate (j:=2112) (h:=64) (m:=4084) tail2176 step2112
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2048:block (fastNumer 313) 1000000000 997490734 997497095 2048 (-12644929) 64=(-188058472):=by decide +kernel
private theorem tail2048:horner (fastNumer 313) 1000000000 997490734 997497095 2048 4212=(-188058472):=append_certificate (j:=2048) (h:=64) (m:=4148) tail2112 step2048
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1984:block (fastNumer 313) 1000000000 997490734 997497095 1984 (-188058472) 64=(-28960211):=by decide +kernel
private theorem tail1984:horner (fastNumer 313) 1000000000 997490734 997497095 1984 4276=(-28960211):=append_certificate (j:=1984) (h:=64) (m:=4212) tail2048 step1984
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1920:block (fastNumer 313) 1000000000 997490734 997497095 1920 (-28960211) 64=(-237424420):=by decide +kernel
private theorem tail1920:horner (fastNumer 313) 1000000000 997490734 997497095 1920 4340=(-237424420):=append_certificate (j:=1920) (h:=64) (m:=4276) tail1984 step1920
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1856:block (fastNumer 313) 1000000000 997490734 997497095 1856 (-237424420) 64=(-11054404):=by decide +kernel
private theorem tail1856:horner (fastNumer 313) 1000000000 997490734 997497095 1856 4404=(-11054404):=append_certificate (j:=1856) (h:=64) (m:=4340) tail1920 step1856
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1792:block (fastNumer 313) 1000000000 997490734 997497095 1792 (-11054404) 64=7551251:=by decide +kernel
private theorem tail1792:horner (fastNumer 313) 1000000000 997490734 997497095 1792 4468=7551251:=append_certificate (j:=1792) (h:=64) (m:=4404) tail1856 step1792
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1728:block (fastNumer 313) 1000000000 997490734 997497095 1728 7551251 64=180740866:=by decide +kernel
private theorem tail1728:horner (fastNumer 313) 1000000000 997490734 997497095 1728 4532=180740866:=append_certificate (j:=1728) (h:=64) (m:=4468) tail1792 step1728
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1664:block (fastNumer 313) 1000000000 997490734 997497095 1664 180740866 64=209731913:=by decide +kernel
private theorem tail1664:horner (fastNumer 313) 1000000000 997490734 997497095 1664 4596=209731913:=append_certificate (j:=1664) (h:=64) (m:=4532) tail1728 step1664
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1600:block (fastNumer 313) 1000000000 997490734 997497095 1600 209731913 64=83529468:=by decide +kernel
private theorem tail1600:horner (fastNumer 313) 1000000000 997490734 997497095 1600 4660=83529468:=append_certificate (j:=1600) (h:=64) (m:=4596) tail1664 step1600
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1536:block (fastNumer 313) 1000000000 997490734 997497095 1536 83529468 64=184236302:=by decide +kernel
private theorem tail1536:horner (fastNumer 313) 1000000000 997490734 997497095 1536 4724=184236302:=append_certificate (j:=1536) (h:=64) (m:=4660) tail1600 step1536
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1472:block (fastNumer 313) 1000000000 997490734 997497095 1472 184236302 64=295099589:=by decide +kernel
private theorem tail1472:horner (fastNumer 313) 1000000000 997490734 997497095 1472 4788=295099589:=append_certificate (j:=1472) (h:=64) (m:=4724) tail1536 step1472
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1408:block (fastNumer 313) 1000000000 997490734 997497095 1408 295099589 64=646073694:=by decide +kernel
private theorem tail1408:horner (fastNumer 313) 1000000000 997490734 997497095 1408 4852=646073694:=append_certificate (j:=1408) (h:=64) (m:=4788) tail1472 step1408
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1344:block (fastNumer 313) 1000000000 997490734 997497095 1344 646073694 64=559428869:=by decide +kernel
private theorem tail1344:horner (fastNumer 313) 1000000000 997490734 997497095 1344 4916=559428869:=append_certificate (j:=1344) (h:=64) (m:=4852) tail1408 step1344
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1280:block (fastNumer 313) 1000000000 997490734 997497095 1280 559428869 64=675534570:=by decide +kernel
private theorem tail1280:horner (fastNumer 313) 1000000000 997490734 997497095 1280 4980=675534570:=append_certificate (j:=1280) (h:=64) (m:=4916) tail1344 step1280
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1216:block (fastNumer 313) 1000000000 997490734 997497095 1216 675534570 64=425040923:=by decide +kernel
private theorem tail1216:horner (fastNumer 313) 1000000000 997490734 997497095 1216 5044=425040923:=append_certificate (j:=1216) (h:=64) (m:=4980) tail1280 step1216
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1152:block (fastNumer 313) 1000000000 997490734 997497095 1152 425040923 64=425241138:=by decide +kernel
private theorem tail1152:horner (fastNumer 313) 1000000000 997490734 997497095 1152 5108=425241138:=append_certificate (j:=1152) (h:=64) (m:=5044) tail1216 step1152
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1088:block (fastNumer 313) 1000000000 997490734 997497095 1088 425241138 64=317805696:=by decide +kernel
private theorem tail1088:horner (fastNumer 313) 1000000000 997490734 997497095 1088 5172=317805696:=append_certificate (j:=1088) (h:=64) (m:=5108) tail1152 step1088
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1024:block (fastNumer 313) 1000000000 997490734 997497095 1024 317805696 64=255584545:=by decide +kernel
private theorem tail1024:horner (fastNumer 313) 1000000000 997490734 997497095 1024 5236=255584545:=append_certificate (j:=1024) (h:=64) (m:=5172) tail1088 step1024
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step960:block (fastNumer 313) 1000000000 997490734 997497095 960 255584545 64=(-45956383):=by decide +kernel
private theorem tail960:horner (fastNumer 313) 1000000000 997490734 997497095 960 5300=(-45956383):=append_certificate (j:=960) (h:=64) (m:=5236) tail1024 step960
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step896:block (fastNumer 313) 1000000000 997490734 997497095 896 (-45956383) 64=(-147136637):=by decide +kernel
private theorem tail896:horner (fastNumer 313) 1000000000 997490734 997497095 896 5364=(-147136637):=append_certificate (j:=896) (h:=64) (m:=5300) tail960 step896
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step832:block (fastNumer 313) 1000000000 997490734 997497095 832 (-147136637) 64=(-297011188):=by decide +kernel
private theorem tail832:horner (fastNumer 313) 1000000000 997490734 997497095 832 5428=(-297011188):=append_certificate (j:=832) (h:=64) (m:=5364) tail896 step832
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step768:block (fastNumer 313) 1000000000 997490734 997497095 768 (-297011188) 64=213618194:=by decide +kernel
private theorem tail768:horner (fastNumer 313) 1000000000 997490734 997497095 768 5492=213618194:=append_certificate (j:=768) (h:=64) (m:=5428) tail832 step768
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step704:block (fastNumer 313) 1000000000 997490734 997497095 704 213618194 64=(-184227183):=by decide +kernel
private theorem tail704:horner (fastNumer 313) 1000000000 997490734 997497095 704 5556=(-184227183):=append_certificate (j:=704) (h:=64) (m:=5492) tail768 step704
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step640:block (fastNumer 313) 1000000000 997490734 997497095 640 (-184227183) 64=(-50639976):=by decide +kernel
private theorem tail640:horner (fastNumer 313) 1000000000 997490734 997497095 640 5620=(-50639976):=append_certificate (j:=640) (h:=64) (m:=5556) tail704 step640
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step576:block (fastNumer 313) 1000000000 997490734 997497095 576 (-50639976) 64=(-145860494):=by decide +kernel
private theorem tail576:horner (fastNumer 313) 1000000000 997490734 997497095 576 5684=(-145860494):=append_certificate (j:=576) (h:=64) (m:=5620) tail640 step576
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step512:block (fastNumer 313) 1000000000 997490734 997497095 512 (-145860494) 64=414706892:=by decide +kernel
private theorem tail512:horner (fastNumer 313) 1000000000 997490734 997497095 512 5748=414706892:=append_certificate (j:=512) (h:=64) (m:=5684) tail576 step512
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step448:block (fastNumer 313) 1000000000 997490734 997497095 448 414706892 64=476472294:=by decide +kernel
private theorem tail448:horner (fastNumer 313) 1000000000 997490734 997497095 448 5812=476472294:=append_certificate (j:=448) (h:=64) (m:=5748) tail512 step448
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step384:block (fastNumer 313) 1000000000 997490734 997497095 384 476472294 64=560710235:=by decide +kernel
private theorem tail384:horner (fastNumer 313) 1000000000 997490734 997497095 384 5876=560710235:=append_certificate (j:=384) (h:=64) (m:=5812) tail448 step384
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step320:block (fastNumer 313) 1000000000 997490734 997497095 320 560710235 64=307055550:=by decide +kernel
private theorem tail320:horner (fastNumer 313) 1000000000 997490734 997497095 320 5940=307055550:=append_certificate (j:=320) (h:=64) (m:=5876) tail384 step320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step256:block (fastNumer 313) 1000000000 997490734 997497095 256 307055550 64=(-107880663):=by decide +kernel
private theorem tail256:horner (fastNumer 313) 1000000000 997490734 997497095 256 6004=(-107880663):=append_certificate (j:=256) (h:=64) (m:=5940) tail320 step256
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step192:block (fastNumer 313) 1000000000 997490734 997497095 192 (-107880663) 64=304561658:=by decide +kernel
private theorem tail192:horner (fastNumer 313) 1000000000 997490734 997497095 192 6068=304561658:=append_certificate (j:=192) (h:=64) (m:=6004) tail256 step192
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step128:block (fastNumer 313) 1000000000 997490734 997497095 128 304561658 64=397930226:=by decide +kernel
private theorem tail128:horner (fastNumer 313) 1000000000 997490734 997497095 128 6132=397930226:=append_certificate (j:=128) (h:=64) (m:=6068) tail192 step128
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step64:block (fastNumer 313) 1000000000 997490734 997497095 64 397930226 64=1420253526:=by decide +kernel
private theorem tail64:horner (fastNumer 313) 1000000000 997490734 997497095 64 6196=1420253526:=append_certificate (j:=64) (h:=64) (m:=6132) tail128 step64
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step0:block (fastNumer 313) 1000000000 997490734 997497095 0 1420253526 64=837785702:=by decide +kernel
private theorem tail0:horner (fastNumer 313) 1000000000 997490734 997497095 0 6260=837785702:=append_certificate (j:=0) (h:=64) (m:=6196) tail64 step0
theorem positive:0<(radialValue (jacChar 313)).re:=by
  apply certified_positive (k:=78) (S:=1000000000) (lo:=997490734) (hi:=997497095) (by decide) (show Nat.Prime 313 by norm_num).squarefree
  · decide
  · decide
  · norm_num
  · norm_num
  · rw [fastNumer_eq,show 20*313=6260 by decide,tail0];decide
#print axioms positive
end RadialBlock313
end PowerfulEuclid.CoefficientGrowth.GaussianShells
