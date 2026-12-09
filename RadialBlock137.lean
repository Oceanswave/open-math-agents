import FactoredHornerCheck
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open PowerfulEuclid.HornerBounds PowerfulEuclid.RadialLimits PowerfulEuclid.TwistSymbols
namespace RadialBlock137

private theorem tail2740:horner (fastNumer 137) 1000000000 994267153 994300012 2740 0=0:=rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2688:block (fastNumer 137) 1000000000 994267153 994300012 2688 0 52=(-32384850):=by decide +kernel
private theorem tail2688:horner (fastNumer 137) 1000000000 994267153 994300012 2688 52=(-32384850):=append_certificate (j:=2688) (h:=52) (m:=0) tail2740 step2688
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2624:block (fastNumer 137) 1000000000 994267153 994300012 2624 (-32384850) 64=(-132887007):=by decide +kernel
private theorem tail2624:horner (fastNumer 137) 1000000000 994267153 994300012 2624 116=(-132887007):=append_certificate (j:=2624) (h:=64) (m:=52) tail2688 step2624
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2560:block (fastNumer 137) 1000000000 994267153 994300012 2560 (-132887007) 64=(-112992721):=by decide +kernel
private theorem tail2560:horner (fastNumer 137) 1000000000 994267153 994300012 2560 180=(-112992721):=append_certificate (j:=2560) (h:=64) (m:=116) tail2624 step2560
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2496:block (fastNumer 137) 1000000000 994267153 994300012 2496 (-112992721) 64=(-200151654):=by decide +kernel
private theorem tail2496:horner (fastNumer 137) 1000000000 994267153 994300012 2496 244=(-200151654):=append_certificate (j:=2496) (h:=64) (m:=180) tail2560 step2496
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2432:block (fastNumer 137) 1000000000 994267153 994300012 2432 (-200151654) 64=(-121495975):=by decide +kernel
private theorem tail2432:horner (fastNumer 137) 1000000000 994267153 994300012 2432 308=(-121495975):=append_certificate (j:=2432) (h:=64) (m:=244) tail2496 step2432
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2368:block (fastNumer 137) 1000000000 994267153 994300012 2368 (-121495975) 64=228447871:=by decide +kernel
private theorem tail2368:horner (fastNumer 137) 1000000000 994267153 994300012 2368 372=228447871:=append_certificate (j:=2368) (h:=64) (m:=308) tail2432 step2368
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2304:block (fastNumer 137) 1000000000 994267153 994300012 2304 228447871 64=317591496:=by decide +kernel
private theorem tail2304:horner (fastNumer 137) 1000000000 994267153 994300012 2304 436=317591496:=append_certificate (j:=2304) (h:=64) (m:=372) tail2368 step2304
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2240:block (fastNumer 137) 1000000000 994267153 994300012 2240 317591496 64=319652529:=by decide +kernel
private theorem tail2240:horner (fastNumer 137) 1000000000 994267153 994300012 2240 500=319652529:=append_certificate (j:=2240) (h:=64) (m:=436) tail2304 step2240
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2176:block (fastNumer 137) 1000000000 994267153 994300012 2176 319652529 64=228946926:=by decide +kernel
private theorem tail2176:horner (fastNumer 137) 1000000000 994267153 994300012 2176 564=228946926:=append_certificate (j:=2176) (h:=64) (m:=500) tail2240 step2176
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2112:block (fastNumer 137) 1000000000 994267153 994300012 2112 228946926 64=(-43351190):=by decide +kernel
private theorem tail2112:horner (fastNumer 137) 1000000000 994267153 994300012 2112 628=(-43351190):=append_certificate (j:=2112) (h:=64) (m:=564) tail2176 step2112
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step2048:block (fastNumer 137) 1000000000 994267153 994300012 2048 (-43351190) 64=(-38469305):=by decide +kernel
private theorem tail2048:horner (fastNumer 137) 1000000000 994267153 994300012 2048 692=(-38469305):=append_certificate (j:=2048) (h:=64) (m:=628) tail2112 step2048
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1984:block (fastNumer 137) 1000000000 994267153 994300012 1984 (-38469305) 64=146989466:=by decide +kernel
private theorem tail1984:horner (fastNumer 137) 1000000000 994267153 994300012 1984 756=146989466:=append_certificate (j:=1984) (h:=64) (m:=692) tail2048 step1984
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1920:block (fastNumer 137) 1000000000 994267153 994300012 1920 146989466 64=305419893:=by decide +kernel
private theorem tail1920:horner (fastNumer 137) 1000000000 994267153 994300012 1920 820=305419893:=append_certificate (j:=1920) (h:=64) (m:=756) tail1984 step1920
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1856:block (fastNumer 137) 1000000000 994267153 994300012 1856 305419893 64=249222505:=by decide +kernel
private theorem tail1856:horner (fastNumer 137) 1000000000 994267153 994300012 1856 884=249222505:=append_certificate (j:=1856) (h:=64) (m:=820) tail1920 step1856
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1792:block (fastNumer 137) 1000000000 994267153 994300012 1792 249222505 64=186545301:=by decide +kernel
private theorem tail1792:horner (fastNumer 137) 1000000000 994267153 994300012 1792 948=186545301:=append_certificate (j:=1792) (h:=64) (m:=884) tail1856 step1792
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1728:block (fastNumer 137) 1000000000 994267153 994300012 1728 186545301 64=(-48130567):=by decide +kernel
private theorem tail1728:horner (fastNumer 137) 1000000000 994267153 994300012 1728 1012=(-48130567):=append_certificate (j:=1728) (h:=64) (m:=948) tail1792 step1728
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1664:block (fastNumer 137) 1000000000 994267153 994300012 1664 (-48130567) 64=(-112506430):=by decide +kernel
private theorem tail1664:horner (fastNumer 137) 1000000000 994267153 994300012 1664 1076=(-112506430):=append_certificate (j:=1664) (h:=64) (m:=1012) tail1728 step1664
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1600:block (fastNumer 137) 1000000000 994267153 994300012 1600 (-112506430) 64=(-58562600):=by decide +kernel
private theorem tail1600:horner (fastNumer 137) 1000000000 994267153 994300012 1600 1140=(-58562600):=append_certificate (j:=1600) (h:=64) (m:=1076) tail1664 step1600
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1536:block (fastNumer 137) 1000000000 994267153 994300012 1536 (-58562600) 64=(-376243802):=by decide +kernel
private theorem tail1536:horner (fastNumer 137) 1000000000 994267153 994300012 1536 1204=(-376243802):=append_certificate (j:=1536) (h:=64) (m:=1140) tail1600 step1536
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1472:block (fastNumer 137) 1000000000 994267153 994300012 1472 (-376243802) 64=(-226922316):=by decide +kernel
private theorem tail1472:horner (fastNumer 137) 1000000000 994267153 994300012 1472 1268=(-226922316):=append_certificate (j:=1472) (h:=64) (m:=1204) tail1536 step1472
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1408:block (fastNumer 137) 1000000000 994267153 994300012 1408 (-226922316) 64=(-52796467):=by decide +kernel
private theorem tail1408:horner (fastNumer 137) 1000000000 994267153 994300012 1408 1332=(-52796467):=append_certificate (j:=1408) (h:=64) (m:=1268) tail1472 step1408
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1344:block (fastNumer 137) 1000000000 994267153 994300012 1344 (-52796467) 64=(-168006216):=by decide +kernel
private theorem tail1344:horner (fastNumer 137) 1000000000 994267153 994300012 1344 1396=(-168006216):=append_certificate (j:=1344) (h:=64) (m:=1332) tail1408 step1344
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1280:block (fastNumer 137) 1000000000 994267153 994300012 1280 (-168006216) 64=(-267912504):=by decide +kernel
private theorem tail1280:horner (fastNumer 137) 1000000000 994267153 994300012 1280 1460=(-267912504):=append_certificate (j:=1280) (h:=64) (m:=1396) tail1344 step1280
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1216:block (fastNumer 137) 1000000000 994267153 994300012 1216 (-267912504) 64=(-569523329):=by decide +kernel
private theorem tail1216:horner (fastNumer 137) 1000000000 994267153 994300012 1216 1524=(-569523329):=append_certificate (j:=1216) (h:=64) (m:=1460) tail1280 step1216
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1152:block (fastNumer 137) 1000000000 994267153 994300012 1152 (-569523329) 64=(-387271366):=by decide +kernel
private theorem tail1152:horner (fastNumer 137) 1000000000 994267153 994300012 1152 1588=(-387271366):=append_certificate (j:=1152) (h:=64) (m:=1524) tail1216 step1152
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1088:block (fastNumer 137) 1000000000 994267153 994300012 1088 (-387271366) 64=(-460168361):=by decide +kernel
private theorem tail1088:horner (fastNumer 137) 1000000000 994267153 994300012 1088 1652=(-460168361):=append_certificate (j:=1088) (h:=64) (m:=1588) tail1152 step1088
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1024:block (fastNumer 137) 1000000000 994267153 994300012 1024 (-460168361) 64=(-175822681):=by decide +kernel
private theorem tail1024:horner (fastNumer 137) 1000000000 994267153 994300012 1024 1716=(-175822681):=append_certificate (j:=1024) (h:=64) (m:=1652) tail1088 step1024
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step960:block (fastNumer 137) 1000000000 994267153 994300012 960 (-175822681) 64=(-327105294):=by decide +kernel
private theorem tail960:horner (fastNumer 137) 1000000000 994267153 994300012 960 1780=(-327105294):=append_certificate (j:=960) (h:=64) (m:=1716) tail1024 step960
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step896:block (fastNumer 137) 1000000000 994267153 994300012 896 (-327105294) 64=(-404257940):=by decide +kernel
private theorem tail896:horner (fastNumer 137) 1000000000 994267153 994300012 896 1844=(-404257940):=append_certificate (j:=896) (h:=64) (m:=1780) tail960 step896
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step832:block (fastNumer 137) 1000000000 994267153 994300012 832 (-404257940) 64=(-294382966):=by decide +kernel
private theorem tail832:horner (fastNumer 137) 1000000000 994267153 994300012 832 1908=(-294382966):=append_certificate (j:=832) (h:=64) (m:=1844) tail896 step832
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step768:block (fastNumer 137) 1000000000 994267153 994300012 768 (-294382966) 64=(-224802554):=by decide +kernel
private theorem tail768:horner (fastNumer 137) 1000000000 994267153 994300012 768 1972=(-224802554):=append_certificate (j:=768) (h:=64) (m:=1908) tail832 step768
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step704:block (fastNumer 137) 1000000000 994267153 994300012 704 (-224802554) 64=(-62894364):=by decide +kernel
private theorem tail704:horner (fastNumer 137) 1000000000 994267153 994300012 704 2036=(-62894364):=append_certificate (j:=704) (h:=64) (m:=1972) tail768 step704
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step640:block (fastNumer 137) 1000000000 994267153 994300012 640 (-62894364) 64=381624697:=by decide +kernel
private theorem tail640:horner (fastNumer 137) 1000000000 994267153 994300012 640 2100=381624697:=append_certificate (j:=640) (h:=64) (m:=2036) tail704 step640
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step576:block (fastNumer 137) 1000000000 994267153 994300012 576 381624697 64=410559711:=by decide +kernel
private theorem tail576:horner (fastNumer 137) 1000000000 994267153 994300012 576 2164=410559711:=append_certificate (j:=576) (h:=64) (m:=2100) tail640 step576
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step512:block (fastNumer 137) 1000000000 994267153 994300012 512 410559711 64=(-78888527):=by decide +kernel
private theorem tail512:horner (fastNumer 137) 1000000000 994267153 994300012 512 2228=(-78888527):=append_certificate (j:=512) (h:=64) (m:=2164) tail576 step512
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step448:block (fastNumer 137) 1000000000 994267153 994300012 448 (-78888527) 64=(-478548420):=by decide +kernel
private theorem tail448:horner (fastNumer 137) 1000000000 994267153 994300012 448 2292=(-478548420):=append_certificate (j:=448) (h:=64) (m:=2228) tail512 step448
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step384:block (fastNumer 137) 1000000000 994267153 994300012 384 (-478548420) 64=(-94335703):=by decide +kernel
private theorem tail384:horner (fastNumer 137) 1000000000 994267153 994300012 384 2356=(-94335703):=append_certificate (j:=384) (h:=64) (m:=2292) tail448 step384
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step320:block (fastNumer 137) 1000000000 994267153 994300012 320 (-94335703) 64=(-440697670):=by decide +kernel
private theorem tail320:horner (fastNumer 137) 1000000000 994267153 994300012 320 2420=(-440697670):=append_certificate (j:=320) (h:=64) (m:=2356) tail384 step320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step256:block (fastNumer 137) 1000000000 994267153 994300012 256 (-440697670) 64=(-268437324):=by decide +kernel
private theorem tail256:horner (fastNumer 137) 1000000000 994267153 994300012 256 2484=(-268437324):=append_certificate (j:=256) (h:=64) (m:=2420) tail320 step256
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step192:block (fastNumer 137) 1000000000 994267153 994300012 192 (-268437324) 64=292239049:=by decide +kernel
private theorem tail192:horner (fastNumer 137) 1000000000 994267153 994300012 192 2548=292239049:=append_certificate (j:=192) (h:=64) (m:=2484) tail256 step192
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step128:block (fastNumer 137) 1000000000 994267153 994300012 128 292239049 64=1350858403:=by decide +kernel
private theorem tail128:horner (fastNumer 137) 1000000000 994267153 994300012 128 2612=1350858403:=append_certificate (j:=128) (h:=64) (m:=2548) tail192 step128
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step64:block (fastNumer 137) 1000000000 994267153 994300012 64 1350858403 64=(-60439292):=by decide +kernel
private theorem tail64:horner (fastNumer 137) 1000000000 994267153 994300012 64 2676=(-60439292):=append_certificate (j:=64) (h:=64) (m:=2612) tail128 step64
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step0:block (fastNumer 137) 1000000000 994267153 994300012 0 (-60439292) 64=1265763531:=by decide +kernel
private theorem tail0:horner (fastNumer 137) 1000000000 994267153 994300012 0 2740=1265763531:=append_certificate (j:=0) (h:=64) (m:=2676) tail64 step0
theorem positive:0<(radialValue (jacChar 137)).re:=by
  apply certified_positive (k:=34) (S:=1000000000) (lo:=994267153) (hi:=994300012) (by decide) (show Nat.Prime 137 by norm_num).squarefree
  · decide
  · decide
  · norm_num
  · norm_num
  · rw [fastNumer_eq,show 20*137=2740 by decide,tail0];decide
#print axioms positive
end RadialBlock137
end PowerfulEuclid.CoefficientGrowth.GaussianShells
