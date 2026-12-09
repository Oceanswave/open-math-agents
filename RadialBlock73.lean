import FactoredHornerCheck
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open PowerfulEuclid.HornerBounds PowerfulEuclid.RadialLimits PowerfulEuclid.TwistSymbols
namespace RadialBlock73

private theorem tail1460:horner (fastNumer 73) 1000000000 989241095 989355953 1460 0=0:=rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1408:block (fastNumer 73) 1000000000 989241095 989355953 1408 0 52=40089344:=by decide +kernel
private theorem tail1408:horner (fastNumer 73) 1000000000 989241095 989355953 1408 52=40089344:=append_certificate (j:=1408) (h:=52) (m:=0) tail1460 step1408
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1344:block (fastNumer 73) 1000000000 989241095 989355953 1344 40089344 64=(-95673307):=by decide +kernel
private theorem tail1344:horner (fastNumer 73) 1000000000 989241095 989355953 1344 116=(-95673307):=append_certificate (j:=1344) (h:=64) (m:=52) tail1408 step1344
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1280:block (fastNumer 73) 1000000000 989241095 989355953 1280 (-95673307) 64=(-290158166):=by decide +kernel
private theorem tail1280:horner (fastNumer 73) 1000000000 989241095 989355953 1280 180=(-290158166):=append_certificate (j:=1280) (h:=64) (m:=116) tail1344 step1280
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1216:block (fastNumer 73) 1000000000 989241095 989355953 1216 (-290158166) 64=(-169200409):=by decide +kernel
private theorem tail1216:horner (fastNumer 73) 1000000000 989241095 989355953 1216 244=(-169200409):=append_certificate (j:=1216) (h:=64) (m:=180) tail1280 step1216
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1152:block (fastNumer 73) 1000000000 989241095 989355953 1152 (-169200409) 64=(-179513771):=by decide +kernel
private theorem tail1152:horner (fastNumer 73) 1000000000 989241095 989355953 1152 308=(-179513771):=append_certificate (j:=1152) (h:=64) (m:=244) tail1216 step1152
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1088:block (fastNumer 73) 1000000000 989241095 989355953 1088 (-179513771) 64=50678797:=by decide +kernel
private theorem tail1088:horner (fastNumer 73) 1000000000 989241095 989355953 1088 372=50678797:=append_certificate (j:=1088) (h:=64) (m:=308) tail1152 step1088
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1024:block (fastNumer 73) 1000000000 989241095 989355953 1024 50678797 64=99040334:=by decide +kernel
private theorem tail1024:horner (fastNumer 73) 1000000000 989241095 989355953 1024 436=99040334:=append_certificate (j:=1024) (h:=64) (m:=372) tail1088 step1024
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step960:block (fastNumer 73) 1000000000 989241095 989355953 960 99040334 64=(-94965297):=by decide +kernel
private theorem tail960:horner (fastNumer 73) 1000000000 989241095 989355953 960 500=(-94965297):=append_certificate (j:=960) (h:=64) (m:=436) tail1024 step960
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step896:block (fastNumer 73) 1000000000 989241095 989355953 896 (-94965297) 64=(-47899345):=by decide +kernel
private theorem tail896:horner (fastNumer 73) 1000000000 989241095 989355953 896 564=(-47899345):=append_certificate (j:=896) (h:=64) (m:=500) tail960 step896
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step832:block (fastNumer 73) 1000000000 989241095 989355953 832 (-47899345) 64=(-64554195):=by decide +kernel
private theorem tail832:horner (fastNumer 73) 1000000000 989241095 989355953 832 628=(-64554195):=append_certificate (j:=832) (h:=64) (m:=564) tail896 step832
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step768:block (fastNumer 73) 1000000000 989241095 989355953 768 (-64554195) 64=(-163027522):=by decide +kernel
private theorem tail768:horner (fastNumer 73) 1000000000 989241095 989355953 768 692=(-163027522):=append_certificate (j:=768) (h:=64) (m:=628) tail832 step768
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step704:block (fastNumer 73) 1000000000 989241095 989355953 704 (-163027522) 64=(-31324492):=by decide +kernel
private theorem tail704:horner (fastNumer 73) 1000000000 989241095 989355953 704 756=(-31324492):=append_certificate (j:=704) (h:=64) (m:=692) tail768 step704
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step640:block (fastNumer 73) 1000000000 989241095 989355953 640 (-31324492) 64=405427462:=by decide +kernel
private theorem tail640:horner (fastNumer 73) 1000000000 989241095 989355953 640 820=405427462:=append_certificate (j:=640) (h:=64) (m:=756) tail704 step640
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step576:block (fastNumer 73) 1000000000 989241095 989355953 576 405427462 64=99942027:=by decide +kernel
private theorem tail576:horner (fastNumer 73) 1000000000 989241095 989355953 576 884=99942027:=append_certificate (j:=576) (h:=64) (m:=820) tail640 step576
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step512:block (fastNumer 73) 1000000000 989241095 989355953 512 99942027 64=(-112254748):=by decide +kernel
private theorem tail512:horner (fastNumer 73) 1000000000 989241095 989355953 512 948=(-112254748):=append_certificate (j:=512) (h:=64) (m:=884) tail576 step512
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step448:block (fastNumer 73) 1000000000 989241095 989355953 448 (-112254748) 64=(-86226814):=by decide +kernel
private theorem tail448:horner (fastNumer 73) 1000000000 989241095 989355953 448 1012=(-86226814):=append_certificate (j:=448) (h:=64) (m:=948) tail512 step448
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step384:block (fastNumer 73) 1000000000 989241095 989355953 384 (-86226814) 64=(-70591796):=by decide +kernel
private theorem tail384:horner (fastNumer 73) 1000000000 989241095 989355953 384 1076=(-70591796):=append_certificate (j:=384) (h:=64) (m:=1012) tail448 step384
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step320:block (fastNumer 73) 1000000000 989241095 989355953 320 (-70591796) 64=(-393319625):=by decide +kernel
private theorem tail320:horner (fastNumer 73) 1000000000 989241095 989355953 320 1140=(-393319625):=append_certificate (j:=320) (h:=64) (m:=1076) tail384 step320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step256:block (fastNumer 73) 1000000000 989241095 989355953 256 (-393319625) 64=(-294137821):=by decide +kernel
private theorem tail256:horner (fastNumer 73) 1000000000 989241095 989355953 256 1204=(-294137821):=append_certificate (j:=256) (h:=64) (m:=1140) tail320 step256
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step192:block (fastNumer 73) 1000000000 989241095 989355953 192 (-294137821) 64=(-10283634):=by decide +kernel
private theorem tail192:horner (fastNumer 73) 1000000000 989241095 989355953 192 1268=(-10283634):=append_certificate (j:=192) (h:=64) (m:=1204) tail256 step192
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step128:block (fastNumer 73) 1000000000 989241095 989355953 128 (-10283634) 64=496083336:=by decide +kernel
private theorem tail128:horner (fastNumer 73) 1000000000 989241095 989355953 128 1332=496083336:=append_certificate (j:=128) (h:=64) (m:=1268) tail192 step128
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step64:block (fastNumer 73) 1000000000 989241095 989355953 64 496083336 64=453383596:=by decide +kernel
private theorem tail64:horner (fastNumer 73) 1000000000 989241095 989355953 64 1396=453383596:=append_certificate (j:=64) (h:=64) (m:=1332) tail128 step64
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step0:block (fastNumer 73) 1000000000 989241095 989355953 0 453383596 64=1732269242:=by decide +kernel
private theorem tail0:horner (fastNumer 73) 1000000000 989241095 989355953 0 1460=1732269242:=append_certificate (j:=0) (h:=64) (m:=1396) tail64 step0
theorem positive:0<(radialValue (jacChar 73)).re:=by
  apply certified_positive (k:=18) (S:=1000000000) (lo:=989241095) (hi:=989355953) (by decide) (show Nat.Prime 73 by norm_num).squarefree
  · decide
  · decide
  · norm_num
  · norm_num
  · rw [fastNumer_eq,show 20*73=1460 by decide,tail0];decide
#print axioms positive
end RadialBlock73
end PowerfulEuclid.CoefficientGrowth.GaussianShells
