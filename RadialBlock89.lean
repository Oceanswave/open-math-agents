import FactoredHornerCheck
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open PowerfulEuclid.HornerBounds PowerfulEuclid.RadialLimits PowerfulEuclid.TwistSymbols
namespace RadialBlock89

private theorem tail1780:horner (fastNumer 89) 1000000000 991175280 991252752 1780 0=0:=rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1728:block (fastNumer 89) 1000000000 991175280 991252752 1728 0 52=166412035:=by decide +kernel
private theorem tail1728:horner (fastNumer 89) 1000000000 991175280 991252752 1728 52=166412035:=append_certificate (j:=1728) (h:=52) (m:=0) tail1780 step1728
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1664:block (fastNumer 89) 1000000000 991175280 991252752 1664 166412035 64=52170601:=by decide +kernel
private theorem tail1664:horner (fastNumer 89) 1000000000 991175280 991252752 1664 116=52170601:=append_certificate (j:=1664) (h:=64) (m:=52) tail1728 step1664
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1600:block (fastNumer 89) 1000000000 991175280 991252752 1600 52170601 64=183010571:=by decide +kernel
private theorem tail1600:horner (fastNumer 89) 1000000000 991175280 991252752 1600 180=183010571:=append_certificate (j:=1600) (h:=64) (m:=116) tail1664 step1600
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1536:block (fastNumer 89) 1000000000 991175280 991252752 1536 183010571 64=(-47804800):=by decide +kernel
private theorem tail1536:horner (fastNumer 89) 1000000000 991175280 991252752 1536 244=(-47804800):=append_certificate (j:=1536) (h:=64) (m:=180) tail1600 step1536
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1472:block (fastNumer 89) 1000000000 991175280 991252752 1472 (-47804800) 64=(-239534812):=by decide +kernel
private theorem tail1472:horner (fastNumer 89) 1000000000 991175280 991252752 1472 308=(-239534812):=append_certificate (j:=1472) (h:=64) (m:=244) tail1536 step1472
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1408:block (fastNumer 89) 1000000000 991175280 991252752 1408 (-239534812) 64=(-56926780):=by decide +kernel
private theorem tail1408:horner (fastNumer 89) 1000000000 991175280 991252752 1408 372=(-56926780):=append_certificate (j:=1408) (h:=64) (m:=308) tail1472 step1408
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1344:block (fastNumer 89) 1000000000 991175280 991252752 1344 (-56926780) 64=70953908:=by decide +kernel
private theorem tail1344:horner (fastNumer 89) 1000000000 991175280 991252752 1344 436=70953908:=append_certificate (j:=1344) (h:=64) (m:=372) tail1408 step1344
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1280:block (fastNumer 89) 1000000000 991175280 991252752 1280 70953908 64=234837522:=by decide +kernel
private theorem tail1280:horner (fastNumer 89) 1000000000 991175280 991252752 1280 500=234837522:=append_certificate (j:=1280) (h:=64) (m:=436) tail1344 step1280
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1216:block (fastNumer 89) 1000000000 991175280 991252752 1216 234837522 64=230648898:=by decide +kernel
private theorem tail1216:horner (fastNumer 89) 1000000000 991175280 991252752 1216 564=230648898:=append_certificate (j:=1216) (h:=64) (m:=500) tail1280 step1216
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1152:block (fastNumer 89) 1000000000 991175280 991252752 1152 230648898 64=630238726:=by decide +kernel
private theorem tail1152:horner (fastNumer 89) 1000000000 991175280 991252752 1152 628=630238726:=append_certificate (j:=1152) (h:=64) (m:=564) tail1216 step1152
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1088:block (fastNumer 89) 1000000000 991175280 991252752 1088 630238726 64=631865408:=by decide +kernel
private theorem tail1088:horner (fastNumer 89) 1000000000 991175280 991252752 1088 692=631865408:=append_certificate (j:=1088) (h:=64) (m:=628) tail1152 step1088
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step1024:block (fastNumer 89) 1000000000 991175280 991252752 1024 631865408 64=559018109:=by decide +kernel
private theorem tail1024:horner (fastNumer 89) 1000000000 991175280 991252752 1024 756=559018109:=append_certificate (j:=1024) (h:=64) (m:=692) tail1088 step1024
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step960:block (fastNumer 89) 1000000000 991175280 991252752 960 559018109 64=40569991:=by decide +kernel
private theorem tail960:horner (fastNumer 89) 1000000000 991175280 991252752 960 820=40569991:=append_certificate (j:=960) (h:=64) (m:=756) tail1024 step960
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step896:block (fastNumer 89) 1000000000 991175280 991252752 896 40569991 64=(-389149483):=by decide +kernel
private theorem tail896:horner (fastNumer 89) 1000000000 991175280 991252752 896 884=(-389149483):=append_certificate (j:=896) (h:=64) (m:=820) tail960 step896
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step832:block (fastNumer 89) 1000000000 991175280 991252752 832 (-389149483) 64=(-32540299):=by decide +kernel
private theorem tail832:horner (fastNumer 89) 1000000000 991175280 991252752 832 948=(-32540299):=append_certificate (j:=832) (h:=64) (m:=884) tail896 step832
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step768:block (fastNumer 89) 1000000000 991175280 991252752 768 (-32540299) 64=(-65059686):=by decide +kernel
private theorem tail768:horner (fastNumer 89) 1000000000 991175280 991252752 768 1012=(-65059686):=append_certificate (j:=768) (h:=64) (m:=948) tail832 step768
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step704:block (fastNumer 89) 1000000000 991175280 991252752 704 (-65059686) 64=(-103416223):=by decide +kernel
private theorem tail704:horner (fastNumer 89) 1000000000 991175280 991252752 704 1076=(-103416223):=append_certificate (j:=704) (h:=64) (m:=1012) tail768 step704
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step640:block (fastNumer 89) 1000000000 991175280 991252752 640 (-103416223) 64=(-250609825):=by decide +kernel
private theorem tail640:horner (fastNumer 89) 1000000000 991175280 991252752 640 1140=(-250609825):=append_certificate (j:=640) (h:=64) (m:=1076) tail704 step640
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step576:block (fastNumer 89) 1000000000 991175280 991252752 576 (-250609825) 64=(-118063208):=by decide +kernel
private theorem tail576:horner (fastNumer 89) 1000000000 991175280 991252752 576 1204=(-118063208):=append_certificate (j:=576) (h:=64) (m:=1140) tail640 step576
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step512:block (fastNumer 89) 1000000000 991175280 991252752 512 (-118063208) 64=(-227052963):=by decide +kernel
private theorem tail512:horner (fastNumer 89) 1000000000 991175280 991252752 512 1268=(-227052963):=append_certificate (j:=512) (h:=64) (m:=1204) tail576 step512
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step448:block (fastNumer 89) 1000000000 991175280 991252752 448 (-227052963) 64=(-342998252):=by decide +kernel
private theorem tail448:horner (fastNumer 89) 1000000000 991175280 991252752 448 1332=(-342998252):=append_certificate (j:=448) (h:=64) (m:=1268) tail512 step448
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step384:block (fastNumer 89) 1000000000 991175280 991252752 384 (-342998252) 64=(-81088531):=by decide +kernel
private theorem tail384:horner (fastNumer 89) 1000000000 991175280 991252752 384 1396=(-81088531):=append_certificate (j:=384) (h:=64) (m:=1332) tail448 step384
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step320:block (fastNumer 89) 1000000000 991175280 991252752 320 (-81088531) 64=(-581989649):=by decide +kernel
private theorem tail320:horner (fastNumer 89) 1000000000 991175280 991252752 320 1460=(-581989649):=append_certificate (j:=320) (h:=64) (m:=1396) tail384 step320
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step256:block (fastNumer 89) 1000000000 991175280 991252752 256 (-581989649) 64=(-570296036):=by decide +kernel
private theorem tail256:horner (fastNumer 89) 1000000000 991175280 991252752 256 1524=(-570296036):=append_certificate (j:=256) (h:=64) (m:=1460) tail320 step256
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step192:block (fastNumer 89) 1000000000 991175280 991252752 192 (-570296036) 64=164137653:=by decide +kernel
private theorem tail192:horner (fastNumer 89) 1000000000 991175280 991252752 192 1588=164137653:=append_certificate (j:=192) (h:=64) (m:=1524) tail256 step192
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step128:block (fastNumer 89) 1000000000 991175280 991252752 128 164137653 64=269257274:=by decide +kernel
private theorem tail128:horner (fastNumer 89) 1000000000 991175280 991252752 128 1652=269257274:=append_certificate (j:=128) (h:=64) (m:=1588) tail192 step128
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step64:block (fastNumer 89) 1000000000 991175280 991252752 64 269257274 64=557071250:=by decide +kernel
private theorem tail64:horner (fastNumer 89) 1000000000 991175280 991252752 64 1716=557071250:=append_certificate (j:=64) (h:=64) (m:=1652) tail128 step64
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem step0:block (fastNumer 89) 1000000000 991175280 991252752 0 557071250 64=1569486011:=by decide +kernel
private theorem tail0:horner (fastNumer 89) 1000000000 991175280 991252752 0 1780=1569486011:=append_certificate (j:=0) (h:=64) (m:=1716) tail64 step0
theorem positive:0<(radialValue (jacChar 89)).re:=by
  apply certified_positive (k:=22) (S:=1000000000) (lo:=991175280) (hi:=991252752) (by decide) (show Nat.Prime 89 by norm_num).squarefree
  · decide
  · decide
  · norm_num
  · norm_num
  · rw [fastNumer_eq,show 20*89=1780 by decide,tail0];decide
#print axioms positive
end RadialBlock89
end PowerfulEuclid.CoefficientGrowth.GaussianShells
