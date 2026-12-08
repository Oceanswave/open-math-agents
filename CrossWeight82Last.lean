import WindowMomentCertificate
import SplitCase82
import SliceMoment82Part0
import SliceMoment82Part1
import SliceMoment82Part2
import SliceMoment82Part3
open private PrimeFourthUniversal.Cross.Split82.cert66 from SplitCase82
namespace FourthKernel.Moments.CrossFast82Last
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWide PrimeFourthWindows
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
private theorem value0:windowMoment 28 (lastPart 1 66 1235729681 669228657 566501024) 0 141625256=22777598692686:=by
  have eq:=last_slice_eq (j:=1) (off:=0) (len:=141625256) (by decide : 0<66) (by decide : 0+141625256≤566501024) (by decide : 669228657+0+141625256≤810853913) (by decide) (by decide +kernel : Compact.base 66=669228657) PrimeFourthUniversal.Cross.Split82.cert66 SliceMoment82Part0.cert
  exact window_from_word (pop:=181286) (value:=22777598692686) eq SliceMoment82Part0.valPop SliceMoment82Part0.weighted
private theorem value1:windowMoment 28 (lastPart 1 66 1235729681 669228657 566501024) 141625256 141625256=15130825635309118:=by
  have eq:=last_slice_eq (j:=1) (off:=141625256) (len:=141625256) (by decide : 0<66) (by decide : 141625256+141625256≤566501024) (by decide : 669228657+141625256+141625256≤952479169) (by decide) (by decide +kernel : Compact.base 66=669228657) PrimeFourthUniversal.Cross.Split82.cert66 SliceMoment82Part1.cert
  exact window_from_word (pop:=61384979) (value:=6437162269879494) eq SliceMoment82Part1.valPop SliceMoment82Part1.weighted
private theorem value2:windowMoment 28 (lastPart 1 66 1235729681 669228657 566501024) 283250512 141625256=50143135090813115:=by
  have eq:=last_slice_eq (j:=1) (off:=283250512) (len:=141625256) (by decide : 0<66) (by decide : 283250512+141625256≤566501024) (by decide : 669228657+283250512+141625256≤1094104425) (by decide) (by decide +kernel : Compact.base 66=669228657) PrimeFourthUniversal.Cross.Split82.cert66 SliceMoment82Part2.cert
  exact window_from_word (pop:=141621251) (value:=10028843234982603) eq SliceMoment82Part2.valPop SliceMoment82Part2.weighted
private theorem value3:windowMoment 28 (lastPart 1 66 1235729681 669228657 566501024) 424875768 141625256=70201995908916748:=by
  have eq:=last_slice_eq (j:=1) (off:=424875768) (len:=141625256) (by decide : 0<66) (by decide : 424875768+141625256≤566501024) (by decide : 669228657+424875768+141625256≤1235729681) (by decide) (by decide +kernel : Compact.base 66=669228657) PrimeFourthUniversal.Cross.Split82.cert66 SliceMoment82Part3.cert
  exact window_from_word (pop:=141625256) (value:=10028856497720140) eq SliceMoment82Part3.valPop SliceMoment82Part3.weighted
theorem weighted:weightedPopulation 30 566501024 (lastPart 1 66 1235729681 669228657 566501024)=135498734233731667:=by
  have h2:=combine_window (x:=(lastPart 1 66 1235729681 669228657 566501024)) (off:=283250512) (a:=141625256) (b:=141625256) (k:=29) (e:=28) (g:=28) (by decide) (by decide) (by decide) (by decide) value2 value3
  have h1:=combine_window (x:=(lastPart 1 66 1235729681 669228657 566501024)) (off:=141625256) (a:=141625256) (b:=283250512) (k:=29) (e:=28) (g:=29) (by decide) (by decide) (by decide) (by decide) value1 h2
  have h0:=combine_window (x:=(lastPart 1 66 1235729681 669228657 566501024)) (off:=0) (a:=141625256) (b:=424875768) (k:=30) (e:=28) (g:=29) (by decide) (by decide) (by decide) (by decide) value0 h1
  exact recover_last h0
#print axioms weighted
end FourthKernel.Moments.CrossFast82Last
