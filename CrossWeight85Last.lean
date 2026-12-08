import WindowMomentCertificate
import MirrorCase85
import SliceMoment85Part0
import SliceMoment85Part1
import SliceMoment85Part2
import SliceMoment85Part3
open private PrimeFourthUniversal.Cross.Mirror85.cert69 from MirrorCase85
namespace FourthKernel.Moments.CrossFast85Last
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWide PrimeFourthWindows
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
private theorem value0:windowMoment 27 (lastPart 4 69 1307673851 864950318 442723533) 0 110680883=36894559077479:=by
  have eq:=last_slice_eq (j:=4) (off:=0) (len:=110680883) (by decide : 0<69) (by decide : 0+110680883≤442723533) (by decide : 864950318+0+110680883≤975631201) (by decide) (by decide +kernel : Compact.base 69=864950318) PrimeFourthUniversal.Cross.Mirror85.cert69 SliceMoment85Part0.cert
  exact window_from_word (pop:=669707) (value:=36894559077479) eq SliceMoment85Part0.valPop SliceMoment85Part0.weighted
private theorem value1:windowMoment 27 (lastPart 4 69 1307673851 864950318 442723533) 110680883 110680883=537214788469903:=by
  have eq:=last_slice_eq (j:=4) (off:=110680883) (len:=110680883) (by decide : 0<69) (by decide : 110680883+110680883≤442723533) (by decide : 864950318+110680883+110680883≤1086312084) (by decide) (by decide +kernel : Compact.base 69=864950318) PrimeFourthUniversal.Cross.Mirror85.cert69 SliceMoment85Part1.cert
  exact window_from_word (pop:=2790513) (value:=228358345606924) eq SliceMoment85Part1.valPop SliceMoment85Part1.weighted
private theorem value2:windowMoment 27 (lastPart 4 69 1307673851 864950318 442723533) 221361766 110680883=18784827394565805:=by
  have eq:=last_slice_eq (j:=4) (off:=221361766) (len:=110680883) (by decide : 0<69) (by decide : 221361766+110680883≤442723533) (by decide : 864950318+221361766+110680883≤1196992967) (by decide) (by decide +kernel : Compact.base 69=864950318) PrimeFourthUniversal.Cross.Mirror85.cert69 SliceMoment85Part2.cert
  exact window_from_word (pop:=63924206) (value:=4634452264258009) eq SliceMoment85Part2.valPop SliceMoment85Part2.weighted
private theorem value3:windowMoment 27 (lastPart 4 69 1307673851 864950318 442723533) 332042649 110680884=42869235061069480:=by
  have eq:=last_slice_eq (j:=4) (off:=332042649) (len:=110680884) (by decide : 0<69) (by decide : 332042649+110680884≤442723533) (by decide : 864950318+332042649+110680884≤1307673851) (by decide) (by decide +kernel : Compact.base 69=864950318) PrimeFourthUniversal.Cross.Mirror85.cert69 SliceMoment85Part3.cert
  exact window_from_word (pop:=110661081) (value:=6125036584625911) eq SliceMoment85Part3.valPop SliceMoment85Part3.weighted
theorem weighted:weightedPopulation 29 442723533 (lastPart 4 69 1307673851 864950318 442723533)=62228171803182667:=by
  have h2:=combine_window (x:=(lastPart 4 69 1307673851 864950318 442723533)) (off:=221361766) (a:=110680883) (b:=110680884) (k:=28) (e:=27) (g:=27) (by decide) (by decide) (by decide) (by decide) value2 value3
  have h1:=combine_window (x:=(lastPart 4 69 1307673851 864950318 442723533)) (off:=110680883) (a:=110680883) (b:=221361767) (k:=29) (e:=27) (g:=28) (by decide) (by decide) (by decide) (by decide) value1 h2
  have h0:=combine_window (x:=(lastPart 4 69 1307673851 864950318 442723533)) (off:=0) (a:=110680883) (b:=332042650) (k:=29) (e:=27) (g:=29) (by decide) (by decide) (by decide) (by decide) value0 h1
  exact recover_last h0
#print axioms weighted
end FourthKernel.Moments.CrossFast85Last
