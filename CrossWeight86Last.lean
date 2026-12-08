import WindowMomentCertificate
import ChoppedCase86
import SliceMoment86Part0
import SliceMoment86Part1
import SliceMoment86Part2
import SliceMoment86Part3
open private PrimeFourthUniversal.Cross.Split86.cert70 from ChoppedCase86
namespace FourthKernel.Moments.CrossFast86Last
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWide PrimeFourthWindows
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
private theorem value0:windowMoment 27 (lastPart 5 70 1417710524 940538346 477172178) 0 119293044=916686725215302:=by
  have eq:=last_slice_eq (j:=5) (off:=0) (len:=119293044) (by decide : 0<70) (by decide : 0+119293044≤477172178) (by decide : 940538346+0+119293044≤1059831390) (by decide) (by decide +kernel : Compact.base 70=940538346) PrimeFourthUniversal.Cross.Split86.cert70 SliceMoment86Part0.cert
  exact window_from_word (pop:=15447697) (value:=916686725215302) eq SliceMoment86Part0.valPop SliceMoment86Part0.weighted
private theorem value1:windowMoment 27 (lastPart 5 70 1417710524 940538346 477172178) 119293044 119293045=3200863777821798:=by
  have eq:=last_slice_eq (j:=5) (off:=119293044) (len:=119293045) (by decide : 0<70) (by decide : 119293044+119293045≤477172178) (by decide : 940538346+119293044+119293045≤1179124435) (by decide) (by decide +kernel : Compact.base 70=940538346) PrimeFourthUniversal.Cross.Split86.cert70 SliceMoment86Part1.cert
  exact window_from_word (pop:=17395408) (value:=1125712605879846) eq SliceMoment86Part1.valPop SliceMoment86Part1.weighted
private theorem value2:windowMoment 27 (lastPart 5 70 1417710524 940538346 477172178) 238586089 119293044=24849332275339698:=by
  have eq:=last_slice_eq (j:=5) (off:=238586089) (len:=119293044) (by decide : 0<70) (by decide : 238586089+119293044≤477172178) (by decide : 940538346+238586089+119293044≤1298417479) (by decide) (by decide +kernel : Compact.base 70=940538346) PrimeFourthUniversal.Cross.Split86.cert70 SliceMoment86Part2.cert
  exact window_from_word (pop:=79619000) (value:=5853346455248698) eq SliceMoment86Part2.valPop SliceMoment86Part2.weighted
private theorem value3:windowMoment 27 (lastPart 5 70 1417710524 940538346 477172178) 357879133 119293045=49806411212324881:=by
  have eq:=last_slice_eq (j:=5) (off:=357879133) (len:=119293045) (by decide : 0<70) (by decide : 357879133+119293045≤477172178) (by decide : 940538346+357879133+119293045≤1417710524) (by decide) (by decide +kernel : Compact.base 70=940538346) PrimeFourthUniversal.Cross.Split86.cert70 SliceMoment86Part3.cert
  exact window_from_word (pop:=119288913) (value:=7115398451372452) eq SliceMoment86Part3.valPop SliceMoment86Part3.weighted
theorem weighted:weightedPopulation 29 477172178 (lastPart 5 70 1417710524 940538346 477172178)=78773293990701679:=by
  have h2:=combine_window (x:=(lastPart 5 70 1417710524 940538346 477172178)) (off:=238586089) (a:=119293044) (b:=119293045) (k:=28) (e:=27) (g:=27) (by decide) (by decide) (by decide) (by decide) value2 value3
  have h1:=combine_window (x:=(lastPart 5 70 1417710524 940538346 477172178)) (off:=119293044) (a:=119293045) (b:=238586089) (k:=29) (e:=27) (g:=28) (by decide) (by decide) (by decide) (by decide) value1 h2
  have h0:=combine_window (x:=(lastPart 5 70 1417710524 940538346 477172178)) (off:=0) (a:=119293044) (b:=357879134) (k:=29) (e:=27) (g:=29) (by decide) (by decide) (by decide) (by decide) value0 h1
  exact recover_last h0
#print axioms weighted
end FourthKernel.Moments.CrossFast86Last
