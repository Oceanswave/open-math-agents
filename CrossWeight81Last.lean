import WindowMomentCertificate
import SplitCase81
import SliceMoment81Part0
import SliceMoment81Part1
import SliceMoment81Part2
import SliceMoment81Part3
open private PrimeFourthUniversal.Cross.Split81.cert65 from SplitCase81
namespace FourthKernel.Moments.CrossFast81Last
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWide PrimeFourthWindows
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
private theorem value0:windowMoment 27 (lastPart 0 65 1132227194 608818960 523408234) 0 130852058=14022373129966:=by
  have eq:=last_slice_eq (j:=0) (off:=0) (len:=130852058) (by decide : 0<65) (by decide : 0+130852058≤523408234) (by decide : 608818960+0+130852058≤739671018) (by decide) (by decide +kernel : Compact.base 65=608818960) PrimeFourthUniversal.Cross.Split81.cert65 SliceMoment81Part0.cert
  exact window_from_word (pop:=120735) (value:=14022373129966) eq SliceMoment81Part0.valPop SliceMoment81Part0.weighted
private theorem value1:windowMoment 27 (lastPart 0 65 1132227194 608818960 523408234) 130852058 130852059=11436801078443475:=by
  have eq:=last_slice_eq (j:=0) (off:=130852058) (len:=130852059) (by decide : 0<65) (by decide : 130852058+130852059≤523408234) (by decide : 608818960+130852058+130852059≤870523077) (by decide) (by decide +kernel : Compact.base 65=608818960) PrimeFourthUniversal.Cross.Split81.cert65 SliceMoment81Part1.cert
  exact window_from_word (pop:=49697656) (value:=4933760513067427) eq SliceMoment81Part1.valPop SliceMoment81Part1.weighted
private theorem value2:windowMoment 27 (lastPart 0 65 1132227194 608818960 523408234) 261704117 130852058=42797192228042023:=by
  have eq:=last_slice_eq (j:=0) (off:=261704117) (len:=130852058) (by decide : 0<65) (by decide : 261704117+130852058≤523408234) (by decide : 608818960+261704117+130852058≤1001375135) (by decide) (by decide +kernel : Compact.base 65=608818960) PrimeFourthUniversal.Cross.Split81.cert65 SliceMoment81Part2.cert
  exact window_from_word (pop:=130820218) (value:=8561002590604517) eq SliceMoment81Part2.valPop SliceMoment81Part2.weighted
private theorem value3:windowMoment 27 (lastPart 0 65 1132227194 608818960 523408234) 392556175 130852059=59927914378758036:=by
  have eq:=last_slice_eq (j:=0) (off:=392556175) (len:=130852059) (by decide : 0<65) (by decide : 392556175+130852059≤523408234) (by decide : 608818960+392556175+130852059≤1132227194) (by decide) (by decide +kernel : Compact.base 65=608818960) PrimeFourthUniversal.Cross.Split81.cert65 SliceMoment81Part3.cert
  exact window_from_word (pop:=130852059) (value:=8561130606843711) eq SliceMoment81Part3.valPop SliceMoment81Part3.weighted
theorem weighted:weightedPopulation 29 523408234 (lastPart 0 65 1132227194 608818960 523408234)=114175930058373500:=by
  have h2:=combine_window (x:=(lastPart 0 65 1132227194 608818960 523408234)) (off:=261704117) (a:=130852058) (b:=130852059) (k:=28) (e:=27) (g:=27) (by decide) (by decide) (by decide) (by decide) value2 value3
  have h1:=combine_window (x:=(lastPart 0 65 1132227194 608818960 523408234)) (off:=130852058) (a:=130852059) (b:=261704117) (k:=29) (e:=27) (g:=28) (by decide) (by decide) (by decide) (by decide) value1 h2
  have h0:=combine_window (x:=(lastPart 0 65 1132227194 608818960 523408234)) (off:=0) (a:=130852058) (b:=392556176) (k:=29) (e:=27) (g:=29) (by decide) (by decide) (by decide) (by decide) value0 h1
  exact recover_last h0
#print axioms weighted
end FourthKernel.Moments.CrossFast81Last
