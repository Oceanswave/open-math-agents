import WindowMomentCertificate
import MirrorCase84
import SliceMoment84Part0
import SliceMoment84Part1
import SliceMoment84Part2
import SliceMoment84Part3
open private PrimeFourthUniversal.Cross.Mirror84.cert68 from MirrorCase84
namespace FourthKernel.Moments.CrossFast84Last
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWide PrimeFourthWindows
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
private theorem value0:windowMoment 27 (lastPart 3 68 1212276240 795740684 416535556) 0 104133889=1696007794887:=by
  have eq:=last_slice_eq (j:=3) (off:=0) (len:=104133889) (by decide : 0<68) (by decide : 0+104133889≤416535556) (by decide : 795740684+0+104133889≤899874573) (by decide) (by decide +kernel : Compact.base 68=795740684) PrimeFourthUniversal.Cross.Mirror84.cert68 SliceMoment84Part0.cert
  exact window_from_word (pop:=27264) (value:=1696007794887) eq SliceMoment84Part0.valPop SliceMoment84Part0.weighted
private theorem value1:windowMoment 27 (lastPart 3 68 1212276240 795740684 416535556) 104133889 104133889=402999728060688:=by
  have eq:=last_slice_eq (j:=3) (off:=104133889) (len:=104133889) (by decide : 0<68) (by decide : 104133889+104133889≤416535556) (by decide : 795740684+104133889+104133889≤1004008462) (by decide) (by decide +kernel : Compact.base 68=795740684) PrimeFourthUniversal.Cross.Mirror84.cert68 SliceMoment84Part1.cert
  exact window_from_word (pop:=2146691) (value:=179456445749389) eq SliceMoment84Part1.valPop SliceMoment84Part1.weighted
private theorem value2:windowMoment 27 (lastPart 3 68 1212276240 795740684 416535556) 208267778 104133889=16625697032692576:=by
  have eq:=last_slice_eq (j:=3) (off:=208267778) (len:=104133889) (by decide : 0<68) (by decide : 208267778+104133889≤416535556) (by decide : 795740684+208267778+104133889≤1108142351) (by decide) (by decide +kernel : Compact.base 68=795740684) PrimeFourthUniversal.Cross.Mirror84.cert68 SliceMoment84Part2.cert
  exact window_from_word (pop:=60132384) (value:=4102059031169824) eq SliceMoment84Part2.valPop SliceMoment84Part2.weighted
private theorem value3:windowMoment 27 (lastPart 3 68 1212276240 795740684 416535556) 312401667 104133889=37947410162469857:=by
  have eq:=last_slice_eq (j:=3) (off:=312401667) (len:=104133889) (by decide : 0<68) (by decide : 312401667+104133889≤416535556) (by decide : 795740684+312401667+104133889≤1212276240) (by decide) (by decide +kernel : Compact.base 68=795740684) PrimeFourthUniversal.Cross.Mirror84.cert68 SliceMoment84Part3.cert
  exact window_from_word (pop:=104114558) (value:=5421848684301671) eq SliceMoment84Part3.valPop SliceMoment84Part3.weighted
theorem weighted:weightedPopulation 29 416535556 (lastPart 3 68 1212276240 795740684 416535556)=54977802931018008:=by
  have h2:=combine_window (x:=(lastPart 3 68 1212276240 795740684 416535556)) (off:=208267778) (a:=104133889) (b:=104133889) (k:=28) (e:=27) (g:=27) (by decide) (by decide) (by decide) (by decide) value2 value3
  have h1:=combine_window (x:=(lastPart 3 68 1212276240 795740684 416535556)) (off:=104133889) (a:=104133889) (b:=208267778) (k:=29) (e:=27) (g:=28) (by decide) (by decide) (by decide) (by decide) value1 h2
  have h0:=combine_window (x:=(lastPart 3 68 1212276240 795740684 416535556)) (off:=0) (a:=104133889) (b:=312401667) (k:=29) (e:=27) (g:=29) (by decide) (by decide) (by decide) (by decide) value0 h1
  exact recover_last h0
#print axioms weighted
end FourthKernel.Moments.CrossFast84Last
