import RecoverPureIndex
import PureCase64
import CertifiedIndexMoment
import Solo64Slice0
import Solo64Slice1
import Solo64Slice2
import SaturatedSoloMoment
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthWindows PrimeFourthBand PrimeFourthCover FourthKernel.Moments FullCountInput
namespace FourthKernel.Moments.Large64
private theorem origin:SourceWord Pure64.steps 64 555077636 481741037:=by
  exact given_source (base:=Pure64.base) (guard:=481741037) (K:=75) (k:=64) (width:=481741037) (by decide) Pure64.aligned Pure64.safe (by decide) (by decide +kernel) (by decide +kernel)
private theorem v0:windowMoment 27 (answerWord Pure64.steps 64 481741037) 0 120435259=9743052097385:=by
  have eq:=solo_slice_eq (off:=0) (len:=120435259) (by decide : 0<64) origin (by decide) (by decide : 555077636+0+120435259≤675512895) (by decide +kernel) Solo64Slice0.cert
  exact window_from_word (pop:=91276) (value:=9743052097385) eq Solo64Slice0.valPop Solo64Slice0.weighted
private theorem v1:windowMoment 27 (answerWord Pure64.steps 64 481741037) 120435259 120435259=8711136824777133:=by
  have eq:=solo_slice_eq (off:=120435259) (len:=120435259) (by decide : 0<64) origin (by decide) (by decide : 555077636+120435259+120435259≤795948154) (by decide +kernel) Solo64Slice1.cert
  exact window_from_word (pop:=40857673) (value:=3790432394884826) eq Solo64Slice1.valPop Solo64Slice1.weighted
private theorem v2:windowMoment 27 (answerWord Pure64.steps 64 481741037) 240870518 120435259=36234979188917480:=by
  have eq:=solo_slice_eq (off:=240870518) (len:=120435259) (by decide : 0<64) origin (by decide) (by decide : 555077636+240870518+120435259≤916383413) (by decide +kernel) Solo64Slice2.cert
  exact window_from_word (pop:=120326668) (value:=7251832338543456) eq Solo64Slice2.valPop Solo64Slice2.weighted
private theorem p0:populationAt (answerWord Pure64.steps 64 481741037) 0 120435259=91276:=by
  have eq:=solo_slice_eq (off:=0) (len:=120435259) (by decide : 0<64) origin (by decide) (by decide : 555077636+0+120435259≤675512895) (by decide +kernel) Solo64Slice0.cert
  exact population_from_word eq Solo64Slice0.valPop
private theorem p1:populationAt (answerWord Pure64.steps 64 481741037) 120435259 120435259=40857673:=by
  have eq:=solo_slice_eq (off:=120435259) (len:=120435259) (by decide : 0<64) origin (by decide) (by decide : 555077636+120435259+120435259≤795948154) (by decide +kernel) Solo64Slice1.cert
  exact population_from_word eq Solo64Slice1.valPop
private theorem p2:populationAt (answerWord Pure64.steps 64 481741037) 240870518 120435259=120326668:=by
  have eq:=solo_slice_eq (off:=240870518) (len:=120435259) (by decide : 0<64) origin (by decide) (by decide : 555077636+240870518+120435259≤916383413) (by decide +kernel) Solo64Slice2.cert
  exact population_from_word eq Solo64Slice2.valPop
private theorem v3:windowMoment 27 (answerWord Pure64.steps 64 481741037) 361305777 120435260=50766281057913190:=by
  have all_:populationAt (answerWord Pure64.steps 64 481741037) 0 481741037=281710877:=answer_population Pure64.population.property
  have sat:populationAt (answerWord Pure64.steps 64 481741037) 361305777 120435260=120435260:=final_window_pop (a:=120435259) (b:=120435259) (c:=120435259) (d:=120435260) (p:=91276) (q:=40857673) (r:=120326668) (total:=281710877) (by decide) all_ p0 p1 p2
  exact (saturated_window (E:=27) (by decide) (by decide) sat).trans (by decide +kernel)
theorem weighted_word:weightedPopulation 29 481741037 (answerWord Pure64.steps 64 481741037)=95722140123705188:=by
  have h2:=combine_window (x:=(answerWord Pure64.steps 64 481741037)) (off:=240870518) (a:=120435259) (b:=120435260) (k:=28) (e:=27) (g:=27) (by decide) (by decide) (by decide) (by decide) v2 v3
  have h1:=combine_window (x:=(answerWord Pure64.steps 64 481741037)) (off:=120435259) (a:=120435259) (b:=240870519) (k:=29) (e:=27) (g:=28) (by decide) (by decide) (by decide) (by decide) v1 h2
  have h0:=combine_window (x:=(answerWord Pure64.steps 64 481741037)) (off:=0) (a:=120435259) (b:=361305778) (k:=29) (e:=27) (g:=29) (by decide) (by decide) (by decide) (by decide) v0 h1
  exact recover_answer h0
open FourthKernel.Tail Pure64
theorem residue80:indexMoment 80=285402932057979168:=by
  apply recover_pure_index (b:=1036818673) (h:=0) (E:=29) (k:=64) (s:=Pure64.base 64) (w:=481741037) (ss:=steps) (p:=281710877) (v:=95722140123705188)
  · exact pure_index_moment (r:=80) (b:=1036818673) (k:=64) (h:=0) (K:=75) (E:=29) Pure64.base (by decide) steps
      481741037 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail64
  · decide +kernel
  · exact population.property
  · exact weighted_word
  · decide +kernel
#print axioms residue80

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue225:indexMoment 225=285402933568194761:=by
  apply recover_pure_index (b:=1036818673) (h:=2) (E:=29) (k:=64) (s:=Pure64.base 64) (w:=481741037) (ss:=steps) (p:=281710877) (v:=95722140123705188)
  · exact pure_index_moment (r:=225) (b:=1036818673) (k:=64) (h:=2) (K:=75) (E:=29) Pure64.base (by decide) steps
      481741037 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail64
  · decide +kernel
  · exact population.property
  · exact weighted_word
  · decide +kernel
#print axioms residue225
end FourthKernel.Moments.Large64
