import RecoverPureIndex
import PureCase63
import CertifiedIndexMoment
import Solo63Slice0
import Solo63Slice1
import Solo63Slice2
import SaturatedSoloMoment
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthWindows PrimeFourthBand PrimeFourthCover FourthKernel.Moments FullCountInput
namespace FourthKernel.Moments.Large63
private theorem origin:SourceWord Pure63.steps 63 505062583 442099162:=by
  exact given_source (base:=Pure63.base) (guard:=442099162) (K:=75) (k:=63) (width:=442099162) (by decide) Pure63.aligned Pure63.safe (by decide) (by decide +kernel) (by decide +kernel)
private theorem v0:windowMoment 27 (answerWord Pure63.steps 63 442099162) 0 110524790=6561436394187:=by
  have eq:=solo_slice_eq (off:=0) (len:=110524790) (by decide : 0<63) origin (by decide) (by decide : 505062583+0+110524790≤615587373) (by decide +kernel) Solo63Slice0.cert
  exact window_from_word (pop:=67096) (value:=6561436394187) eq Solo63Slice0.valPop Solo63Slice0.weighted
private theorem v1:windowMoment 27 (answerWord Pure63.steps 63 442099162) 110524790 110524791=6411434261845318:=by
  have eq:=solo_slice_eq (off:=110524790) (len:=110524791) (by decide : 0<63) origin (by decide) (by decide : 505062583+110524790+110524791≤726112164) (by decide +kernel) Solo63Slice1.cert
  exact window_from_word (pop:=32560624) (value:=2812678131976358) eq Solo63Slice1.valPop Solo63Slice1.weighted
private theorem v2:windowMoment 27 (answerWord Pure63.steps 63 442099162) 221049581 110524790=30465777791643602:=by
  have eq:=solo_slice_eq (off:=221049581) (len:=110524790) (by decide : 0<63) origin (by decide) (by decide : 505062583+221049581+110524790≤836636954) (by decide +kernel) Solo63Slice2.cert
  exact window_from_word (pop:=110199596) (value:=6106203269474326) eq Solo63Slice2.valPop Solo63Slice2.weighted
private theorem p0:populationAt (answerWord Pure63.steps 63 442099162) 0 110524790=67096:=by
  have eq:=solo_slice_eq (off:=0) (len:=110524790) (by decide : 0<63) origin (by decide) (by decide : 505062583+0+110524790≤615587373) (by decide +kernel) Solo63Slice0.cert
  exact population_from_word eq Solo63Slice0.valPop
private theorem p1:populationAt (answerWord Pure63.steps 63 442099162) 110524790 110524791=32560624:=by
  have eq:=solo_slice_eq (off:=110524790) (len:=110524791) (by decide : 0<63) origin (by decide) (by decide : 505062583+110524790+110524791≤726112164) (by decide +kernel) Solo63Slice1.cert
  exact population_from_word eq Solo63Slice1.valPop
private theorem p2:populationAt (answerWord Pure63.steps 63 442099162) 221049581 110524790=110199596:=by
  have eq:=solo_slice_eq (off:=221049581) (len:=110524790) (by decide : 0<63) origin (by decide) (by decide : 505062583+221049581+110524790≤836636954) (by decide +kernel) Solo63Slice2.cert
  exact population_from_word eq Solo63Slice2.valPop
private theorem v3:windowMoment 27 (answerWord Pure63.steps 63 442099162) 331574371 110524791=42755052713265906:=by
  have all_:populationAt (answerWord Pure63.steps 63 442099162) 0 442099162=253352107:=answer_population Pure63.population.property
  have sat:populationAt (answerWord Pure63.steps 63 442099162) 331574371 110524791=110524791:=final_window_pop (a:=110524790) (b:=110524791) (c:=110524790) (d:=110524791) (p:=67096) (q:=32560624) (r:=110199596) (total:=253352107) (by decide) all_ p0 p1 p2
  exact (saturated_window (E:=27) (by decide) (by decide) sat).trans (by decide +kernel)
theorem weighted_word:weightedPopulation 29 442099162 (answerWord Pure63.steps 63 442099162)=79638826203149013:=by
  have h2:=combine_window (x:=(answerWord Pure63.steps 63 442099162)) (off:=221049581) (a:=110524790) (b:=110524791) (k:=28) (e:=27) (g:=27) (by decide) (by decide) (by decide) (by decide) v2 v3
  have h1:=combine_window (x:=(answerWord Pure63.steps 63 442099162)) (off:=110524790) (a:=110524791) (b:=221049581) (k:=29) (e:=27) (g:=28) (by decide) (by decide) (by decide) (by decide) v1 h2
  have h0:=combine_window (x:=(answerWord Pure63.steps 63 442099162)) (off:=0) (a:=110524790) (b:=331574372) (k:=29) (e:=27) (g:=29) (by decide) (by decide) (by decide) (by decide) v0 h1
  exact recover_answer h0
open FourthKernel.Tail Pure63
theorem residue79:indexMoment 79=240960189349080246:=by
  apply recover_pure_index (b:=947161745) (h:=0) (E:=29) (k:=63) (s:=Pure63.base 63) (w:=442099162) (ss:=steps) (p:=253352107) (v:=79638826203149013)
  · exact pure_index_moment (r:=79) (b:=947161745) (k:=63) (h:=0) (K:=75) (E:=29) Pure63.base (by decide) steps
      442099162 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail63
  · decide +kernel
  · exact population.property
  · exact weighted_word
  · decide +kernel
#print axioms residue79

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue224:indexMoment 224=240960190736699523:=by
  apply recover_pure_index (b:=947161745) (h:=2) (E:=29) (k:=63) (s:=Pure63.base 63) (w:=442099162) (ss:=steps) (p:=253352107) (v:=79638826203149013)
  · exact pure_index_moment (r:=224) (b:=947161745) (k:=63) (h:=2) (K:=75) (E:=29) Pure63.base (by decide) steps
      442099162 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail63
  · decide +kernel
  · exact population.property
  · exact weighted_word
  · decide +kernel
#print axioms residue224
end FourthKernel.Moments.Large63
