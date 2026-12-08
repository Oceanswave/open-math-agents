import Row7Pop
import CertifiedIndexMoment
import Solo7Slice0
import Solo7Slice1
import Solo7Slice2
import Solo7Slice3
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthWindows PrimeFourthBand PrimeFourthCover FourthKernel.Moments FullCountInput
namespace FourthKernel.Moments.CrossFast88Main
private theorem origin:SourceWord (Compact.build 7 716306294) 7 5194 716301100:=by
  exact compact_source (by decide +kernel : certified 7 716306294) (by decide +kernel) (by decide)
private theorem v0:windowMoment 28 (answerWord (Compact.build 7 716306294) 7 716301100) 0 179075275=16011905351790012:=by
  have eq:=solo_slice_eq (off:=0) (len:=179075275) (by decide : 0<7) origin (by decide) (by decide : 5194+0+179075275≤179080469) (by decide +kernel) Solo7Slice0.cert
  exact window_from_word (pop:=176046946) (value:=16011905351790012) eq Solo7Slice0.valPop Solo7Slice0.weighted
private theorem v1:windowMoment 28 (answerWord (Compact.build 7 716306294) 7 716301100) 179075275 179075275=48101794847145003:=by
  have eq:=solo_slice_eq (off:=179075275) (len:=179075275) (by decide : 0<7) origin (by decide) (by decide : 5194+179075275+179075275≤358155744) (by decide +kernel) Solo7Slice1.cert
  exact window_from_word (pop:=179074659) (value:=16033951041188778) eq Solo7Slice1.valPop Solo7Slice1.weighted
private theorem v2:windowMoment 28 (answerWord (Compact.build 7 716306294) 7 716301100) 358150550 179075275=80169868411832674:=by
  have eq:=solo_slice_eq (off:=358150550) (len:=179075275) (by decide : 0<7) origin (by decide) (by decide : 5194+358150550+179075275≤537231019) (by decide +kernel) Solo7Slice2.cert
  exact window_from_word (pop:=179075234) (value:=16033974863353974) eq Solo7Slice2.valPop Solo7Slice2.weighted
private theorem v3:windowMoment 28 (answerWord (Compact.build 7 716306294) 7 716301100) 537225825 179075275=112237835709409857:=by
  have eq:=solo_slice_eq (off:=537225825) (len:=179075275) (by decide : 0<7) origin (by decide) (by decide : 5194+537225825+179075275≤716306294) (by decide +kernel) Solo7Slice3.cert
  exact window_from_word (pop:=179075269) (value:=16033976583787932) eq Solo7Slice3.valPop Solo7Slice3.weighted
theorem weighted:weightedPopulation 30 716301100 (answerWord (Compact.build 7 716306294) 7 716301100)=256521404320177546:=by
  have h2:=combine_window (x:=(answerWord (Compact.build 7 716306294) 7 716301100)) (off:=358150550) (a:=179075275) (b:=179075275) (k:=29) (e:=28) (g:=28) (by decide) (by decide) (by decide) (by decide) v2 v3
  have h1:=combine_window (x:=(answerWord (Compact.build 7 716306294) 7 716301100)) (off:=179075275) (a:=179075275) (b:=358150550) (k:=30) (e:=28) (g:=29) (by decide) (by decide) (by decide) (by decide) v1 h2
  have h0:=combine_window (x:=(answerWord (Compact.build 7 716306294) 7 716301100)) (off:=0) (a:=179075275) (b:=537225825) (k:=30) (e:=28) (g:=30) (by decide) (by decide) (by decide) (by decide) v0 h1
  exact recover_answer h0
end FourthKernel.Moments.CrossFast88Main
