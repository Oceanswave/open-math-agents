import WindowMomentCertificate
import CrossFast87Certs
import SliceMoment87Part0
import SliceMoment87Part1
import SliceMoment87Part2
import SliceMoment87Part3
open private PrimeFourthUniversal.Cross.Split87.cert71 from CrossFast87Certs
namespace FourthKernel.Moments.CrossFast87Last
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWide PrimeFourthWindows
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
private theorem value0:windowMoment 27 (lastPart 6 71 1417710524 1021192007 396518517) 0 99129629=4404600294475535:=by
  have eq:=last_slice_eq (j:=6) (off:=0) (len:=99129629) (by decide : 0<71) (by decide : 0+99129629≤396518517) (by decide : 1021192007+0+99129629≤1120321636) (by decide) (by decide +kernel : Compact.base 71=1021192007) PrimeFourthUniversal.Cross.Split87.cert71 SliceMoment87Part0.cert
  exact window_from_word (pop:=88896693) (value:=4404600294475535) eq SliceMoment87Part0.valPop SliceMoment87Part0.weighted
private theorem value1:windowMoment 27 (lastPart 6 71 1417710524 1021192007 396518517) 99129629 99129629=13250127373761771:=by
  have eq:=last_slice_eq (j:=6) (off:=99129629) (len:=99129629) (by decide : 0<71) (by decide : 99129629+99129629≤396518517) (by decide : 1021192007+99129629+99129629≤1219451265) (by decide) (by decide +kernel : Compact.base 71=1021192007) PrimeFourthUniversal.Cross.Split87.cert71 SliceMoment87Part1.cert
  exact window_from_word (pop:=89086370) (value:=4419028566705041) eq SliceMoment87Part1.valPop SliceMoment87Part1.weighted
private theorem value2:windowMoment 27 (lastPart 6 71 1417710524 1021192007 396518517) 198259258 99129629=22594936255097624:=by
  have eq:=last_slice_eq (j:=6) (off:=198259258) (len:=99129629) (by decide : 0<71) (by decide : 198259258+99129629≤396518517) (by decide : 1021192007+198259258+99129629≤1318580894) (by decide) (by decide +kernel : Compact.base 71=1021192007) PrimeFourthUniversal.Cross.Split87.cert71 SliceMoment87Part2.cert
  exact window_from_word (pop:=91010051) (value:=4551351073295466) eq SliceMoment87Part2.valPop SliceMoment87Part2.weighted
private theorem value3:windowMoment 27 (lastPart 6 71 1417710524 1021192007 396518517) 297388887 99129630=34025607238237937:=by
  have eq:=last_slice_eq (j:=6) (off:=297388887) (len:=99129630) (by decide : 0<71) (by decide : 297388887+99129630≤396518517) (by decide : 1021192007+297388887+99129630≤1417710524) (by decide) (by decide +kernel : Compact.base 71=1021192007) PrimeFourthUniversal.Cross.Split87.cert71 SliceMoment87Part3.cert
  exact window_from_word (pop:=97962991) (value:=4892502377556920) eq SliceMoment87Part3.valPop SliceMoment87Part3.weighted
theorem weighted:weightedPopulation 29 396518517 (lastPart 6 71 1417710524 1021192007 396518517)=74275271161572867:=by
  have h2:=combine_window (x:=(lastPart 6 71 1417710524 1021192007 396518517)) (off:=198259258) (a:=99129629) (b:=99129630) (k:=28) (e:=27) (g:=27) (by decide) (by decide) (by decide) (by decide) value2 value3
  have h1:=combine_window (x:=(lastPart 6 71 1417710524 1021192007 396518517)) (off:=99129629) (a:=99129629) (b:=198259259) (k:=29) (e:=27) (g:=28) (by decide) (by decide) (by decide) (by decide) value1 h2
  have h0:=combine_window (x:=(lastPart 6 71 1417710524 1021192007 396518517)) (off:=0) (a:=99129629) (b:=297388888) (k:=29) (e:=27) (g:=29) (by decide) (by decide) (by decide) (by decide) value0 h1
  exact recover_last h0
private theorem pop0:populationAt (lastPart 6 71 1417710524 1021192007 396518517) 0 99129629=88896693:=by
  have eq:=last_slice_eq (j:=6) (off:=0) (len:=99129629) (by decide : 0<71) (by decide : 0+99129629≤396518517) (by decide : 1021192007+0+99129629≤1120321636) (by decide) (by decide +kernel : Compact.base 71=1021192007) PrimeFourthUniversal.Cross.Split87.cert71 SliceMoment87Part0.cert
  exact population_from_word eq SliceMoment87Part0.valPop
private theorem pop1:populationAt (lastPart 6 71 1417710524 1021192007 396518517) 99129629 99129629=89086370:=by
  have eq:=last_slice_eq (j:=6) (off:=99129629) (len:=99129629) (by decide : 0<71) (by decide : 99129629+99129629≤396518517) (by decide : 1021192007+99129629+99129629≤1219451265) (by decide) (by decide +kernel : Compact.base 71=1021192007) PrimeFourthUniversal.Cross.Split87.cert71 SliceMoment87Part1.cert
  exact population_from_word eq SliceMoment87Part1.valPop
private theorem pop2:populationAt (lastPart 6 71 1417710524 1021192007 396518517) 198259258 99129629=91010051:=by
  have eq:=last_slice_eq (j:=6) (off:=198259258) (len:=99129629) (by decide : 0<71) (by decide : 198259258+99129629≤396518517) (by decide : 1021192007+198259258+99129629≤1318580894) (by decide) (by decide +kernel : Compact.base 71=1021192007) PrimeFourthUniversal.Cross.Split87.cert71 SliceMoment87Part2.cert
  exact population_from_word eq SliceMoment87Part2.valPop
private theorem pop3:populationAt (lastPart 6 71 1417710524 1021192007 396518517) 297388887 99129630=97962991:=by
  have eq:=last_slice_eq (j:=6) (off:=297388887) (len:=99129630) (by decide : 0<71) (by decide : 297388887+99129630≤396518517) (by decide : 1021192007+297388887+99129630≤1417710524) (by decide) (by decide +kernel : Compact.base 71=1021192007) PrimeFourthUniversal.Cross.Split87.cert71 SliceMoment87Part3.cert
  exact population_from_word eq SliceMoment87Part3.valPop
theorem recovered_population:ones 396518517 (lastPart 6 71 1417710524 1021192007 396518517)=366956105:=by
  rw [population_full]
  rw [population_split (lastPart 6 71 1417710524 1021192007 396518517) 0 99129629 297388888 396518517 99129629 rfl rfl (by decide)]
  rw [population_split (lastPart 6 71 1417710524 1021192007 396518517) 99129629 99129629 198259259 297388888 198259258 rfl rfl (by decide)]
  rw [population_split (lastPart 6 71 1417710524 1021192007 396518517) 198259258 99129629 99129630 198259259 297388887 rfl rfl (by decide)]
  rw [pop0,pop1,pop2,pop3]
#print axioms weighted
end FourthKernel.Moments.CrossFast87Last
