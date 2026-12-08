import FullWindowMoment
import SplitCase83
import SliceMoment83Part0
import SliceMoment83Part1
import SliceMoment83Part2
open private PrimeFourthUniversal.Cross.Split83.cert67 from SplitCase83
namespace FourthKernel.Moments.CrossFast83Last
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWide PrimeFourthWindows
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
private theorem value0:windowMoment 28 (lastPart 2 67 1343467021 731043172 612423849) 0 153105962=31029255745851:=by
  have eq:=last_slice_eq (j:=2) (off:=0) (len:=153105962) (by decide : 0<67) (by decide : 0+153105962≤612423849) (by decide : 731043172+0+153105962≤884149134) (by decide) (by decide +kernel : Compact.base 67=731043172) PrimeFourthUniversal.Cross.Split83.cert67 SliceMoment83Part0.cert
  exact window_from_word (pop:=228423) (value:=31029255745851) eq SliceMoment83Part0.valPop SliceMoment83Part0.weighted
private theorem value1:windowMoment 28 (lastPart 2 67 1343467021 731043172 612423849) 153105962 153105962=18836464384227680:=by
  have eq:=last_slice_eq (j:=2) (off:=153105962) (len:=153105962) (by decide : 0<67) (by decide : 153105962+153105962≤612423849) (by decide : 731043172+153105962+153105962≤1037255096) (by decide) (by decide +kernel : Compact.base 67=731043172) PrimeFourthUniversal.Cross.Split83.cert67 SliceMoment83Part1.cert
  exact window_from_word (pop:=71130111) (value:=7946020312405898) eq SliceMoment83Part1.valPop SliceMoment83Part1.weighted
private theorem value2:windowMoment 28 (lastPart 2 67 1343467021 731043172 612423849) 306211924 153105962=58603355701389809:=by
  have eq:=last_slice_eq (j:=2) (off:=306211924) (len:=153105962) (by decide : 0<67) (by decide : 306211924+153105962≤612423849) (by decide : 731043172+306211924+153105962≤1190361058) (by decide) (by decide +kernel : Compact.base 67=731043172) PrimeFourthUniversal.Cross.Split83.cert67 SliceMoment83Part2.cert
  exact window_from_word (pop:=153105208) (value:=11720715385289617) eq SliceMoment83Part2.valPop SliceMoment83Part2.weighted
private theorem p0:populationAt (lastPart 2 67 1343467021 731043172 612423849) 0 153105962=228423:=by
  have eq:=last_slice_eq (j:=2) (off:=0) (len:=153105962) (by decide : 0<67) (by decide : 0+153105962≤612423849) (by decide : 731043172+0+153105962≤884149134) (by decide) (by decide +kernel : Compact.base 67=731043172) PrimeFourthUniversal.Cross.Split83.cert67 SliceMoment83Part0.cert
  exact population_from_word eq SliceMoment83Part0.valPop
private theorem p1:populationAt (lastPart 2 67 1343467021 731043172 612423849) 153105962 153105962=71130111:=by
  have eq:=last_slice_eq (j:=2) (off:=153105962) (len:=153105962) (by decide : 0<67) (by decide : 153105962+153105962≤612423849) (by decide : 731043172+153105962+153105962≤1037255096) (by decide) (by decide +kernel : Compact.base 67=731043172) PrimeFourthUniversal.Cross.Split83.cert67 SliceMoment83Part1.cert
  exact population_from_word eq SliceMoment83Part1.valPop
private theorem p2:populationAt (lastPart 2 67 1343467021 731043172 612423849) 306211924 153105962=153105208:=by
  have eq:=last_slice_eq (j:=2) (off:=306211924) (len:=153105962) (by decide : 0<67) (by decide : 306211924+153105962≤612423849) (by decide : 731043172+306211924+153105962≤1190361058) (by decide) (by decide +kernel : Compact.base 67=731043172) PrimeFourthUniversal.Cross.Split83.cert67 SliceMoment83Part2.cert
  exact population_from_word eq SliceMoment83Part2.valPop
private theorem last_full:populationAt (lastPart 2 67 1343467021 731043172 612423849) 459317886 153105963=153105963:=by
  have pop:ones 612423849 (lastPart 2 67 1343467021 731043172 612423849)=377569705:=PrimeFourthUniversal.Cross.Split83.lastPop.property
  have full:populationAt (lastPart 2 67 1343467021 731043172 612423849) 0 612423849=377569705:=(population_full ..).symm.trans pop
  exact final_window_pop (a:=153105962) (b:=153105962) (c:=153105962) (d:=153105963) (total:=377569705) (by decide) full p0 p1 p2
private theorem value3:windowMoment 28 (lastPart 2 67 1343467021 731043172 612423849) 459317886 153105963=82045025135679921:=by
  exact saturated_window (by decide) (by decide) last_full
theorem weighted:weightedPopulation 30 612423849 (lastPart 2 67 1343467021 731043172 612423849)=159515874477043261:=by
  have h2:=combine_window (x:=(lastPart 2 67 1343467021 731043172 612423849)) (off:=306211924) (a:=153105962) (b:=153105963) (k:=29) (e:=28) (g:=28) (by decide) (by decide) (by decide) (by decide) value2 value3
  have h1:=combine_window (x:=(lastPart 2 67 1343467021 731043172 612423849)) (off:=153105962) (a:=153105962) (b:=306211925) (k:=29) (e:=28) (g:=29) (by decide) (by decide) (by decide) (by decide) value1 h2
  have h0:=combine_window (x:=(lastPart 2 67 1343467021 731043172 612423849)) (off:=0) (a:=153105962) (b:=459317887) (k:=30) (e:=28) (g:=29) (by decide) (by decide) (by decide) (by decide) value0 h1
  exact recover_last h0
#print axioms weighted
end FourthKernel.Moments.CrossFast83Last
