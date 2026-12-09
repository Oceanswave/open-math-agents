import WholeBoundaryInterval
import RunSlice85x0
import RunSlice85x1
import RunSlice85x2
import RunSlice85x3
import RunSlice85x4
import RunSlice85x5
import RunSlice85x6
import RunSlice85x7
import RunSlice85x8
import AdjacentMaskRow84
namespace FourthKernel.RunStatistics.AdjacentMaskRow85
open FourthKernel.Moments FourthKernel.ResidueCensus PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Mixed PrimeFourthCover PrimeFourthWide
private theorem join {x off a b u v:ℕ} (fit:a+b<4294967295) (l:populationAt x off a=u) (r:populationAt x (off+a) b=v):
    populationAt x off (a+b)=u+v:=(population_split x off a b (a+b) (off+a) rfl rfl fit).trans (congrArg₂ (·+·) l r)
set_option maxRecDepth 20000
attribute [local irreducible] populationAt missingWord newStarts
theorem total:populationAt (newStarts (missingWord 1140850688 84) (missingWord 1140850688 85)) 0 1140850688=7353416:=(join (x:=newStarts (missingWord 1140850688 84) (missingWord 1140850688 85)) (off:=0) (a:=536870912) (b:=603979776) (u:=3631168) (v:=3722248) (by decide) (join (x:=newStarts (missingWord 1140850688 84) (missingWord 1140850688 85)) (off:=0) (a:=268435456) (b:=268435456) (u:=2055078) (v:=1576090) (by decide) (join (x:=newStarts (missingWord 1140850688 84) (missingWord 1140850688 85)) (off:=0) (a:=134217728) (b:=134217728) (u:=1092359) (v:=962719) (by decide) RunSlice85x0.slice RunSlice85x1.slice) (join (x:=newStarts (missingWord 1140850688 84) (missingWord 1140850688 85)) (off:=268435456) (a:=134217728) (b:=134217728) (u:=805141) (v:=770949) (by decide) RunSlice85x2.slice RunSlice85x3.slice)) (join (x:=newStarts (missingWord 1140850688 84) (missingWord 1140850688 85)) (off:=536870912) (a:=268435456) (b:=335544320) (u:=1678486) (v:=2043762) (by decide) (join (x:=newStarts (missingWord 1140850688 84) (missingWord 1140850688 85)) (off:=536870912) (a:=134217728) (b:=134217728) (u:=841346) (v:=837140) (by decide) RunSlice85x4.slice RunSlice85x5.slice) (join (x:=newStarts (missingWord 1140850688 84) (missingWord 1140850688 85)) (off:=805306368) (a:=134217728) (b:=201326592) (u:=805697) (v:=1238065) (by decide) RunSlice85x6.slice (join (x:=newStarts (missingWord 1140850688 84) (missingWord 1140850688 85)) (off:=939524096) (a:=134217728) (b:=67108864) (u:=1082877) (v:=155188) (by decide) RunSlice85x7.slice RunSlice85x8.slice))))
theorem exact_count:(classStarts 85).card=85675437:=by
  have oc:options 84=AdjacentMaskRow84.C:=by decide +kernel
  have z:=wide_options_correct (r:=84) (b:=1140850688) (guard:=1140850617) (by decide) (by decide) (by decide) AdjacentMaskRow84.cert.1 AdjacentMaskRow84.cert.2.1 (oc ▸ AdjacentMaskRow84.cert.2.2.2)
  have h:ones 1140850688 (missingWord 1140850688 84)=totals[84]!:=by rw [z,oc,AdjacentMaskRow84.population];decide +kernel
  have e:=reverse_starts (r:=84) (b:=1140850688) (by decide) (by decide) h
  rw [show 84+1=85 by decide,whole_boundary,total,show totals[84]! = 1045638562 by decide +kernel,show totals[85]! = 1123960583 by decide +kernel] at e
  exact Nat.add_right_cancel (show (classStarts 85).card+1045638562=85675437+1045638562 from e)
#print axioms exact_count
end FourthKernel.RunStatistics.AdjacentMaskRow85
