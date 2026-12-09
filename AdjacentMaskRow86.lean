import WholeBoundaryInterval
import RunSlice86x0
import RunSlice86x1
import RunSlice86x2
import RunSlice86x3
import RunSlice86x4
import RunSlice86x5
import RunSlice86x6
import RunSlice86x7
import RunSlice86x8
import RunSlice86x9
import RunSlice86x10
namespace FourthKernel.RunStatistics.AdjacentMaskRow86
open FourthKernel.Moments FourthKernel.ResidueCensus PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Mixed PrimeFourthCover PrimeFourthWide
private theorem join {x off a b u v:ℕ} (fit:a+b<4294967295) (l:populationAt x off a=u) (r:populationAt x (off+a) b=v):
    populationAt x off (a+b)=u+v:=(population_split x off a b (a+b) (off+a) rfl rfl fit).trans (congrArg₂ (·+·) l r)
set_option maxRecDepth 20000
attribute [local irreducible] populationAt missingWord newStarts
theorem total:populationAt (newStarts (missingWord 1417710524 86) (missingWord 1417710524 85)) 0 1417710524=85883403:=(join (x:=newStarts (missingWord 1417710524 86) (missingWord 1417710524 85)) (off:=0) (a:=671088640) (b:=746621884) (u:=3841485) (v:=82041918) (by decide) (join (x:=newStarts (missingWord 1417710524 86) (missingWord 1417710524 85)) (off:=0) (a:=268435456) (b:=402653184) (u:=1784181) (v:=2057304) (by decide) (join (x:=newStarts (missingWord 1417710524 86) (missingWord 1417710524 85)) (off:=0) (a:=134217728) (b:=134217728) (u:=960858) (v:=823323) (by decide) RunSlice86x0.slice RunSlice86x1.slice) (join (x:=newStarts (missingWord 1417710524 86) (missingWord 1417710524 85)) (off:=268435456) (a:=134217728) (b:=268435456) (u:=690365) (v:=1366939) (by decide) RunSlice86x2.slice (join (x:=newStarts (missingWord 1417710524 86) (missingWord 1417710524 85)) (off:=402653184) (a:=134217728) (b:=134217728) (u:=659964) (v:=706975) (by decide) RunSlice86x3.slice RunSlice86x4.slice))) (join (x:=newStarts (missingWord 1417710524 86) (missingWord 1417710524 85)) (off:=671088640) (a:=402653184) (b:=343968700) (u:=3082628) (v:=78959290) (by decide) (join (x:=newStarts (missingWord 1417710524 86) (missingWord 1417710524 85)) (off:=671088640) (a:=134217728) (b:=268435456) (u:=695777) (v:=2386851) (by decide) RunSlice86x5.slice (join (x:=newStarts (missingWord 1417710524 86) (missingWord 1417710524 85)) (off:=805306368) (a:=134217728) (b:=134217728) (u:=667243) (v:=1719608) (by decide) RunSlice86x6.slice RunSlice86x7.slice)) (join (x:=newStarts (missingWord 1417710524 86) (missingWord 1417710524 85)) (off:=1073741824) (a:=134217728) (b:=209750972) (u:=59580564) (v:=19378726) (by decide) RunSlice86x8.slice (join (x:=newStarts (missingWord 1417710524 86) (missingWord 1417710524 85)) (off:=1207959552) (a:=134217728) (b:=75533244) (u:=19378726) (v:=0) (by decide) RunSlice86x9.slice RunSlice86x10.slice))))
theorem exact_count:(classStarts 86).card=85883403:=by
  have h:=coverage_population (b:=1417710524) (r:=86) (by decide) (by decide) (by decide) (by decide)
  have e:=last_complete_starts (r:=85) (b:=1417710524) (by decide) (by decide) h
  rw [show 85+1=86 by decide,whole_boundary,total] at e
  exact e
#print axioms exact_count
end FourthKernel.RunStatistics.AdjacentMaskRow86
