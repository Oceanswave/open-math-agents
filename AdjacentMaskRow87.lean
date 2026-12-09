import WholeBoundaryInterval
import RunSlice87x0
import RunSlice87x1
import RunSlice87x2
import RunSlice87x3
import RunSlice87x4
import RunSlice87x5
import RunSlice87x6
import RunSlice87x7
import RunSlice87x8
import RunSlice87x9
import RunSlice87x10
namespace FourthKernel.RunStatistics.AdjacentMaskRow87
open FourthKernel.Moments FourthKernel.ResidueCensus PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Mixed PrimeFourthCover PrimeFourthWide
private theorem join {x off a b u v:ℕ} (fit:a+b<4294967295) (l:populationAt x off a=u) (r:populationAt x (off+a) b=v):
    populationAt x off (a+b)=u+v:=(population_split x off a b (a+b) (off+a) rfl rfl fit).trans (congrArg₂ (·+·) l r)
set_option maxRecDepth 20000
attribute [local irreducible] populationAt missingWord newStarts
theorem total:populationAt (newStarts (missingWord 1417710524 87) (missingWord 1417710524 86)) 0 1417710524=28939446:=(join (x:=newStarts (missingWord 1417710524 87) (missingWord 1417710524 86)) (off:=0) (a:=671088640) (b:=746621884) (u:=13964344) (v:=14975102) (by decide) (join (x:=newStarts (missingWord 1417710524 87) (missingWord 1417710524 86)) (off:=0) (a:=268435456) (b:=402653184) (u:=7461131) (v:=6503213) (by decide) (join (x:=newStarts (missingWord 1417710524 87) (missingWord 1417710524 86)) (off:=0) (a:=134217728) (b:=134217728) (u:=4454573) (v:=3006558) (by decide) RunSlice87x0.slice RunSlice87x1.slice) (join (x:=newStarts (missingWord 1417710524 87) (missingWord 1417710524 86)) (off:=268435456) (a:=134217728) (b:=268435456) (u:=2415272) (v:=4087941) (by decide) RunSlice87x2.slice (join (x:=newStarts (missingWord 1417710524 87) (missingWord 1417710524 86)) (off:=402653184) (a:=134217728) (b:=134217728) (u:=2184095) (v:=1903846) (by decide) RunSlice87x3.slice RunSlice87x4.slice))) (join (x:=newStarts (missingWord 1417710524 87) (missingWord 1417710524 86)) (off:=671088640) (a:=402653184) (b:=343968700) (u:=4392710) (v:=10582392) (by decide) (join (x:=newStarts (missingWord 1417710524 87) (missingWord 1417710524 86)) (off:=671088640) (a:=134217728) (b:=268435456) (u:=1636041) (v:=2756669) (by decide) RunSlice87x5.slice (join (x:=newStarts (missingWord 1417710524 87) (missingWord 1417710524 86)) (off:=805306368) (a:=134217728) (b:=134217728) (u:=1425715) (v:=1330954) (by decide) RunSlice87x6.slice RunSlice87x7.slice)) (join (x:=newStarts (missingWord 1417710524 87) (missingWord 1417710524 86)) (off:=1073741824) (a:=134217728) (b:=209750972) (u:=2069659) (v:=8512733) (by decide) RunSlice87x8.slice (join (x:=newStarts (missingWord 1417710524 87) (missingWord 1417710524 86)) (off:=1207959552) (a:=134217728) (b:=75533244) (u:=8165351) (v:=347382) (by decide) RunSlice87x9.slice RunSlice87x10.slice))))
theorem exact_count:(classStarts 87).card=28939446:=by
  have h:=coverage_population (b:=1417710524) (r:=87) (by decide) (by decide) (by decide) (by decide)
  have e:=last_complete_starts (r:=86) (b:=1417710524) (by decide) (by decide) h
  rw [show 86+1=87 by decide,whole_boundary,total] at e
  exact e
#print axioms exact_count
end FourthKernel.RunStatistics.AdjacentMaskRow87
