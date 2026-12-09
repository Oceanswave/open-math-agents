import SplitBoundaryWindows
namespace FourthKernel.RunStatistics.RunSlice85x2
open PrimeFourthWide PrimeFourthUniversal.Cross
set_option maxRecDepth 65000
set_option maxHeartbeats 180000000
theorem value:ones 134217728 (boundaryWindow 4 4 69 3 68 268435456 134217728)=805141:=by decide +kernel
theorem slice:populationAt (newStarts (missingWord 1140850688 84) (missingWord 1140850688 85)) 268435456 134217728=805141:=by
  rw [boundary_slice (K:=4) (j:=4) (k:=69) (J:=3) (H:=68) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),value]
#print axioms slice
end FourthKernel.RunStatistics.RunSlice85x2
