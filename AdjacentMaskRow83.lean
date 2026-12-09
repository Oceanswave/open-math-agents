import LastOptionMasks
namespace FourthKernel.RunStatistics.AdjacentMaskRow83
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWindows PrimeFourthCover PrimeFourthWide FullCountInput
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000
def P:List (ℕ×ℕ):=[(1,0),(66,0)]
def C:List (ℕ×ℕ):=[(2,0),(67,0)]
def shapes:=optionShapes (P++C) 1056964608
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(1056964598,0)] shapes=true ∧ usable 1056964598 1056964608 shapes P=true ∧ usable 1056964598 1056964608 shapes C=true:=by decide +kernel
theorem population:ones 1056964608 (wideOptionMissing 1056964608 shapes C)=965891219:=by decide +kernel
theorem starts:ones 1056964608 (newStarts (wideOptionMissing 1056964608 shapes C) (wideOptionMissing 1056964608 shapes P))=75599472:=by decide +kernel
theorem exact_count:(classStarts 83).card=75599472:=by
  have pc:options 82=P:=by decide +kernel
  have cc:options 83=C:=by decide +kernel
  have e:=wide_counted_option_pair (r:=82) (b:=1056964608) (by decide) (by decide) (by decide) cert.1 cert.2.1 (pc ▸ cert.2.2.1) (cc ▸ cert.2.2.2) (by rw [show 82+1=83 by decide,cc,population];decide +kernel)
  simpa only [show 82+1=83 by decide,cc,pc,starts] using e
#print axioms exact_count
end FourthKernel.RunStatistics.AdjacentMaskRow83
