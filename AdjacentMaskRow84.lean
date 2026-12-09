import LastOptionMasks
namespace FourthKernel.RunStatistics.AdjacentMaskRow84
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWindows PrimeFourthCover PrimeFourthWide FullCountInput
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000
def P:List (ℕ×ℕ):=[(2,0),(67,0)]
def C:List (ℕ×ℕ):=[(3,0),(68,0)]
def shapes:=optionShapes (P++C) 1140850688
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(1140850617,0)] shapes=true ∧ usable 1140850617 1140850688 shapes P=true ∧ usable 1140850617 1140850688 shapes C=true:=by decide +kernel
theorem population:ones 1140850688 (wideOptionMissing 1140850688 shapes C)=1045638562:=by decide +kernel
theorem starts:ones 1140850688 (newStarts (wideOptionMissing 1140850688 shapes C) (wideOptionMissing 1140850688 shapes P))=80625765:=by decide +kernel
theorem exact_count:(classStarts 84).card=80625765:=by
  have pc:options 83=P:=by decide +kernel
  have cc:options 84=C:=by decide +kernel
  have e:=wide_counted_option_pair (r:=83) (b:=1140850688) (by decide) (by decide) (by decide) cert.1 cert.2.1 (pc ▸ cert.2.2.1) (cc ▸ cert.2.2.2) (by rw [show 83+1=84 by decide,cc,population];decide +kernel)
  simpa only [show 83+1=84 by decide,cc,pc,starts] using e
#print axioms exact_count
end FourthKernel.RunStatistics.AdjacentMaskRow84
