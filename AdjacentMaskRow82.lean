import LastOptionMasks
namespace FourthKernel.RunStatistics.AdjacentMaskRow82
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWindows PrimeFourthCover PrimeFourthWide FullCountInput
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000
def P:List (ℕ×ℕ):=[(0,0),(65,0)]
def C:List (ℕ×ℕ):=[(1,0),(66,0)]
def shapes:=optionShapes (P++C) 973078528
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(973078528,0)] shapes=true ∧ usable 973078528 973078528 shapes P=true ∧ usable 973078528 973078528 shapes C=true:=by decide +kernel
theorem population:ones 973078528 (wideOptionMissing 973078528 shapes C)=890916797:=by decide +kernel
theorem starts:ones 973078528 (newStarts (wideOptionMissing 973078528 shapes C) (wideOptionMissing 973078528 shapes P))=70784259:=by decide +kernel
theorem exact_count:(classStarts 82).card=70784259:=by
  have pc:options 81=P:=by decide +kernel
  have cc:options 82=C:=by decide +kernel
  have e:=wide_counted_option_pair (r:=81) (b:=973078528) (by decide) (by decide) (by decide) cert.1 cert.2.1 (pc ▸ cert.2.2.1) (cc ▸ cert.2.2.2) (by rw [show 81+1=82 by decide,cc,population];decide +kernel)
  simpa only [show 81+1=82 by decide,cc,pc,starts] using e
#print axioms exact_count
end FourthKernel.RunStatistics.AdjacentMaskRow82
