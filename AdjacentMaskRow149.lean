import AdjacentOptionMasks
namespace FourthKernel.RunStatistics.AdjacentMaskRow149
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWindows PrimeFourthCover PrimeFourthWide FullCountInput
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000
def P:List (ℕ×ℕ):=[(3,2),(51,0),(67,0)]
def C:List (ℕ×ℕ):=[(4,2),(52,0),(68,0)]
def shapes:=optionShapes (P++C) 285212672
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(285212480,0)] shapes=true ∧ usable 285212480 285212672 shapes P=true ∧ usable 285212480 285212672 shapes C=true:=by decide +kernel
theorem population:ones 285212672 (optionMissing 285212672 shapes C)=249169768:=by decide +kernel
theorem starts:ones 285212672 (newStarts (optionMissing 285212672 shapes C) (optionMissing 285212672 shapes P))=23990833:=by decide +kernel
theorem exact_count:(classStarts 149).card=23990833:=by
  have pc:options 148=P:=by decide +kernel
  have cc:options 149=C:=by decide +kernel
  have e:=counted_option_pair (r:=148) (b:=285212672) (by decide) (by decide) (by decide) cert.1 cert.2.1 (pc ▸ cert.2.2.1) (cc ▸ cert.2.2.2) (by rw [show 148+1=149 by decide,cc,population];decide +kernel)
  simpa only [show 148+1=149 by decide,cc,pc,starts] using e
#print axioms exact_count
end FourthKernel.RunStatistics.AdjacentMaskRow149
