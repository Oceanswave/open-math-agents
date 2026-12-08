import AdjacentOptionMasks
namespace FourthKernel.RunStatistics.AdjacentMaskRow147
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWindows PrimeFourthCover PrimeFourthWide FullCountInput
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000
def P:List (ℕ×ℕ):=[(1,2),(49,0),(65,0)]
def C:List (ℕ×ℕ):=[(2,2),(50,0),(66,0)]
def shapes:=optionShapes (P++C) 234881024
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(234881012,0)] shapes=true ∧ usable 234881012 234881024 shapes P=true ∧ usable 234881012 234881024 shapes C=true:=by decide +kernel
theorem population:ones 234881024 (optionMissing 234881024 shapes C)=205687352:=by decide +kernel
theorem starts:ones 234881024 (newStarts (optionMissing 234881024 shapes C) (optionMissing 234881024 shapes P))=20190640:=by decide +kernel
theorem exact_count:(classStarts 147).card=20190640:=by
  have pc:options 146=P:=by decide +kernel
  have cc:options 147=C:=by decide +kernel
  have e:=counted_option_pair (r:=146) (b:=234881024) (by decide) (by decide) (by decide) cert.1 cert.2.1 (pc ▸ cert.2.2.1) (cc ▸ cert.2.2.2) (by rw [show 146+1=147 by decide,cc,population];decide +kernel)
  simpa only [show 146+1=147 by decide,cc,pc,starts] using e
#print axioms exact_count
end FourthKernel.RunStatistics.AdjacentMaskRow147
