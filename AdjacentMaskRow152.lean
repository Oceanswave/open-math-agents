import AdjacentOptionMasks
namespace FourthKernel.RunStatistics.AdjacentMaskRow152
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWindows PrimeFourthCover PrimeFourthWide FullCountInput
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000
def P:List (ℕ×ℕ):=[(6,2),(54,0),(70,0)]
def C:List (ℕ×ℕ):=[(7,2),(55,0),(71,0)]
def shapes:=optionShapes (P++C) 352321536
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(352319287,0)] shapes=true ∧ usable 352319287 352321536 shapes P=true ∧ usable 352319287 352321536 shapes C=true:=by decide +kernel
theorem population:ones 352321536 (optionMissing 352321536 shapes C)=3034126:=by decide +kernel
theorem starts:ones 352321536 (newStarts (optionMissing 352321536 shapes C) (optionMissing 352321536 shapes P))=862512:=by decide +kernel
theorem exact_count:(classStarts 152).card=862512:=by
  have pc:options 151=P:=by decide +kernel
  have cc:options 152=C:=by decide +kernel
  have e:=counted_option_pair (r:=151) (b:=352321536) (by decide) (by decide) (by decide) cert.1 cert.2.1 (pc ▸ cert.2.2.1) (cc ▸ cert.2.2.2) (by rw [show 151+1=152 by decide,cc,population];decide +kernel)
  simpa only [show 151+1=152 by decide,cc,pc,starts] using e
#print axioms exact_count
end FourthKernel.RunStatistics.AdjacentMaskRow152
