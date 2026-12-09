import LastOptionMasks
namespace FourthKernel.RunStatistics.AdjacentMaskRow88
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWindows PrimeFourthCover PrimeFourthWide FullCountInput
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000
def P:List (ℕ×ℕ):=[(6,0),(71,0)]
def C:List (ℕ×ℕ):=[(7,0),(72,0)]
def shapes:=optionShapes (P++C) 721420288
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(721418041,0)] shapes=true ∧ usable 721418041 721420288 shapes P=true ∧ usable 721418041 721420288 shapes C=true:=by decide +kernel
theorem population:ones 721420288 (wideOptionMissing 721420288 shapes C)=3034186:=by decide +kernel
theorem starts:ones 721420288 (newStarts (wideOptionMissing 721420288 shapes C) (wideOptionMissing 721420288 shapes P))=862526:=by decide +kernel
theorem exact_count:(classStarts 88).card=862526:=by
  have pc:options 87=P:=by decide +kernel
  have cc:options 88=C:=by decide +kernel
  have e:=wide_counted_option_pair (r:=87) (b:=721420288) (by decide) (by decide) (by decide) cert.1 cert.2.1 (pc ▸ cert.2.2.1) (cc ▸ cert.2.2.2) (by rw [show 87+1=88 by decide,cc,population];decide +kernel)
  simpa only [show 87+1=88 by decide,cc,pc,starts] using e
#print axioms exact_count
end FourthKernel.RunStatistics.AdjacentMaskRow88
