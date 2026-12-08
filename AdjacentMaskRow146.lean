import AdjacentOptionMasks
namespace FourthKernel.RunStatistics.AdjacentMaskRow146
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWindows PrimeFourthCover PrimeFourthWide FullCountInput
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000
def P:List (ℕ×ℕ):=[(0,2),(48,0),(64,0)]
def C:List (ℕ×ℕ):=[(1,2),(49,0),(65,0)]
def shapes:=optionShapes (P++C) 218103808
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(218103806,0)] shapes=true ∧ usable 218103806 218103808 shapes P=true ∧ usable 218103806 218103808 shapes C=true:=by decide +kernel
theorem population:ones 218103808 (optionMissing 218103808 shapes C)=185810429:=by decide +kernel
theorem starts:ones 218103808 (newStarts (optionMissing 218103808 shapes C) (optionMissing 218103808 shapes P))=18524638:=by decide +kernel
theorem exact_count:(classStarts 146).card=18524638:=by
  have pc:options 145=P:=by decide +kernel
  have cc:options 146=C:=by decide +kernel
  have e:=counted_option_pair (r:=145) (b:=218103808) (by decide) (by decide) (by decide) cert.1 cert.2.1 (pc ▸ cert.2.2.1) (cc ▸ cert.2.2.2) (by rw [show 145+1=146 by decide,cc,population];decide +kernel)
  simpa only [show 145+1=146 by decide,cc,pc,starts] using e
#print axioms exact_count
end FourthKernel.RunStatistics.AdjacentMaskRow146
