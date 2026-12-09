import LastOptionMasks
namespace FourthKernel.RunStatistics.AdjacentMaskRow81
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWindows PrimeFourthCover PrimeFourthWide FullCountInput
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000
def P:List (ℕ×ℕ):=[(64,0)]
def C:List (ℕ×ℕ):=[(0,0),(65,0)]
def shapes:=optionShapes (P++C) 905969664
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(905969664,0)] shapes=true ∧ usable 905969664 905969664 shapes P=true ∧ usable 905969664 905969664 shapes C=true:=by decide +kernel
theorem population:ones 905969664 (wideOptionMissing 905969664 shapes C)=820736525:=by decide +kernel
theorem starts:ones 905969664 (newStarts (wideOptionMissing 905969664 shapes C) (wideOptionMissing 905969664 shapes P))=66217004:=by decide +kernel
theorem exact_count:(classStarts 81).card=66217004:=by
  have pc:options 80=P:=by decide +kernel
  have cc:options 81=C:=by decide +kernel
  have e:=wide_counted_option_pair (r:=80) (b:=905969664) (by decide) (by decide) (by decide) cert.1 cert.2.1 (pc ▸ cert.2.2.1) (cc ▸ cert.2.2.2) (by rw [show 80+1=81 by decide,cc,population];decide +kernel)
  simpa only [show 80+1=81 by decide,cc,pc,starts] using e
#print axioms exact_count
end FourthKernel.RunStatistics.AdjacentMaskRow81
