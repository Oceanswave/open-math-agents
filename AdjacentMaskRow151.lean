import AdjacentOptionMasks
namespace FourthKernel.RunStatistics.AdjacentMaskRow151
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWindows PrimeFourthCover PrimeFourthWide FullCountInput
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000
def P:List (ℕ×ℕ):=[(5,2),(53,0),(69,0)]
def C:List (ℕ×ℕ):=[(6,2),(54,0),(70,0)]
def shapes:=optionShapes (P++C) 352321536
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(352320453,0)] shapes=true ∧ usable 352320453 352321536 shapes P=true ∧ usable 352320453 352321536 shapes C=true:=by decide +kernel
theorem population:ones 352321536 (optionMissing 352321536 shapes C)=93082930:=by decide +kernel
theorem starts:ones 352321536 (newStarts (optionMissing 352321536 shapes C) (optionMissing 352321536 shapes P))=13443377:=by decide +kernel
theorem exact_count:(classStarts 151).card=13443377:=by
  have pc:options 150=P:=by decide +kernel
  have cc:options 151=C:=by decide +kernel
  have e:=counted_option_pair (r:=150) (b:=352321536) (by decide) (by decide) (by decide) cert.1 cert.2.1 (pc ▸ cert.2.2.1) (cc ▸ cert.2.2.2) (by rw [show 150+1=151 by decide,cc,population];decide +kernel)
  simpa only [show 150+1=151 by decide,cc,pc,starts] using e
#print axioms exact_count
end FourthKernel.RunStatistics.AdjacentMaskRow151
