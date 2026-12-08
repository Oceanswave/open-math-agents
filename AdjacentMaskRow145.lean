import AdjacentOptionMasks
namespace FourthKernel.RunStatistics.AdjacentMaskRow145
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWindows PrimeFourthCover PrimeFourthWide FullCountInput
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000
def P:List (ℕ×ℕ):=[(47,0),(63,0)]
def C:List (ℕ×ℕ):=[(0,2),(48,0),(64,0)]
def shapes:=optionShapes (P++C) 201326592
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(201326590,0)] shapes=true ∧ usable 201326590 201326592 shapes P=true ∧ usable 201326590 201326592 shapes C=true:=by decide +kernel
theorem population:ones 201326592 (optionMissing 201326592 shapes C)=167580748:=by decide +kernel
theorem starts:ones 201326592 (newStarts (optionMissing 201326592 shapes C) (optionMissing 201326592 shapes P))=17007760:=by decide +kernel
theorem exact_count:(classStarts 145).card=17007760:=by
  have pc:options 144=P:=by decide +kernel
  have cc:options 145=C:=by decide +kernel
  have e:=counted_option_pair (r:=144) (b:=201326592) (by decide) (by decide) (by decide) cert.1 cert.2.1 (pc ▸ cert.2.2.1) (cc ▸ cert.2.2.2) (by rw [show 144+1=145 by decide,cc,population];decide +kernel)
  simpa only [show 144+1=145 by decide,cc,pc,starts] using e
#print axioms exact_count
end FourthKernel.RunStatistics.AdjacentMaskRow145
