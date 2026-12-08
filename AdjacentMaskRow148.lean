import AdjacentOptionMasks
namespace FourthKernel.RunStatistics.AdjacentMaskRow148
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWindows PrimeFourthCover PrimeFourthWide FullCountInput
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000
def P:List (ℕ×ℕ):=[(2,2),(50,0),(66,0)]
def C:List (ℕ×ℕ):=[(3,2),(51,0),(67,0)]
def shapes:=optionShapes (P++C) 268435456
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(268435383,0)] shapes=true ∧ usable 268435383 268435456 shapes P=true ∧ usable 268435383 268435456 shapes C=true:=by decide +kernel
theorem population:ones 268435456 (optionMissing 268435456 shapes C)=227298024:=by decide +kernel
theorem starts:ones 268435456 (newStarts (optionMissing 268435456 shapes C) (optionMissing 268435456 shapes P))=22029147:=by decide +kernel
theorem exact_count:(classStarts 148).card=22029147:=by
  have pc:options 147=P:=by decide +kernel
  have cc:options 148=C:=by decide +kernel
  have e:=counted_option_pair (r:=147) (b:=268435456) (by decide) (by decide) (by decide) cert.1 cert.2.1 (pc ▸ cert.2.2.1) (cc ▸ cert.2.2.2) (by rw [show 147+1=148 by decide,cc,population];decide +kernel)
  simpa only [show 147+1=148 by decide,cc,pc,starts] using e
#print axioms exact_count
end FourthKernel.RunStatistics.AdjacentMaskRow148
