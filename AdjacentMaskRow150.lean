import AdjacentOptionMasks
namespace FourthKernel.RunStatistics.AdjacentMaskRow150
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWindows PrimeFourthCover PrimeFourthWide FullCountInput
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000
def P:List (ℕ×ℕ):=[(4,2),(52,0),(68,0)]
def C:List (ℕ×ℕ):=[(5,2),(53,0),(69,0)]
def shapes:=optionShapes (P++C) 318767104
theorem cert:compatible 75 Compact.base 1 inputs shapes=true ∧ validChain [(318766564,0)] shapes=true ∧ usable 318766564 318767104 shapes P=true ∧ usable 318766564 318767104 shapes C=true:=by decide +kernel
theorem population:ones 318767104 (optionMissing 318767104 shapes C)=247855669:=by decide +kernel
theorem starts:ones 318767104 (newStarts (optionMissing 318767104 shapes C) (optionMissing 318767104 shapes P))=24893461:=by decide +kernel
theorem exact_count:(classStarts 150).card=24893461:=by
  have pc:options 149=P:=by decide +kernel
  have cc:options 150=C:=by decide +kernel
  have e:=counted_option_pair (r:=149) (b:=318767104) (by decide) (by decide) (by decide) cert.1 cert.2.1 (pc ▸ cert.2.2.1) (cc ▸ cert.2.2.2) (by rw [show 149+1=150 by decide,cc,population];decide +kernel)
  simpa only [show 149+1=150 by decide,cc,pc,starts] using e
#print axioms exact_count
end FourthKernel.RunStatistics.AdjacentMaskRow150
