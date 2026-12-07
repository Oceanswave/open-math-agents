import Fast152
import ExtraSeed
import TailCount
namespace PrimeFourthCover
open Finset
open scoped Classical
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000
theorem missed152 : missed 152=3034126 := by
  refine finish_residue (r:=152) (b:=473062584) (z:=3034126) (by decide) (by decide) values55 c55 ?_
  rw [←R152.low]
  apply congrArg Finset.card
  ext q
  simp only [mem_filter,mem_range]
  constructor
  · rintro ⟨lo,n⟩
    refine ⟨?_,n⟩
    by_contra! high
    exact n (Extra.top152 high lo.le)
  · rintro ⟨lo,n⟩
    exact ⟨by omega,n⟩
end PrimeFourthCover
