import CrossMomentSubtotal
import CrossActualMoment88
namespace FourthKernel.Moments.SevenSubtotal
open FourthKernel.Tail
theorem value88:valueMoment 88=5338559870425888:=actual_value 88 22243998347573 5338559870425888 (by decide) CrossFastResult.residue88 (by decide +kernel)
theorem value233:valueMoment 233=5338561766792844:=by
  have h:=moments_five (r:=88) (by decide) (by decide)
  rw [value88,cardinal_for_moment 88 (by decide)] at h
  exact h.trans (by decide +kernel)
def added:List ℕ:=[88,233]
def residues:List ℕ:=CrossSubtotal.residues++added
theorem size:residues.Nodup ∧ residues.length=225:=by decide +kernel
theorem subtotal:(residues.map valueMoment).sum=1188234596680418908845:=by
  rw [residues,List.map_append,List.sum_append,CrossSubtotal.subtotal]
  change 1188223919558781690113+([valueMoment 88,valueMoment 233]:List ℕ).sum=_
  rw [value88,value233]
  decide
#print axioms size
#print axioms subtotal
end FourthKernel.Moments.SevenSubtotal
