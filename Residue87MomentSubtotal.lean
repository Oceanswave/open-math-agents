import Residue86MomentSubtotal
import CrossActualMoment87
namespace FourthKernel.Moments.Residue87Subtotal
open FourthKernel.Tail
theorem value87:valueMoment 87=26367519363954440220:=actual_value 87 109864663934383888 26367519363954440220 (by decide) CrossFastResult.residue87 (by decide +kernel)
theorem value232:valueMoment 232=26367519505494003424:=by
  have h:=moments_five (r:=87) (by decide) (by decide)
  rw [value87,cardinal_for_moment 87 (by decide)] at h
  exact h.trans (by decide +kernel)
def added:List ℕ:=[87,232]
def residues:List ℕ:=Residue86Subtotal.residues++added
theorem size:residues.Nodup ∧ residues.length=240:=by decide +kernel
theorem subtotal:(residues.map valueMoment).sum=2386687627650683993061:=by
  rw [residues,List.map_append,List.sum_append,Residue86Subtotal.subtotal]
  change 2333952588781235549417+([valueMoment 87,valueMoment 232]:List ℕ).sum=_
  rw [value87,value232]
  decide
#print axioms size
#print axioms subtotal
end FourthKernel.Moments.Residue87Subtotal
