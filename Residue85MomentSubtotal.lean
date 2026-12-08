import Residue151MomentSubtotal
import CrossActualMoment85
namespace FourthKernel.Moments.Residue85Subtotal
open FourthKernel.Tail
theorem value85:valueMoment 85=152750784804107675075:=actual_value 85 636461602952379273 152750784804107675075 (by decide) CrossFastResult.residue85 (by decide +kernel)
theorem value230:valueMoment 230=152750785506583040150:=by
  have h:=moments_five (r:=85) (by decide) (by decide)
  rw [value85,cardinal_for_moment 85 (by decide)] at h
  exact h.trans (by decide +kernel)
def added:List ℕ:=[85,230]
def residues:List ℕ:=Residue151Subtotal.residues++added
theorem size:residues.Nodup ∧ residues.length=236:=by decide +kernel
theorem subtotal:(residues.map valueMoment).sum=2020100515757606804718:=by
  rw [residues,List.map_append,List.sum_append,Residue151Subtotal.subtotal]
  change 1714598945446916089493+([valueMoment 85,valueMoment 230]:List ℕ).sum=_
  rw [value85,value230]
  decide
#print axioms size
#print axioms subtotal
end FourthKernel.Moments.Residue85Subtotal
