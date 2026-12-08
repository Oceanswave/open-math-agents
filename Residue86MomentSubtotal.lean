import Residue85MomentSubtotal
import CrossActualMoment86
namespace FourthKernel.Moments.Residue86Subtotal
open FourthKernel.Tail
theorem value86:valueMoment 86=156926036175492321686:=actual_value 86 653858483678902056 156926036175492321686 (by decide) CrossFastResult.residue86 (by decide +kernel)
theorem value231:valueMoment 231=156926036848136423013:=by
  have h:=moments_five (r:=86) (by decide) (by decide)
  rw [value86,cardinal_for_moment 86 (by decide)] at h
  exact h.trans (by decide +kernel)
def added:List ℕ:=[86,231]
def residues:List ℕ:=Residue85Subtotal.residues++added
theorem size:residues.Nodup ∧ residues.length=238:=by decide +kernel
theorem subtotal:(residues.map valueMoment).sum=2333952588781235549417:=by
  rw [residues,List.map_append,List.sum_append,Residue85Subtotal.subtotal]
  change 2020100515757606804718+([valueMoment 86,valueMoment 231]:List ℕ).sum=_
  rw [value86,value231]
  decide
#print axioms size
#print axioms subtotal
end FourthKernel.Moments.Residue86Subtotal
