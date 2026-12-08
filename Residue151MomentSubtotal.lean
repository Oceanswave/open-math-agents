import Residue152MomentSubtotal
import MarkedMoment151
namespace FourthKernel.Moments.Residue151Subtotal
open FourthKernel.Tail
theorem value151:valueMoment 151=2785524314359010110:=actual_value 151 11606351251264532 2785524314359010110 (by decide) MarkedRows.residue151 (by decide +kernel)
def added:List ℕ:=[151]
def residues:List ℕ:=Residue152Subtotal.residues++added
theorem size:residues.Nodup ∧ residues.length=234:=by decide +kernel
theorem subtotal:(residues.map valueMoment).sum=1714598945446916089493:=by
  rw [residues,List.map_append,List.sum_append,Residue152Subtotal.subtotal]
  change 1711813421132557079383+([valueMoment 151]:List ℕ).sum=_
  rw [value151]
  decide
#print axioms size
#print axioms subtotal
end FourthKernel.Moments.Residue151Subtotal
