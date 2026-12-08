import Residue84MomentSubtotal
import MarkedMoment150
namespace FourthKernel.Moments.Residue150Subtotal
open FourthKernel.Tail
theorem value150:valueMoment 150=8199877738694053950:=actual_value 150 34166157089648765 8199877738694053950 (by decide) MarkedRows.residue150 (by decide +kernel)
def added:List ℕ:=[150]
def residues:List ℕ:=Residue84Subtotal.residues++added
theorem size:residues.Nodup ∧ residues.length=232:=by decide +kernel
theorem subtotal:(residues.map valueMoment).sum=1711808088718738422791:=by
  rw [residues,List.map_append,List.sum_append,Residue84Subtotal.subtotal]
  change 1703608210980044368841+([valueMoment 150]:List ℕ).sum=_
  rw [value150]
  decide
#print axioms size
#print axioms subtotal
end FourthKernel.Moments.Residue150Subtotal
