import Residue150MomentSubtotal
import MarkedMoment152
namespace FourthKernel.Moments.Residue152Subtotal
open FourthKernel.Tail
theorem value152:valueMoment 152=5332413818656592:=actual_value 152 22218388989456 5332413818656592 (by decide) MarkedRows.residue152 (by decide +kernel)
def added:List ℕ:=[152]
def residues:List ℕ:=Residue150Subtotal.residues++added
theorem size:residues.Nodup ∧ residues.length=233:=by decide +kernel
theorem subtotal:(residues.map valueMoment).sum=1711813421132557079383:=by
  rw [residues,List.map_append,List.sum_append,Residue150Subtotal.subtotal]
  change 1711808088718738422791+([valueMoment 152]:List ℕ).sum=_
  rw [value152]
  decide
#print axioms size
#print axioms subtotal
end FourthKernel.Moments.Residue152Subtotal
