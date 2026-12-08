import SevenMomentSubtotal
import PureMoment63
import PureMoment64
namespace FourthKernel.Moments.PureTailSubtotal
open FourthKernel.Tail
theorem value79:valueMoment 79=57830445498590220442:=actual_value 79 240960189349080246 57830445498590220442 (by decide) Large63.residue79 (by decide +kernel)
theorem value80:valueMoment 80=68496703754323624000:=actual_value 80 285402932057979168 68496703754323624000 (by decide) Large64.residue80 (by decide +kernel)
theorem value224:valueMoment 224=57830445932221244880:=actual_value 224 240960190736699523 57830445932221244880 (by decide) Large63.residue224 (by decide +kernel)
theorem value225:valueMoment 225=68496704226265997190:=actual_value 225 285402933568194761 68496704226265997190 (by decide) Large64.residue225 (by decide +kernel)
def added:List ℕ:=[79,80,224,225]
def residues:List ℕ:=SevenSubtotal.residues++added
theorem size:residues.Nodup ∧ residues.length=229:=by decide +kernel
theorem subtotal:(residues.map valueMoment).sum=1440888896091819995357:=by
  rw [residues,List.map_append,List.sum_append,SevenSubtotal.subtotal]
  change 1188234596680418908845+([valueMoment 79,valueMoment 80,valueMoment 224,valueMoment 225]:List ℕ).sum=_
  rw [value79,value80,value224,value225]
  decide
#print axioms size
#print axioms subtotal
end FourthKernel.Moments.PureTailSubtotal
