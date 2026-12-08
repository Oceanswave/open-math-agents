import PureTailMomentSubtotal
import CrossActualMoment84
namespace FourthKernel.Moments.Residue84Subtotal
open FourthKernel.Tail
theorem value84:valueMoment 84=131359657117350135768:=actual_value 84 547331904289652069 131359657117350135768 (by decide) CrossFastResult.residue84 (by decide +kernel)
theorem value229:valueMoment 229=131359657770874237716:=by
  have h:=moments_five (r:=84) (by decide) (by decide)
  rw [value84,cardinal_for_moment 84 (by decide)] at h
  exact h.trans (by decide +kernel)
def added:List ℕ:=[84,229]
def residues:List ℕ:=PureTailSubtotal.residues++added
theorem size:residues.Nodup ∧ residues.length=231:=by decide +kernel
theorem subtotal:(residues.map valueMoment).sum=1703608210980044368841:=by
  rw [residues,List.map_append,List.sum_append,PureTailSubtotal.subtotal]
  change 1440888896091819995357+([valueMoment 84,valueMoment 229]:List ℕ).sum=_
  rw [value84,value229]
  decide
#print axioms size
#print axioms subtotal
end FourthKernel.Moments.Residue84Subtotal
