import ExpandedMomentSubtotal
import PureMoment62
import CrossActualMoment81
import CrossActualMoment82
import CrossActualMoment83
namespace FourthKernel.Moments.CrossSubtotal
open FourthKernel.Tail
theorem value78:valueMoment 78=48695089637105331924:=actual_value 78 202896206614365400 48695089637105331924 (by decide) Large62.residue78 (by decide +kernel)
theorem value81:valueMoment 81=80916445086624724365:=actual_value 81 337151854250604441 80916445086624724365 (by decide) CrossFastResult.residue81 (by decide +kernel)
theorem value82:valueMoment 82=95341580601264278474:=actual_value 82 397256585534204588 95341580601264278474 (by decide) CrossFastResult.residue82 (by decide +kernel)
theorem value83:valueMoment 83=112059555861635543497:=actual_value 83 466914815756110718 112059555861635543497 (by decide) CrossFastResult.residue83 (by decide +kernel)
theorem value223:valueMoment 223=48695090035003056360:=actual_value 223 202896207887638117 48695090035003056360 (by decide) Large62.residue223 (by decide +kernel)
theorem value226:valueMoment 226=80916445599585053182:=by
  have h:=moments_five (r:=81) (by decide) (by decide)
  rw [value81,cardinal_for_moment 81 (by decide)] at h
  exact h.trans (by decide +kernel)
theorem value227:valueMoment 227=95341581158087277293:=by
  have h:=moments_five (r:=82) (by decide) (by decide)
  rw [value82,cardinal_for_moment 82 (by decide)] at h
  exact h.trans (by decide +kernel)
theorem value228:valueMoment 228=112059556465317556068:=by
  have h:=moments_five (r:=83) (by decide) (by decide)
  rw [value83,cardinal_for_moment 83 (by decide)] at h
  exact h.trans (by decide +kernel)
def added:List ℕ:=[78,81,82,83,223,226,227,228]
def residues:List ℕ:=Expanded.residues++added
theorem size:residues.Nodup ∧ residues.length=223:=by decide +kernel
theorem subtotal:(residues.map valueMoment).sum=1188223919558781690113:=by
  rw [residues,List.map_append,List.sum_append,Expanded.subtotal]
  change 514198575114158868950+([valueMoment 78,valueMoment 81,valueMoment 82,valueMoment 83,valueMoment 223,valueMoment 226,valueMoment 227,valueMoment 228]:List ℕ).sum=_
  rw [value78,value81,value82,value83,value223,value226,value227,value228]
  decide
#print axioms size
#print axioms subtotal
end FourthKernel.Moments.CrossSubtotal
