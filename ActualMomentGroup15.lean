import ActualResidueValue
import MomentResidues10
import MomentResidues11
import MomentResidues12
import MomentResidues13
import MomentResidues50
import MomentResidues51
import MomentResidues9
namespace FourthKernel.Moments.ActualMomentGroup15
open FourthKernel.Tail
theorem value211:valueMoment 211=5087160621858718250:=actual_value 211 21196502410241401 5087160621858718250 (by decide) FourthKernel.Moments.Row50.residue211 (by decide +kernel)
theorem value212:valueMoment 212=6216832945159854620:=actual_value 212 25903470403967979 6216832945159854620 (by decide) FourthKernel.Moments.Row51.residue212 (by decide +kernel)
theorem value235:valueMoment 235=42847156718205:=actual_value 235 178529334863 42847156718205 (by decide) FourthKernel.Moments.Row9.residue235 (by decide +kernel)
theorem value236:valueMoment 236=33231861763104:=actual_value 236 138465630869 33231861763104 (by decide) FourthKernel.Moments.Row10.residue236 (by decide +kernel)
theorem value237:valueMoment 237=36362833897431:=actual_value 237 151511308860 36362833897431 (by decide) FourthKernel.Moments.Row11.residue237 (by decide +kernel)
theorem value238:valueMoment 238=46119595767148:=actual_value 238 192164405346 46119595767148 (by decide) FourthKernel.Moments.Row12.residue238 (by decide +kernel)
theorem value239:valueMoment 239=63185533854684:=actual_value 239 263272368655 63185533854684 (by decide) FourthKernel.Moments.Row13.residue239 (by decide +kernel)
theorem subtotal:([valueMoment 211,valueMoment 212,valueMoment 235,valueMoment 236,valueMoment 237,valueMoment 238,valueMoment 239]:List ℕ).sum=11304215314000573442:=by
  rw [value211,value212,value235,value236,value237,value238,value239]
  decide
#print axioms subtotal
end FourthKernel.Moments.ActualMomentGroup15
