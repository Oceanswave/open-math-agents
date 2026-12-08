import ActualResidueValue
import MixedMoment24
import MixedMoment25
import MomentResidues10
import MomentResidues11
import MomentResidues12
import MomentResidues13
import MomentResidues14
import MomentResidues15
import MomentResidues16
import MomentResidues17
import MomentResidues18
import MomentResidues19
namespace FourthKernel.Moments.ActualMomentGroup2
open FourthKernel.Tail
theorem value24:valueMoment 24=131670596860248:=actual_value 24 548627412778 131670596860248 (by decide) FourthKernel.Moments.MixedRows.residue24 (by decide +kernel)
theorem value25:valueMoment 25=42844853194690:=actual_value 25 178520170071 42844853194690 (by decide) FourthKernel.Moments.MixedRows.residue25 (by decide +kernel)
theorem value26:valueMoment 26=33231539117012:=actual_value 26 138464695664 33231539117012 (by decide) FourthKernel.Moments.Row10.residue26 (by decide +kernel)
theorem value27:valueMoment 27=36362485197627:=actual_value 27 151510298137 36362485197627 (by decide) FourthKernel.Moments.Row11.residue27 (by decide +kernel)
theorem value28:valueMoment 28=46119194280272:=actual_value 28 192163241617 46119194280272 (by decide) FourthKernel.Moments.Row12.residue28 (by decide +kernel)
theorem value29:valueMoment 29=63185056405706:=actual_value 29 263270984746 63185056405706 (by decide) FourthKernel.Moments.Row13.residue29 (by decide +kernel)
theorem value30:valueMoment 30=90064131165900:=actual_value 30 375267108758 90064131165900 (by decide) FourthKernel.Moments.Row14.residue30 (by decide +kernel)
theorem value31:valueMoment 31=131222084710134:=actual_value 31 546758555039 131222084710134 (by decide) FourthKernel.Moments.Row15.residue31 (by decide +kernel)
theorem value32:valueMoment 32=193275865801552:=actual_value 32 805315942207 193275865801552 (by decide) FourthKernel.Moments.Row16.residue32 (by decide +kernel)
theorem value33:valueMoment 33=286176647152497:=actual_value 33 1192402488298 286176647152497 (by decide) FourthKernel.Moments.Row17.residue33 (by decide +kernel)
theorem value34:valueMoment 34=425935519399736:=actual_value 34 1774731068601 425935519399736 (by decide) FourthKernel.Moments.Row18.residue34 (by decide +kernel)
theorem value35:valueMoment 35=638300693057095:=actual_value 35 2659585890191 638300693057095 (by decide) FourthKernel.Moments.Row19.residue35 (by decide +kernel)
theorem subtotal:([valueMoment 24,valueMoment 25,valueMoment 26,valueMoment 27,valueMoment 28,valueMoment 29,valueMoment 30,valueMoment 31,valueMoment 32,valueMoment 33,valueMoment 34,valueMoment 35]:List ℕ).sum=2118388666342469:=by
  rw [value24,value25,value26,value27,value28,value29,value30,value31,value32,value33,value34,value35]
  decide
#print axioms subtotal
end FourthKernel.Moments.ActualMomentGroup2
