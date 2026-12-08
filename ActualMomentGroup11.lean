import ActualResidueValue
import MixedMoment163
import MixedMoment164
import MixedMoment165
import MixedMoment166
import MixedMoment167
import MixedMoment168
import MixedMoment169
import MixedMoment170
import MomentResidues10
import MomentResidues11
import MomentResidues12
import MomentResidues13
namespace FourthKernel.Moments.ActualMomentGroup11
open FourthKernel.Tail
theorem value163:valueMoment 163=425882174388562:=actual_value 163 1774507803077 425882174388562 (by decide) FourthKernel.Moments.MixedRows.residue163 (by decide +kernel)
theorem value164:valueMoment 164=637363086692064:=actual_value 164 2655677980478 637363086692064 (by decide) FourthKernel.Moments.MixedRows.residue164 (by decide +kernel)
theorem value165:valueMoment 165=950305027395960:=actual_value 165 3959602387777 950305027395960 (by decide) FourthKernel.Moments.MixedRows.residue165 (by decide +kernel)
theorem value166:valueMoment 166=1341669047085244:=actual_value 166 5590285481393 1341669047085244 (by decide) FourthKernel.Moments.MixedRows.residue166 (by decide +kernel)
theorem value167:valueMoment 167=1523348927286454:=actual_value 167 6347285012582 1523348927286454 (by decide) FourthKernel.Moments.MixedRows.residue167 (by decide +kernel)
theorem value168:valueMoment 168=834563011235136:=actual_value 168 3477344558510 834563011235136 (by decide) FourthKernel.Moments.MixedRows.residue168 (by decide +kernel)
theorem value169:valueMoment 169=138574351542754:=actual_value 169 577392604665 138574351542754 (by decide) FourthKernel.Moments.MixedRows.residue169 (by decide +kernel)
theorem value170:valueMoment 170=42847124535990:=actual_value 170 178529334863 42847124535990 (by decide) FourthKernel.Moments.MixedRows.residue170 (by decide +kernel)
theorem value171:valueMoment 171=33231831368844:=actual_value 171 138465630869 33231831368844 (by decide) FourthKernel.Moments.Row10.residue171 (by decide +kernel)
theorem value172:valueMoment 172=36362801048836:=actual_value 172 151511308860 36362801048836 (by decide) FourthKernel.Moments.Row11.residue172 (by decide +kernel)
theorem value173:valueMoment 173=46119557945858:=actual_value 173 192164405346 46119557945858 (by decide) FourthKernel.Moments.Row12.residue173 (by decide +kernel)
theorem value174:valueMoment 174=63185488877544:=actual_value 174 263272368655 63185488877544 (by decide) FourthKernel.Moments.Row13.residue174 (by decide +kernel)
theorem subtotal:([valueMoment 163,valueMoment 164,valueMoment 165,valueMoment 166,valueMoment 167,valueMoment 168,valueMoment 169,valueMoment 170,valueMoment 171,valueMoment 172,valueMoment 173,valueMoment 174]:List ℕ).sum=6073452429403246:=by
  rw [value163,value164,value165,value166,value167,value168,value169,value170,value171,value172,value173,value174]
  decide
#print axioms subtotal
end FourthKernel.Moments.ActualMomentGroup11
