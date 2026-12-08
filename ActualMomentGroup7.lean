import ActualResidueValue
import MixedMoment106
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
import MomentResidues20
namespace FourthKernel.Moments.ActualMomentGroup7
open FourthKernel.Tail
theorem value106:valueMoment 106=42846855196114:=actual_value 106 178528344644 42846855196114 (by decide) FourthKernel.Moments.MixedRows.residue106 (by decide +kernel)
theorem value107:valueMoment 107=33231576992774:=actual_value 107 138464695664 33231576992774 (by decide) FourthKernel.Moments.Row10.residue107 (by decide +kernel)
theorem value108:valueMoment 108=36362526131868:=actual_value 108 151510298137 36362526131868 (by decide) FourthKernel.Moments.Row11.residue108 (by decide +kernel)
theorem value109:valueMoment 109=46119241411256:=actual_value 109 192163241617 46119241411256 (by decide) FourthKernel.Moments.Row12.residue109 (by decide +kernel)
theorem value110:valueMoment 110=63185112453980:=actual_value 110 263270984746 63185112453980 (by decide) FourthKernel.Moments.Row13.residue110 (by decide +kernel)
theorem value111:valueMoment 111=90064198838646:=actual_value 111 375267108758 90064198838646 (by decide) FourthKernel.Moments.Row14.residue111 (by decide +kernel)
theorem value112:valueMoment 112=131222167018608:=actual_value 112 546758555039 131222167018608 (by decide) FourthKernel.Moments.Row15.residue112 (by decide +kernel)
theorem value113:valueMoment 113=193275966220978:=actual_value 113 805315942207 193275966220978 (by decide) FourthKernel.Moments.Row16.residue113 (by decide +kernel)
theorem value114:valueMoment 114=286176769783986:=actual_value 114 1192402488298 286176769783986 (by decide) FourthKernel.Moments.Row17.residue114 (by decide +kernel)
theorem value115:valueMoment 115=425935669334300:=actual_value 115 1774731068601 425935669334300 (by decide) FourthKernel.Moments.Row18.residue115 (by decide +kernel)
theorem value116:valueMoment 116=638300876837428:=actual_value 116 2659585890191 638300876837428 (by decide) FourthKernel.Moments.Row19.residue116 (by decide +kernel)
theorem value117:valueMoment 117=961218808089837:=actual_value 117 4005077008066 961218808089837 (by decide) FourthKernel.Moments.Row20.residue117 (by decide +kernel)
theorem subtotal:([valueMoment 106,valueMoment 107,valueMoment 108,valueMoment 109,valueMoment 110,valueMoment 111,valueMoment 112,valueMoment 113,valueMoment 114,valueMoment 115,valueMoment 116,valueMoment 117]:List ℕ).sum=2947939768309775:=by
  rw [value106,value107,value108,value109,value110,value111,value112,value113,value114,value115,value116,value117]
  decide
#print axioms subtotal
end FourthKernel.Moments.ActualMomentGroup7
