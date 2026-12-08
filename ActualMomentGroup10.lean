import ActualResidueValue
import MixedMoment161
import MixedMoment162
import MomentResidues10
import MomentResidues11
import MomentResidues12
import MomentResidues13
import MomentResidues14
import MomentResidues15
import MomentResidues45
import MomentResidues46
import MomentResidues47
import MomentResidues9
namespace FourthKernel.Moments.ActualMomentGroup10
open FourthKernel.Tail
theorem value142:valueMoment 142=1774193238024431864:=actual_value 142 7392471753256561 1774193238024431864 (by decide) FourthKernel.Moments.Row45.residue142 (by decide +kernel)
theorem value143:valueMoment 143=2209056234159879258:=actual_value 143 9204400894926072 2209056234159879258 (by decide) FourthKernel.Moments.Row46.residue143 (by decide +kernel)
theorem value144:valueMoment 144=2737307233222320048:=actual_value 144 11405446714579963 2737307233222320048 (by decide) FourthKernel.Moments.Row47.residue144 (by decide +kernel)
theorem value154:valueMoment 154=42847116614214:=actual_value 154 178529334863 42847116614214 (by decide) FourthKernel.Moments.Row9.residue154 (by decide +kernel)
theorem value155:valueMoment 155=33231823887180:=actual_value 155 138465630869 33231823887180 (by decide) FourthKernel.Moments.Row10.residue155 (by decide +kernel)
theorem value156:valueMoment 156=36362792963028:=actual_value 156 151511308860 36362792963028 (by decide) FourthKernel.Moments.Row11.residue156 (by decide +kernel)
theorem value157:valueMoment 157=46119548636002:=actual_value 157 192164405346 46119548636002 (by decide) FourthKernel.Moments.Row12.residue157 (by decide +kernel)
theorem value158:valueMoment 158=63185477806248:=actual_value 158 263272368655 63185477806248 (by decide) FourthKernel.Moments.Row13.residue158 (by decide +kernel)
theorem value159:valueMoment 159=90064639965252:=actual_value 159 375268779691 90064639965252 (by decide) FourthKernel.Moments.Row14.residue159 (by decide +kernel)
theorem value160:valueMoment 160=131222703548480:=actual_value 160 546760587348 131222703548480 (by decide) FourthKernel.Moments.Row15.residue160 (by decide +kernel)
theorem value161:valueMoment 161=193276620806787:=actual_value 161 805318421698 193276620806787 (by decide) FourthKernel.Moments.MixedRows.residue161 (by decide +kernel)
theorem value162:valueMoment 162=286176296438046:=actual_value 162 1192400213247 286176296438046 (by decide) FourthKernel.Moments.MixedRows.residue162 (by decide +kernel)
theorem subtotal:([valueMoment 142,valueMoment 143,valueMoment 144,valueMoment 154,valueMoment 155,valueMoment 156,valueMoment 157,valueMoment 158,valueMoment 159,valueMoment 160,valueMoment 161,valueMoment 162]:List ℕ).sum=6721479192427296407:=by
  rw [value142,value143,value144,value154,value155,value156,value157,value158,value159,value160,value161,value162]
  decide
#print axioms subtotal
end FourthKernel.Moments.ActualMomentGroup10
