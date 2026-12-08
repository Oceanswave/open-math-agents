import ActualResidueValue
import MomentResidues14
import MomentResidues15
import MomentResidues16
import MomentResidues17
import MomentResidues18
import MomentResidues19
import MomentResidues20
import MomentResidues21
import MomentResidues22
import MomentResidues23
import MomentResidues24
import MomentResidues25
namespace FourthKernel.Moments.ActualMomentGroup12
open FourthKernel.Tail
theorem value175:valueMoment 175=90064653332740:=actual_value 175 375268779691 90064653332740 (by decide) FourthKernel.Moments.Row14.residue175 (by decide +kernel)
theorem value176:valueMoment 176=131222719806976:=actual_value 176 546760587348 131222719806976 (by decide) FourthKernel.Moments.Row15.residue176 (by decide +kernel)
theorem value177:valueMoment 177=193276640643396:=actual_value 177 805318421700 193276640643396 (by decide) FourthKernel.Moments.Row16.residue177 (by decide +kernel)
theorem value178:valueMoment 178=286177593383718:=actual_value 178 1192405516237 286177593383718 (by decide) FourthKernel.Moments.Row17.residue178 (by decide +kernel)
theorem value179:valueMoment 179=425936676302834:=actual_value 179 1774734770690 425936676302834 (by decide) FourthKernel.Moments.Row18.residue179 (by decide +kernel)
theorem value180:valueMoment 180=638302111115820:=actual_value 180 2659590427978 638302111115820 (by decide) FourthKernel.Moments.Row19.residue180 (by decide +kernel)
theorem value181:valueMoment 181=961220324567143:=actual_value 181 4005082583349 961220324567143 (by decide) FourthKernel.Moments.Row20.residue181 (by decide +kernel)
theorem value182:valueMoment 182=1436648014166020:=actual_value 182 5986030803052 1436648014166020 (by decide) FourthKernel.Moments.Row21.residue182 (by decide +kernel)
theorem value183:valueMoment 183=2127778343197038:=actual_value 183 8865739923262 2127778343197038 (by decide) FourthKernel.Moments.Row22.residue183 (by decide +kernel)
theorem value184:valueMoment 184=3128929193719512:=actual_value 184 13037201099341 3128929193719512 (by decide) FourthKernel.Moments.Row23.residue184 (by decide +kernel)
theorem value185:valueMoment 185=4550546042242515:=actual_value 185 18960603805550 4550546042242515 (by decide) FourthKernel.Moments.Row24.residue185 (by decide +kernel)
theorem value186:valueMoment 186=6541435408595634:=actual_value 186 27255975192499 6541435408595634 (by decide) FourthKernel.Moments.Row25.residue186 (by decide +kernel)
theorem subtotal:([valueMoment 175,valueMoment 176,valueMoment 177,valueMoment 178,valueMoment 179,valueMoment 180,valueMoment 181,valueMoment 182,valueMoment 183,valueMoment 184,valueMoment 185,valueMoment 186]:List ℕ).sum=20511537721073346:=by
  rw [value175,value176,value177,value178,value179,value180,value181,value182,value183,value184,value185,value186]
  decide
#print axioms subtotal
end FourthKernel.Moments.ActualMomentGroup12
