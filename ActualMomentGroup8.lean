import ActualResidueValue
import MomentResidues21
import MomentResidues22
import MomentResidues23
import MomentResidues24
import MomentResidues25
import MomentResidues26
import MomentResidues27
import MomentResidues28
import MomentResidues29
import MomentResidues30
import MomentResidues31
import MomentResidues32
namespace FourthKernel.Moments.ActualMomentGroup8
open FourthKernel.Tail
theorem value118:valueMoment 118=1436646156694824:=actual_value 118 5986023974115 1436646156694824 (by decide) FourthKernel.Moments.Row21.residue118 (by decide +kernel)
theorem value119:valueMoment 119=2127776079164176:=actual_value 119 8865731599613 2127776079164176 (by decide) FourthKernel.Moments.Row22.residue119 (by decide +kernel)
theorem value120:valueMoment 120=3128926444516440:=actual_value 120 13037190991978 3128926444516440 (by decide) FourthKernel.Moments.Row23.residue120 (by decide +kernel)
theorem value121:valueMoment 121=4550542722635857:=actual_value 121 18960591601115 4550542722635857 (by decide) FourthKernel.Moments.Row24.residue121 (by decide +kernel)
theorem value122:valueMoment 122=6541431423954414:=actual_value 122 27255960543084 6541431423954414 (by decide) FourthKernel.Moments.Row25.residue122 (by decide +kernel)
theorem value123:valueMoment 123=9309424334922399:=actual_value 123 38789263579722 9309424334922399 (by decide) FourthKernel.Moments.Row26.residue123 (by decide +kernel)
theorem value124:valueMoment 124=13116526084504292:=actual_value 124 54652186650517 13116526084504292 (by decide) FourthKernel.Moments.Row27.residue124 (by decide +kernel)
theorem value125:valueMoment 125=18289125317449830:=actual_value 125 76204682428017 18289125317449830 (by decide) FourthKernel.Moments.Row28.residue125 (by decide +kernel)
theorem value126:valueMoment 126=25258655803170576:=actual_value 126 105244391600234 25258655803170576 (by decide) FourthKernel.Moments.Row29.residue126 (by decide +kernel)
theorem value127:valueMoment 127=34555167002400717:=actual_value 127 143979853569557 34555167002400717 (by decide) FourthKernel.Moments.Row30.residue127 (by decide +kernel)
theorem value128:valueMoment 128=46837844393070832:=actual_value 128 195157674475657 46837844393070832 (by decide) FourthKernel.Moments.Row31.residue128 (by decide +kernel)
theorem value129:valueMoment 129=62973428982452982:=actual_value 129 262389275157505 62973428982452982 (by decide) FourthKernel.Moments.Row32.residue129 (by decide +kernel)
theorem subtotal:([valueMoment 118,valueMoment 119,valueMoment 120,valueMoment 121,valueMoment 122,valueMoment 123,valueMoment 124,valueMoment 125,valueMoment 126,valueMoment 127,valueMoment 128,valueMoment 129]:List ℕ).sum=228125494744937339:=by
  rw [value118,value119,value120,value121,value122,value123,value124,value125,value126,value127,value128,value129]
  decide
#print axioms subtotal
end FourthKernel.Moments.ActualMomentGroup8
