import ActualResidueValue
import MomentResidues10
import MomentResidues11
import MomentResidues12
import MomentResidues44
import MomentResidues45
import MomentResidues46
import MomentResidues47
import MomentResidues48
import MomentResidues49
import MomentResidues50
import MomentResidues51
import MomentResidues9
namespace FourthKernel.Moments.ActualMomentGroup5
open FourthKernel.Tail
theorem value60:valueMoment 60=1417772543934917640:=actual_value 60 5907385572594472 1417772543934917640 (by decide) FourthKernel.Moments.Row44.residue60 (by decide +kernel)
theorem value61:valueMoment 61=1774193228188717532:=actual_value 61 7392471753256561 1774193228188717532 (by decide) FourthKernel.Moments.Row45.residue61 (by decide +kernel)
theorem value62:valueMoment 62=2209056223183743732:=actual_value 62 9204400894926072 2209056223183743732 (by decide) FourthKernel.Moments.Row46.residue62 (by decide +kernel)
theorem value63:valueMoment 63=2737307221003060026:=actual_value 63 11405446714579963 2737307221003060026 (by decide) FourthKernel.Moments.Row47.residue63 (by decide +kernel)
theorem value64:valueMoment 64=3377446765356033296:=actual_value 64 14072694810961939 3377446765356033296 (by decide) FourthKernel.Moments.Row48.residue64 (by decide +kernel)
theorem value65:valueMoment 65=4151725617565101155:=actual_value 65 17298856689530907 4151725617565101155 (by decide) FourthKernel.Moments.Row49.residue65 (by decide +kernel)
theorem value66:valueMoment 66=5087160493301900088:=actual_value 66 21196501998859584 5087160493301900088 (by decide) FourthKernel.Moments.Row50.residue66 (by decide +kernel)
theorem value67:valueMoment 67=6216832803038570831:=actual_value 67 25903469949179872 6216832803038570831 (by decide) FourthKernel.Moments.Row51.residue67 (by decide +kernel)
theorem value90:valueMoment 90=42846847274370:=actual_value 90 178528344644 42846847274370 (by decide) FourthKernel.Moments.Row9.residue90 (by decide +kernel)
theorem value91:valueMoment 91=33231569511142:=actual_value 91 138464695664 33231569511142 (by decide) FourthKernel.Moments.Row10.residue91 (by decide +kernel)
theorem value92:valueMoment 92=36362518046092:=actual_value 92 151510298137 36362518046092 (by decide) FourthKernel.Moments.Row11.residue92 (by decide +kernel)
theorem value93:valueMoment 93=46119232101432:=actual_value 93 192163241617 46119232101432 (by decide) FourthKernel.Moments.Row12.residue93 (by decide +kernel)
theorem subtotal:([valueMoment 60,valueMoment 61,valueMoment 62,valueMoment 63,valueMoment 64,valueMoment 65,valueMoment 66,valueMoment 67,valueMoment 90,valueMoment 91,valueMoment 92,valueMoment 93]:List ℕ).sum=26971653455738977336:=by
  rw [value60,value61,value62,value63,value64,value65,value66,value67,value90,value91,value92,value93]
  decide
#print axioms subtotal
end FourthKernel.Moments.ActualMomentGroup5
