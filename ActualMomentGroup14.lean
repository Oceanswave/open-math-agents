import ActualResidueValue
import MomentResidues38
import MomentResidues39
import MomentResidues40
import MomentResidues41
import MomentResidues42
import MomentResidues43
import MomentResidues44
import MomentResidues45
import MomentResidues46
import MomentResidues47
import MomentResidues48
import MomentResidues49
namespace FourthKernel.Moments.ActualMomentGroup14
open FourthKernel.Tail
theorem value199:valueMoment 199=329675841996147436:=actual_value 199 1373649298291695 329675841996147436 (by decide) FourthKernel.Moments.Row38.residue199 (by decide +kernel)
theorem value200:valueMoment 200=426523336542568160:=actual_value 200 1777180519352414 426523336542568160 (by decide) FourthKernel.Moments.Row39.residue200 (by decide +kernel)
theorem value201:valueMoment 201=548504196974278218:=actual_value 201 2285434097549969 548504196974278218 (by decide) FourthKernel.Moments.Row40.residue201 (by decide +kernel)
theorem value202:valueMoment 202=701286528159906798:=actual_value 202 2922027136441709 701286528159906798 (by decide) FourthKernel.Moments.Row41.residue202 (by decide +kernel)
theorem value203:valueMoment 203=891548263657580161:=actual_value 203 3714784359123584 891548263657580161 (by decide) FourthKernel.Moments.Row42.residue203 (by decide +kernel)
theorem value204:valueMoment 204=1127208653126546472:=actual_value 204 4696702639108356 1127208653126546472 (by decide) FourthKernel.Moments.Row43.residue204 (by decide +kernel)
theorem value205:valueMoment 205=1417772611770797040:=actual_value 205 5907385789669285 1417772611770797040 (by decide) FourthKernel.Moments.Row44.residue205 (by decide +kernel)
theorem value206:valueMoment 206=1774193304081575684:=actual_value 206 7392471996113706 1774193304081575684 (by decide) FourthKernel.Moments.Row45.residue206 (by decide +kernel)
theorem value207:valueMoment 207=2209056307876148136:=actual_value 207 9204401165941765 2209056307876148136 (by decide) FourthKernel.Moments.Row46.residue207 (by decide +kernel)
theorem value208:valueMoment 208=2737307315287474432:=actual_value 208 11405447016290088 2737307315287474432 (by decide) FourthKernel.Moments.Row47.residue208 (by decide +kernel)
theorem value209:valueMoment 209=3377446870094002079:=actual_value 209 14072695146123438 3377446870094002079 (by decide) FourthKernel.Moments.Row48.residue209 (by decide +kernel)
theorem value210:valueMoment 210=4151725733696673690:=actual_value 210 17298857061151938 4151725733696673690 (by decide) FourthKernel.Moments.Row49.residue210 (by decide +kernel)
theorem subtotal:([valueMoment 199,valueMoment 200,valueMoment 201,valueMoment 202,valueMoment 203,valueMoment 204,valueMoment 205,valueMoment 206,valueMoment 207,valueMoment 208,valueMoment 209,valueMoment 210]:List ℕ).sum=19692248963263698306:=by
  rw [value199,value200,value201,value202,value203,value204,value205,value206,value207,value208,value209,value210]
  decide
#print axioms subtotal
end FourthKernel.Moments.ActualMomentGroup14
