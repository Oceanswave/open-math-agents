import ActualResidueValue
import MomentResidues33
import MomentResidues34
import MomentResidues35
import MomentResidues36
import MomentResidues37
import MomentResidues38
import MomentResidues39
import MomentResidues40
import MomentResidues41
import MomentResidues42
import MomentResidues43
import MomentResidues44
namespace FourthKernel.Moments.ActualMomentGroup9
open FourthKernel.Tail
theorem value130:valueMoment 130=84045254885389470:=actual_value 130 350188547733992 84045254885389470 (by decide) FourthKernel.Moments.Row33.residue130 (by decide +kernel)
theorem value131:valueMoment 131=111515693315217825:=actual_value 131 464648705557646 111515693315217825 (by decide) FourthKernel.Moments.Row34.residue131 (by decide +kernel)
theorem value132:valueMoment 132=147230573776280112:=actual_value 132 613460704857656 147230573776280112 (by decide) FourthKernel.Moments.Row35.residue132 (by decide +kernel)
theorem value133:valueMoment 133=193573811267901531:=actual_value 133 806557524752307 193573811267901531 (by decide) FourthKernel.Moments.Row36.residue133 (by decide +kernel)
theorem value134:valueMoment 134=253331074159042286:=actual_value 134 1055546116740642 253331074159042286 (by decide) FourthKernel.Moments.Row37.residue134 (by decide +kernel)
theorem value135:valueMoment 135=329675813549210670:=actual_value 135 1373649193707370 329675813549210670 (by decide) FourthKernel.Moments.Row38.residue135 (by decide +kernel)
theorem value136:valueMoment 136=426523304180039072:=actual_value 136 1777180400372529 426523304180039072 (by decide) FourthKernel.Moments.Row39.residue136 (by decide +kernel)
theorem value137:valueMoment 137=548504160268391112:=actual_value 137 2285433962601856 548504160268391112 (by decide) FourthKernel.Moments.Row40.residue137 (by decide +kernel)
theorem value138:valueMoment 138=701286486649215306:=actual_value 138 2922026983828874 701286486649215306 (by decide) FourthKernel.Moments.Row41.residue138 (by decide +kernel)
theorem value139:valueMoment 139=891548216846996955:=actual_value 139 3714784187025853 891548216846996955 (by decide) FourthKernel.Moments.Row42.residue139 (by decide +kernel)
theorem value140:valueMoment 140=1127208600485104160:=actual_value 140 4696702445573643 1127208600485104160 (by decide) FourthKernel.Moments.Row43.residue140 (by decide +kernel)
theorem value141:valueMoment 141=1417772552726447526:=actual_value 141 5907385572594472 1417772552726447526 (by decide) FourthKernel.Moments.Row44.residue141 (by decide +kernel)
theorem subtotal:([valueMoment 130,valueMoment 131,valueMoment 132,valueMoment 133,valueMoment 134,valueMoment 135,valueMoment 136,valueMoment 137,valueMoment 138,valueMoment 139,valueMoment 140,valueMoment 141]:List ℕ).sum=6232215542109236025:=by
  rw [value130,value131,value132,value133,value134,value135,value136,value137,value138,value139,value140,value141]
  decide
#print axioms subtotal
end FourthKernel.Moments.ActualMomentGroup9
