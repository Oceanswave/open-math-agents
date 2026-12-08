import ActualResidueValue
import MomentResidues32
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
namespace FourthKernel.Moments.ActualMomentGroup4
open FourthKernel.Tail
theorem value48:valueMoment 48=62973427133485584:=actual_value 48 262389275157505 62973427133485584 (by decide) FourthKernel.Moments.Row32.residue48 (by decide +kernel)
theorem value49:valueMoment 49=84045252748714527:=actual_value 49 350188547733992 84045252748714527 (by decide) FourthKernel.Moments.Row33.residue49 (by decide +kernel)
theorem value50:valueMoment 50=111515690853446790:=actual_value 50 464648705557646 111515690853446790 (by decide) FourthKernel.Moments.Row34.residue50 (by decide +kernel)
theorem value51:valueMoment 51=147230570947144836:=actual_value 51 613460704857656 147230570947144836 (by decide) FourthKernel.Moments.Row35.residue51 (by decide +kernel)
theorem value52:valueMoment 52=193573808023426524:=actual_value 52 806557524752307 193573808023426524 (by decide) FourthKernel.Moments.Row36.residue52 (by decide +kernel)
theorem value53:valueMoment 53=253331070446771057:=actual_value 53 1055546116740642 253331070446771057 (by decide) FourthKernel.Moments.Row37.residue53 (by decide +kernel)
theorem value54:valueMoment 54=329675809313545548:=actual_value 54 1373649193707370 329675809313545548 (by decide) FourthKernel.Moments.Row38.residue54 (by decide +kernel)
theorem value55:valueMoment 55=426523299361353770:=actual_value 55 1777180400372529 426523299361353770 (by decide) FourthKernel.Moments.Row39.residue55 (by decide +kernel)
theorem value56:valueMoment 56=548504154802992576:=actual_value 56 2285433962601856 548504154802992576 (by decide) FourthKernel.Moments.Row40.residue56 (by decide +kernel)
theorem value57:valueMoment 57=701286480468395529:=actual_value 57 2922026983828874 701286480468395529 (by decide) FourthKernel.Moments.Row41.residue57 (by decide +kernel)
theorem value58:valueMoment 58=891548209877038890:=actual_value 58 3714784187025853 891548209877038890 (by decide) FourthKernel.Moments.Row42.residue58 (by decide +kernel)
theorem value59:valueMoment 59=1127208592646948324:=actual_value 59 4696702445573643 1127208592646948324 (by decide) FourthKernel.Moments.Row43.residue59 (by decide +kernel)
theorem subtotal:([valueMoment 48,valueMoment 49,valueMoment 50,valueMoment 51,valueMoment 52,valueMoment 53,valueMoment 54,valueMoment 55,valueMoment 56,valueMoment 57,valueMoment 58,valueMoment 59]:List ℕ).sum=4877416366623263955:=by
  rw [value48,value49,value50,value51,value52,value53,value54,value55,value56,value57,value58,value59]
  decide
#print axioms subtotal
end FourthKernel.Moments.ActualMomentGroup4
