import ActualResidueValue
import MomentResidues20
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
namespace FourthKernel.Moments.ActualMomentGroup3
open FourthKernel.Tail
theorem value36:valueMoment 36=961218582290916:=actual_value 36 4005077008066 961218582290916 (by decide) FourthKernel.Moments.Row20.residue36 (by decide +kernel)
theorem value37:valueMoment 37=1436645880122916:=actual_value 37 5986023974115 1436645880122916 (by decide) FourthKernel.Moments.Row21.residue37 (by decide +kernel)
theorem value38:valueMoment 38=2127775742056432:=actual_value 38 8865731599613 2127775742056432 (by decide) FourthKernel.Moments.Row22.residue38 (by decide +kernel)
theorem value39:valueMoment 39=3128926035168279:=actual_value 39 13037190991978 3128926035168279 (by decide) FourthKernel.Moments.Row23.residue39 (by decide +kernel)
theorem value40:valueMoment 40=4550542228356280:=actual_value 40 18960591601115 4550542228356280 (by decide) FourthKernel.Moments.Row24.residue40 (by decide +kernel)
theorem value41:valueMoment 41=6541430830653147:=actual_value 41 27255960543084 6541430830653147 (by decide) FourthKernel.Moments.Row25.residue41 (by decide +kernel)
theorem value42:valueMoment 42=9309423626475906:=actual_value 42 38789263579722 9309423626475906 (by decide) FourthKernel.Moments.Row26.residue42 (by decide +kernel)
theorem value43:valueMoment 43=13116525242901089:=actual_value 43 54652186650517 13116525242901089 (by decide) FourthKernel.Moments.Row27.residue43 (by decide +kernel)
theorem value44:valueMoment 44=18289124322947544:=actual_value 44 76204682428017 18289124322947544 (by decide) FourthKernel.Moments.Row28.residue44 (by decide +kernel)
theorem value45:valueMoment 45=25258654633739880:=actual_value 45 105244391600234 25258654633739880 (by decide) FourthKernel.Moments.Row29.residue45 (by decide +kernel)
theorem value46:valueMoment 46=34555165633878906:=actual_value 46 143979853569557 34555165633878906 (by decide) FourthKernel.Moments.Row30.residue46 (by decide +kernel)
theorem value47:valueMoment 47=46837842799071103:=actual_value 47 195157674475657 46837842799071103 (by decide) FourthKernel.Moments.Row31.residue47 (by decide +kernel)
theorem subtotal:([valueMoment 36,valueMoment 37,valueMoment 38,valueMoment 39,valueMoment 40,valueMoment 41,valueMoment 42,valueMoment 43,valueMoment 44,valueMoment 45,valueMoment 46,valueMoment 47]:List ℕ).sum=166113275557662398:=by
  rw [value36,value37,value38,value39,value40,value41,value42,value43,value44,value45,value46,value47]
  decide
#print axioms subtotal
end FourthKernel.Moments.ActualMomentGroup3
