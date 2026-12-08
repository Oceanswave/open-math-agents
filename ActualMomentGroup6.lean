import ActualResidueValue
import MixedMoment100
import MixedMoment101
import MixedMoment102
import MixedMoment103
import MixedMoment104
import MixedMoment105
import MixedMoment97
import MixedMoment98
import MixedMoment99
import MomentResidues13
import MomentResidues14
import MomentResidues15
namespace FourthKernel.Moments.ActualMomentGroup6
open FourthKernel.Tail
theorem value94:valueMoment 94=63185101382716:=actual_value 94 263270984746 63185101382716 (by decide) FourthKernel.Moments.Row13.residue94 (by decide +kernel)
theorem value95:valueMoment 95=90064185471190:=actual_value 95 375267108758 90064185471190 (by decide) FourthKernel.Moments.Row14.residue95 (by decide +kernel)
theorem value96:valueMoment 96=131222150760144:=actual_value 96 546758555039 131222150760144 (by decide) FourthKernel.Moments.Row15.residue96 (by decide +kernel)
theorem value97:valueMoment 97=193275946384945:=actual_value 97 805315942207 193275946384945 (by decide) FourthKernel.Moments.MixedRows.residue97 (by decide +kernel)
theorem value98:valueMoment 98=286175472853578:=actual_value 98 1192397185364 286175472853578 (by decide) FourthKernel.Moments.MixedRows.residue98 (by decide +kernel)
theorem value99:valueMoment 99=425881167655068:=actual_value 99 1774504101852 425881167655068 (by decide) FourthKernel.Moments.MixedRows.residue99 (by decide +kernel)
theorem value100:valueMoment 100=637361854806760:=actual_value 100 2655673451489 637361854806760 (by decide) FourthKernel.Moments.MixedRows.residue100 (by decide +kernel)
theorem value101:valueMoment 101=950303529485950:=actual_value 101 3959596880756 950303529485950 (by decide) FourthKernel.Moments.MixedRows.residue101 (by decide +kernel)
theorem value102:valueMoment 102=1341667305135744:=actual_value 102 5590279077168 1341667305135744 (by decide) FourthKernel.Moments.MixedRows.residue102 (by decide +kernel)
theorem value103:valueMoment 103=1523347219495800:=actual_value 103 6347278733941 1523347219495800 (by decide) FourthKernel.Moments.MixedRows.residue103 (by decide +kernel)
theorem value104:valueMoment 104=834561984135360:=actual_value 104 3477340782409 834561984135360 (by decide) FourthKernel.Moments.MixedRows.residue104 (by decide +kernel)
theorem value105:valueMoment 105=138573944595360:=actual_value 105 577391108536 138573944595360 (by decide) FourthKernel.Moments.MixedRows.residue105 (by decide +kernel)
theorem subtotal:([valueMoment 94,valueMoment 95,valueMoment 96,valueMoment 97,valueMoment 98,valueMoment 99,valueMoment 100,valueMoment 101,valueMoment 102,valueMoment 103,valueMoment 104,valueMoment 105]:List ℕ).sum=6615619862162615:=by
  rw [value94,value95,value96,value97,value98,value99,value100,value101,value102,value103,value104,value105]
  decide
#print axioms subtotal
end FourthKernel.Moments.ActualMomentGroup6
