import ActualResidueValue
import MixedMoment0
import MixedMoment1
import MixedMoment10
import MixedMoment11
import MixedMoment2
import MixedMoment3
import MixedMoment4
import MixedMoment5
import MixedMoment6
import MixedMoment7
import MixedMoment8
import MixedMoment9
namespace FourthKernel.Moments.ActualMomentGroup0
open FourthKernel.Tail
theorem value0:valueMoment 0=90064707638160:=actual_value 0 375269615159 90064707638160 (by decide) FourthKernel.Moments.MixedRows.residue0 (by decide +kernel)
theorem value1:valueMoment 1=131221773297570:=actual_value 1 546757384506 131221773297570 (by decide) FourthKernel.Moments.MixedRows.residue1 (by decide +kernel)
theorem value2:valueMoment 2=193244343083074:=actual_value 2 805184752518 193244343083074 (by decide) FourthKernel.Moments.MixedRows.residue2 (by decide +kernel)
theorem value3:valueMoment 3=285676288657071:=actual_value 3 1190317850523 285676288657071 (by decide) FourthKernel.Moments.MixedRows.residue3 (by decide +kernel)
theorem value4:valueMoment 4=420729113703784:=actual_value 4 1753037943321 420729113703784 (by decide) FourthKernel.Moments.MixedRows.residue4 (by decide +kernel)
theorem value5:valueMoment 5=597116213618225:=actual_value 5 2487984179025 597116213618225 (by decide) FourthKernel.Moments.MixedRows.residue5 (by decide +kernel)
theorem value6:valueMoment 6=713597588122398:=actual_value 6 2973323229790 713597588122398 (by decide) FourthKernel.Moments.MixedRows.residue6 (by decide +kernel)
theorem value7:valueMoment 7=472651607204953:=actual_value 7 1969381653999 472651607204953 (by decide) FourthKernel.Moments.MixedRows.residue7 (by decide +kernel)
theorem value8:valueMoment 8=101257850370168:=actual_value 8 421907689191 101257850370168 (by decide) FourthKernel.Moments.MixedRows.residue8 (by decide +kernel)
theorem value9:valueMoment 9=27313025596725:=actual_value 9 113804259050 27313025596725 (by decide) FourthKernel.Moments.MixedRows.residue9 (by decide +kernel)
theorem value10:valueMoment 10=18672387757390:=actual_value 10 77801601643 18672387757390 (by decide) FourthKernel.Moments.MixedRows.residue10 (by decide +kernel)
theorem value11:valueMoment 11=18222804994341:=actual_value 11 75928338342 18222804994341 (by decide) FourthKernel.Moments.MixedRows.residue11 (by decide +kernel)
theorem subtotal:([valueMoment 0,valueMoment 1,valueMoment 2,valueMoment 3,valueMoment 4,valueMoment 5,valueMoment 6,valueMoment 7,valueMoment 8,valueMoment 9,valueMoment 10,valueMoment 11]:List ℕ).sum=3069767704043859:=by
  rw [value0,value1,value2,value3,value4,value5,value6,value7,value8,value9,value10,value11]
  decide
#print axioms subtotal
end FourthKernel.Moments.ActualMomentGroup0
