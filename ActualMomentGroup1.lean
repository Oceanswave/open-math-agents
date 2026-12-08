import ActualResidueValue
import MixedMoment12
import MixedMoment13
import MixedMoment14
import MixedMoment15
import MixedMoment16
import MixedMoment17
import MixedMoment18
import MixedMoment19
import MixedMoment20
import MixedMoment21
import MixedMoment22
import MixedMoment23
namespace FourthKernel.Moments.ActualMomentGroup1
open FourthKernel.Tail
theorem value12:valueMoment 12=21390030044592:=actual_value 12 89125105983 21390030044592 (by decide) FourthKernel.Moments.MixedRows.residue12 (by decide +kernel)
theorem value13:valueMoment 13=28127830254370:=actual_value 13 117199268364 28127830254370 (by decide) FourthKernel.Moments.MixedRows.residue13 (by decide +kernel)
theorem value14:valueMoment 14=39490137365006:=actual_value 14 164542207413 39490137365006 (by decide) FourthKernel.Moments.MixedRows.residue14 (by decide +kernel)
theorem value15:valueMoment 15=57344868154440:=actual_value 15 238936909288 57344868154440 (by decide) FourthKernel.Moments.MixedRows.residue15 (by decide +kernel)
theorem value16:valueMoment 16=84454408790768:=actual_value 16 351893315882 84454408790768 (by decide) FourthKernel.Moments.MixedRows.residue16 (by decide +kernel)
theorem value17:valueMoment 17=125453009338583:=actual_value 17 522720801731 125453009338583 (by decide) FourthKernel.Moments.MixedRows.residue17 (by decide +kernel)
theorem value18:valueMoment 18=186993193725378:=actual_value 18 779138215620 186993193725378 (by decide) FourthKernel.Moments.MixedRows.residue18 (by decide +kernel)
theorem value19:valueMoment 19=278409594143053:=actual_value 19 1160039857406 278409594143053 (by decide) FourthKernel.Moments.MixedRows.residue19 (by decide +kernel)
theorem value20:valueMoment 20=411931634010360:=actual_value 20 1716381657584 411931634010360 (by decide) FourthKernel.Moments.MixedRows.residue20 (by decide +kernel)
theorem value21:valueMoment 21=587676280419054:=actual_value 21 2448650983111 587676280419054 (by decide) FourthKernel.Moments.MixedRows.residue21 (by decide +kernel)
theorem value22:valueMoment 22=712561365160556:=actual_value 22 2969005488620 712561365160556 (by decide) FourthKernel.Moments.MixedRows.residue22 (by decide +kernel)
theorem value23:valueMoment 23=503012923585576:=actual_value 23 2095887032644 503012923585576 (by decide) FourthKernel.Moments.MixedRows.residue23 (by decide +kernel)
theorem subtotal:([valueMoment 12,valueMoment 13,valueMoment 14,valueMoment 15,valueMoment 16,valueMoment 17,valueMoment 18,valueMoment 19,valueMoment 20,valueMoment 21,valueMoment 22,valueMoment 23]:List ℕ).sum=3036845274991736:=by
  rw [value12,value13,value14,value15,value16,value17,value18,value19,value20,value21,value22,value23]
  decide
#print axioms subtotal
end FourthKernel.Moments.ActualMomentGroup1
