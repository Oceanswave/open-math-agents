import ActualResidueValue
import MomentResidues26
import MomentResidues27
import MomentResidues28
import MomentResidues29
import MomentResidues30
import MomentResidues31
import MomentResidues32
import MomentResidues33
import MomentResidues34
import MomentResidues35
import MomentResidues36
import MomentResidues37
namespace FourthKernel.Moments.ActualMomentGroup13
open FourthKernel.Tail
theorem value187:valueMoment 187=9309429092884645:=actual_value 187 38789281072229 9309429092884645 (by decide) FourthKernel.Moments.Row26.residue187 (by decide +kernel)
theorem value188:valueMoment 188=13116531736753580:=actual_value 188 54652207430844 13116531736753580 (by decide) FourthKernel.Moments.Row27.residue188 (by decide +kernel)
theorem value189:valueMoment 189=18289131996576912:=actual_value 189 76204706983630 18289131996576912 (by decide) FourthKernel.Moments.Row28.residue189 (by decide +kernel)
theorem value190:valueMoment 190=25258663657125500:=actual_value 190 105244420475067 25258663657125500 (by decide) FourthKernel.Moments.Row29.residue190 (by decide +kernel)
theorem value191:valueMoment 191=34555176193461403:=actual_value 191 143979887360220 34555176193461403 (by decide) FourthKernel.Moments.Row30.residue191 (by decide +kernel)
theorem value192:valueMoment 192=46837855098452352:=actual_value 192 195157713833676 46837855098452352 (by decide) FourthKernel.Moments.Row31.residue192 (by decide +kernel)
theorem value193:valueMoment 193=62973441400209960:=actual_value 193 262389320811022 62973441400209960 (by decide) FourthKernel.Moments.Row32.residue193 (by decide +kernel)
theorem value194:valueMoment 194=84045269235404530:=actual_value 194 350188600491399 84045269235404530 (by decide) FourthKernel.Moments.Row33.residue194 (by decide +kernel)
theorem value195:valueMoment 195=111515709848594295:=actual_value 195 464648766342117 111515709848594295 (by decide) FourthKernel.Moments.Row34.residue195 (by decide +kernel)
theorem value196:valueMoment 196=147230592776892968:=actual_value 196 613460774712849 147230592776892968 (by decide) FourthKernel.Moments.Row35.residue196 (by decide +kernel)
theorem value197:valueMoment 197=193573833057956533:=actual_value 197 806557604862802 193573833057956533 (by decide) FourthKernel.Moments.Row36.residue197 (by decide +kernel)
theorem value198:valueMoment 198=253331099090839818:=actual_value 198 1055546208401661 253331099090839818 (by decide) FourthKernel.Moments.Row37.residue198 (by decide +kernel)
theorem subtotal:([valueMoment 187,valueMoment 188,valueMoment 189,valueMoment 190,valueMoment 191,valueMoment 192,valueMoment 193,valueMoment 194,valueMoment 195,valueMoment 196,valueMoment 197,valueMoment 198]:List ℕ).sum=1000036733185152496:=by
  rw [value187,value188,value189,value190,value191,value192,value193,value194,value195,value196,value197,value198]
  decide
#print axioms subtotal
end FourthKernel.Moments.ActualMomentGroup13
