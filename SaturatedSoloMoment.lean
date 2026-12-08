import SoloWindowCertificates
import FullWindowMoment
namespace FourthKernel.Moments
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWide PrimeFourthWindows

theorem answer_population {ss:List Shape} {k w total:ℕ} (pop:ones w (answerWord ss k w)=total):
    populationAt (answerWord ss k w) 0 w=total:=by
  have fit:answerWord ss k w<2^w:=by unfold answerWord;exact cap_fit _ _
  have eq:clippedAt (answerWord ss k w) 0 w=answerWord ss k w:=by
    simp only [clippedAt,capWord,Nat.shiftRight_eq_div_pow,pow_zero,Nat.div_one,Nat.div_eq_of_lt fit,if_true]
  simpa only [populationAt,eq] using pop

#print axioms answer_population
end FourthKernel.Moments

