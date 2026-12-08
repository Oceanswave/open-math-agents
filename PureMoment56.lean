import PureCase56
import CertifiedIndexMoment
namespace FourthKernel.Moments.Large56
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide Pure56 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 60000000 in
theorem weighted_word:weightedPopulation 28 185226912 (answerWord steps 56 185226912)=11444636751427442:=by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue72:indexMoment 72=68347562534815774:=by
  have e:=pure_index_moment (r:=72) (b:=448818961) (k:=56) (h:=0) (K:=75) (E:=28) Pure56.base (by decide) steps
    185226912 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail56
  rw [show 448818961-Pure56.base 56=185226912 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue72

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue217:indexMoment 217=68347563273670225:=by
  have e:=pure_index_moment (r:=217) (b:=448818961) (k:=56) (h:=2) (K:=75) (E:=28) Pure56.base (by decide) steps
    185226912 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail56
  rw [show 448818961-Pure56.base 56=185226912 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue217
end FourthKernel.Moments.Large56
