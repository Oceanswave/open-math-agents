import PureCase52
import CertifiedIndexMoment
namespace FourthKernel.Moments.Large52
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide Pure52 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 60000000 in
theorem weighted_word:weightedPopulation 28 177180822 (answerWord steps 52 177180822)=12730312192722732:=by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue68:indexMoment 68=31583611895244154:=by
  have e:=pure_index_moment (r:=68) (b:=352017101) (k:=52) (h:=0) (K:=75) (E:=28) Pure52.base (by decide) steps
    177180822 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail52
  rw [show 352017101-Pure52.base 52=177180822 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue68

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue213:indexMoment 213=31583612397442725:=by
  have e:=pure_index_moment (r:=213) (b:=352017101) (k:=52) (h:=2) (K:=75) (E:=28) Pure52.base (by decide) steps
    177180822 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) PrimeFourthCover.tail52
  rw [show 352017101-Pure52.base 52=177180822 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue213
end FourthKernel.Moments.Large52
