import PureCase8
import CertifiedIndexMoment
namespace FourthKernel.Moments.Large8
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide Pure8 FourthKernel.Tail
set_option maxRecDepth 40000 in
set_option maxHeartbeats 60000000 in
theorem weighted_word:weightedPopulation 24 15967518 (answerWord steps 8 15967518)=126903340620800:=by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue89:indexMoment 89=584199468652:=by
  have e:=pure_index_moment (r:=89) (b:=15976560) (k:=8) (h:=0) (K:=75) (E:=24) Pure8.base (by decide) steps
    15967518 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (fun _ a c => PrimeFourthCover.Eight.all_eight a c)
  rw [show 15976560-Pure8.base 8=15967518 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue89

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue153:indexMoment 153=584200966865:=by
  have e:=pure_index_moment (r:=153) (b:=15976560) (k:=8) (h:=2) (K:=75) (E:=24) Pure8.base (by decide) steps
    15967518 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (fun _ a c => PrimeFourthCover.Eight.all_eight a c)
  rw [show 15976560-Pure8.base 8=15967518 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue153

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem residue234:indexMoment 234=584200966865:=by
  have e:=pure_index_moment (r:=234) (b:=15976560) (k:=8) (h:=2) (K:=75) (E:=24) Pure8.base (by decide) steps
    15967518 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (fun _ a c => PrimeFourthCover.Eight.all_eight a c)
  rw [show 15976560-Pure8.base 8=15967518 by decide +kernel,population.property,weighted_word] at e
  exact e
#print axioms residue234
end FourthKernel.Moments.Large8
