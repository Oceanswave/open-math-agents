import MomentKernel33
import CompactRow33
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row33.al PrimeFourthUniversal.Compact.Row33.valid PrimeFourthUniversal.Compact.Row33.fits from CompactRow33
namespace FourthKernel.Moments.Row33
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue49:indexMoment 49=350188547733992:=by
  have enough (offset:ℕ):33 < (terminal [(guard 33 39865172,0)] (build 33 39865172)).length ∧
      39865172+offset≤base 33+offset+(slot (terminal [(guard 33 39865172,0)] (build 33 39865172)) 33).1:=
    ⟨PrimeFourthUniversal.Compact.Row33.fits.1,by have z:=PrimeFourthUniversal.Compact.Row33.fits.2;omega⟩
  have e:=pure_index_moment (r:=49) (b:=39865172) (k:=33) (h:=0) (K:=75) (E:=25)
    base (by decide) (build 33 39865172) (guard 33 39865172) PrimeFourthUniversal.Compact.Row33.al PrimeFourthUniversal.Compact.Row33.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper33
  rw [PrimeFourthUniversal.Compact.Row33.pop.property,weighted_word] at e
  exact e
#print axioms residue49

set_option maxRecDepth 16000 in
theorem residue130:indexMoment 130=350188547733992:=by
  have enough (offset:ℕ):33 < (terminal [(guard 33 39865172,0)] (build 33 39865172)).length ∧
      39865172+offset≤base 33+offset+(slot (terminal [(guard 33 39865172,0)] (build 33 39865172)) 33).1:=
    ⟨PrimeFourthUniversal.Compact.Row33.fits.1,by have z:=PrimeFourthUniversal.Compact.Row33.fits.2;omega⟩
  have e:=pure_index_moment (r:=130) (b:=39865172) (k:=33) (h:=0) (K:=75) (E:=25)
    base (by decide) (build 33 39865172) (guard 33 39865172) PrimeFourthUniversal.Compact.Row33.al PrimeFourthUniversal.Compact.Row33.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper33
  rw [PrimeFourthUniversal.Compact.Row33.pop.property,weighted_word] at e
  exact e
#print axioms residue130

set_option maxRecDepth 16000 in
theorem residue194:indexMoment 194=350188600491399:=by
  have enough (offset:ℕ):33 < (terminal [(guard 33 39865172,0)] (build 33 39865172)).length ∧
      39865172+offset≤base 33+offset+(slot (terminal [(guard 33 39865172,0)] (build 33 39865172)) 33).1:=
    ⟨PrimeFourthUniversal.Compact.Row33.fits.1,by have z:=PrimeFourthUniversal.Compact.Row33.fits.2;omega⟩
  have e:=pure_index_moment (r:=194) (b:=39865172) (k:=33) (h:=2) (K:=75) (E:=25)
    base (by decide) (build 33 39865172) (guard 33 39865172) PrimeFourthUniversal.Compact.Row33.al PrimeFourthUniversal.Compact.Row33.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper33
  rw [PrimeFourthUniversal.Compact.Row33.pop.property,weighted_word] at e
  exact e
#print axioms residue194
end FourthKernel.Moments.Row33
