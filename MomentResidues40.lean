import MomentKernel40
import CompactRow40
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row40.al PrimeFourthUniversal.Compact.Row40.valid PrimeFourthUniversal.Compact.Row40.fits from CompactRow40
namespace FourthKernel.Moments.Row40
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue56:indexMoment 56=2285433962601856:=by
  have enough (offset:ℕ):40 < (terminal [(guard 40 113359891,0)] (build 40 113359891)).length ∧
      113359891+offset≤base 40+offset+(slot (terminal [(guard 40 113359891,0)] (build 40 113359891)) 40).1:=
    ⟨PrimeFourthUniversal.Compact.Row40.fits.1,by have z:=PrimeFourthUniversal.Compact.Row40.fits.2;omega⟩
  have e:=pure_index_moment (r:=56) (b:=113359891) (k:=40) (h:=0) (K:=75) (E:=27)
    base (by decide) (build 40 113359891) (guard 40 113359891) PrimeFourthUniversal.Compact.Row40.al PrimeFourthUniversal.Compact.Row40.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper40
  rw [PrimeFourthUniversal.Compact.Row40.pop.property,weighted_word] at e
  exact e
#print axioms residue56

set_option maxRecDepth 16000 in
theorem residue137:indexMoment 137=2285433962601856:=by
  have enough (offset:ℕ):40 < (terminal [(guard 40 113359891,0)] (build 40 113359891)).length ∧
      113359891+offset≤base 40+offset+(slot (terminal [(guard 40 113359891,0)] (build 40 113359891)) 40).1:=
    ⟨PrimeFourthUniversal.Compact.Row40.fits.1,by have z:=PrimeFourthUniversal.Compact.Row40.fits.2;omega⟩
  have e:=pure_index_moment (r:=137) (b:=113359891) (k:=40) (h:=0) (K:=75) (E:=27)
    base (by decide) (build 40 113359891) (guard 40 113359891) PrimeFourthUniversal.Compact.Row40.al PrimeFourthUniversal.Compact.Row40.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper40
  rw [PrimeFourthUniversal.Compact.Row40.pop.property,weighted_word] at e
  exact e
#print axioms residue137

set_option maxRecDepth 16000 in
theorem residue201:indexMoment 201=2285434097549969:=by
  have enough (offset:ℕ):40 < (terminal [(guard 40 113359891,0)] (build 40 113359891)).length ∧
      113359891+offset≤base 40+offset+(slot (terminal [(guard 40 113359891,0)] (build 40 113359891)) 40).1:=
    ⟨PrimeFourthUniversal.Compact.Row40.fits.1,by have z:=PrimeFourthUniversal.Compact.Row40.fits.2;omega⟩
  have e:=pure_index_moment (r:=201) (b:=113359891) (k:=40) (h:=2) (K:=75) (E:=27)
    base (by decide) (build 40 113359891) (guard 40 113359891) PrimeFourthUniversal.Compact.Row40.al PrimeFourthUniversal.Compact.Row40.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper40
  rw [PrimeFourthUniversal.Compact.Row40.pop.property,weighted_word] at e
  exact e
#print axioms residue201
end FourthKernel.Moments.Row40
