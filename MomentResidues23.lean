import MomentKernel23
import CompactRow23
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row23.al PrimeFourthUniversal.Compact.Row23.valid PrimeFourthUniversal.Compact.Row23.fits from CompactRow23
namespace FourthKernel.Moments.Row23
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue39:indexMoment 39=13037190991978:=by
  have enough (offset:ℕ):23 < (terminal [(guard 23 7595736,0)] (build 23 7595736)).length ∧
      7595736+offset≤base 23+offset+(slot (terminal [(guard 23 7595736,0)] (build 23 7595736)) 23).1:=
    ⟨PrimeFourthUniversal.Compact.Row23.fits.1,by have z:=PrimeFourthUniversal.Compact.Row23.fits.2;omega⟩
  have e:=pure_index_moment (r:=39) (b:=7595736) (k:=23) (h:=0) (K:=75) (E:=23)
    base (by decide) (build 23 7595736) (guard 23 7595736) PrimeFourthUniversal.Compact.Row23.al PrimeFourthUniversal.Compact.Row23.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper23
  rw [PrimeFourthUniversal.Compact.Row23.pop.property,weighted_word] at e
  exact e
#print axioms residue39

set_option maxRecDepth 16000 in
theorem residue120:indexMoment 120=13037190991978:=by
  have enough (offset:ℕ):23 < (terminal [(guard 23 7595736,0)] (build 23 7595736)).length ∧
      7595736+offset≤base 23+offset+(slot (terminal [(guard 23 7595736,0)] (build 23 7595736)) 23).1:=
    ⟨PrimeFourthUniversal.Compact.Row23.fits.1,by have z:=PrimeFourthUniversal.Compact.Row23.fits.2;omega⟩
  have e:=pure_index_moment (r:=120) (b:=7595736) (k:=23) (h:=0) (K:=75) (E:=23)
    base (by decide) (build 23 7595736) (guard 23 7595736) PrimeFourthUniversal.Compact.Row23.al PrimeFourthUniversal.Compact.Row23.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper23
  rw [PrimeFourthUniversal.Compact.Row23.pop.property,weighted_word] at e
  exact e
#print axioms residue120

set_option maxRecDepth 16000 in
theorem residue184:indexMoment 184=13037201099341:=by
  have enough (offset:ℕ):23 < (terminal [(guard 23 7595736,0)] (build 23 7595736)).length ∧
      7595736+offset≤base 23+offset+(slot (terminal [(guard 23 7595736,0)] (build 23 7595736)) 23).1:=
    ⟨PrimeFourthUniversal.Compact.Row23.fits.1,by have z:=PrimeFourthUniversal.Compact.Row23.fits.2;omega⟩
  have e:=pure_index_moment (r:=184) (b:=7595736) (k:=23) (h:=2) (K:=75) (E:=23)
    base (by decide) (build 23 7595736) (guard 23 7595736) PrimeFourthUniversal.Compact.Row23.al PrimeFourthUniversal.Compact.Row23.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper23
  rw [PrimeFourthUniversal.Compact.Row23.pop.property,weighted_word] at e
  exact e
#print axioms residue184
end FourthKernel.Moments.Row23
