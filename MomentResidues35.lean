import MomentKernel35
import CompactRow35
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row35.al PrimeFourthUniversal.Compact.Row35.valid PrimeFourthUniversal.Compact.Row35.fits from CompactRow35
namespace FourthKernel.Moments.Row35
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue51:indexMoment 51=613460704857656:=by
  have enough (offset:ℕ):35 < (terminal [(guard 35 54658333,0)] (build 35 54658333)).length ∧
      54658333+offset≤base 35+offset+(slot (terminal [(guard 35 54658333,0)] (build 35 54658333)) 35).1:=
    ⟨PrimeFourthUniversal.Compact.Row35.fits.1,by have z:=PrimeFourthUniversal.Compact.Row35.fits.2;omega⟩
  have e:=pure_index_moment (r:=51) (b:=54658333) (k:=35) (h:=0) (K:=75) (E:=26)
    base (by decide) (build 35 54658333) (guard 35 54658333) PrimeFourthUniversal.Compact.Row35.al PrimeFourthUniversal.Compact.Row35.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper35
  rw [PrimeFourthUniversal.Compact.Row35.pop.property,weighted_word] at e
  exact e
#print axioms residue51

set_option maxRecDepth 16000 in
theorem residue132:indexMoment 132=613460704857656:=by
  have enough (offset:ℕ):35 < (terminal [(guard 35 54658333,0)] (build 35 54658333)).length ∧
      54658333+offset≤base 35+offset+(slot (terminal [(guard 35 54658333,0)] (build 35 54658333)) 35).1:=
    ⟨PrimeFourthUniversal.Compact.Row35.fits.1,by have z:=PrimeFourthUniversal.Compact.Row35.fits.2;omega⟩
  have e:=pure_index_moment (r:=132) (b:=54658333) (k:=35) (h:=0) (K:=75) (E:=26)
    base (by decide) (build 35 54658333) (guard 35 54658333) PrimeFourthUniversal.Compact.Row35.al PrimeFourthUniversal.Compact.Row35.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper35
  rw [PrimeFourthUniversal.Compact.Row35.pop.property,weighted_word] at e
  exact e
#print axioms residue132

set_option maxRecDepth 16000 in
theorem residue196:indexMoment 196=613460774712849:=by
  have enough (offset:ℕ):35 < (terminal [(guard 35 54658333,0)] (build 35 54658333)).length ∧
      54658333+offset≤base 35+offset+(slot (terminal [(guard 35 54658333,0)] (build 35 54658333)) 35).1:=
    ⟨PrimeFourthUniversal.Compact.Row35.fits.1,by have z:=PrimeFourthUniversal.Compact.Row35.fits.2;omega⟩
  have e:=pure_index_moment (r:=196) (b:=54658333) (k:=35) (h:=2) (K:=75) (E:=26)
    base (by decide) (build 35 54658333) (guard 35 54658333) PrimeFourthUniversal.Compact.Row35.al PrimeFourthUniversal.Compact.Row35.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper35
  rw [PrimeFourthUniversal.Compact.Row35.pop.property,weighted_word] at e
  exact e
#print axioms residue196
end FourthKernel.Moments.Row35
