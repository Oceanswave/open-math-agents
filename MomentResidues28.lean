import MomentKernel28
import CompactRow28
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row28.al PrimeFourthUniversal.Compact.Row28.valid PrimeFourthUniversal.Compact.Row28.fits from CompactRow28
namespace FourthKernel.Moments.Row28
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue44:indexMoment 44=76204682428017:=by
  have enough (offset:ℕ):28 < (terminal [(guard 28 16392152,0)] (build 28 16392152)).length ∧
      16392152+offset≤base 28+offset+(slot (terminal [(guard 28 16392152,0)] (build 28 16392152)) 28).1:=
    ⟨PrimeFourthUniversal.Compact.Row28.fits.1,by have z:=PrimeFourthUniversal.Compact.Row28.fits.2;omega⟩
  have e:=pure_index_moment (r:=44) (b:=16392152) (k:=28) (h:=0) (K:=75) (E:=24)
    base (by decide) (build 28 16392152) (guard 28 16392152) PrimeFourthUniversal.Compact.Row28.al PrimeFourthUniversal.Compact.Row28.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper28
  rw [PrimeFourthUniversal.Compact.Row28.pop.property,weighted_word] at e
  exact e
#print axioms residue44

set_option maxRecDepth 16000 in
theorem residue125:indexMoment 125=76204682428017:=by
  have enough (offset:ℕ):28 < (terminal [(guard 28 16392152,0)] (build 28 16392152)).length ∧
      16392152+offset≤base 28+offset+(slot (terminal [(guard 28 16392152,0)] (build 28 16392152)) 28).1:=
    ⟨PrimeFourthUniversal.Compact.Row28.fits.1,by have z:=PrimeFourthUniversal.Compact.Row28.fits.2;omega⟩
  have e:=pure_index_moment (r:=125) (b:=16392152) (k:=28) (h:=0) (K:=75) (E:=24)
    base (by decide) (build 28 16392152) (guard 28 16392152) PrimeFourthUniversal.Compact.Row28.al PrimeFourthUniversal.Compact.Row28.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper28
  rw [PrimeFourthUniversal.Compact.Row28.pop.property,weighted_word] at e
  exact e
#print axioms residue125

set_option maxRecDepth 16000 in
theorem residue189:indexMoment 189=76204706983630:=by
  have enough (offset:ℕ):28 < (terminal [(guard 28 16392152,0)] (build 28 16392152)).length ∧
      16392152+offset≤base 28+offset+(slot (terminal [(guard 28 16392152,0)] (build 28 16392152)) 28).1:=
    ⟨PrimeFourthUniversal.Compact.Row28.fits.1,by have z:=PrimeFourthUniversal.Compact.Row28.fits.2;omega⟩
  have e:=pure_index_moment (r:=189) (b:=16392152) (k:=28) (h:=2) (K:=75) (E:=24)
    base (by decide) (build 28 16392152) (guard 28 16392152) PrimeFourthUniversal.Compact.Row28.al PrimeFourthUniversal.Compact.Row28.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper28
  rw [PrimeFourthUniversal.Compact.Row28.pop.property,weighted_word] at e
  exact e
#print axioms residue189
end FourthKernel.Moments.Row28
