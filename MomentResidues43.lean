import MomentKernel43
import CompactRow43
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row43.al PrimeFourthUniversal.Compact.Row43.valid PrimeFourthUniversal.Compact.Row43.fits from CompactRow43
namespace FourthKernel.Moments.Row43
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue59:indexMoment 59=4696702445573643:=by
  have enough (offset:ℕ):43 < (terminal [(guard 43 162130720,0)] (build 43 162130720)).length ∧
      162130720+offset≤base 43+offset+(slot (terminal [(guard 43 162130720,0)] (build 43 162130720)) 43).1:=
    ⟨PrimeFourthUniversal.Compact.Row43.fits.1,by have z:=PrimeFourthUniversal.Compact.Row43.fits.2;omega⟩
  have e:=pure_index_moment (r:=59) (b:=162130720) (k:=43) (h:=0) (K:=75) (E:=27)
    base (by decide) (build 43 162130720) (guard 43 162130720) PrimeFourthUniversal.Compact.Row43.al PrimeFourthUniversal.Compact.Row43.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper43
  rw [PrimeFourthUniversal.Compact.Row43.pop.property,weighted_word] at e
  exact e
#print axioms residue59

set_option maxRecDepth 16000 in
theorem residue140:indexMoment 140=4696702445573643:=by
  have enough (offset:ℕ):43 < (terminal [(guard 43 162130720,0)] (build 43 162130720)).length ∧
      162130720+offset≤base 43+offset+(slot (terminal [(guard 43 162130720,0)] (build 43 162130720)) 43).1:=
    ⟨PrimeFourthUniversal.Compact.Row43.fits.1,by have z:=PrimeFourthUniversal.Compact.Row43.fits.2;omega⟩
  have e:=pure_index_moment (r:=140) (b:=162130720) (k:=43) (h:=0) (K:=75) (E:=27)
    base (by decide) (build 43 162130720) (guard 43 162130720) PrimeFourthUniversal.Compact.Row43.al PrimeFourthUniversal.Compact.Row43.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper43
  rw [PrimeFourthUniversal.Compact.Row43.pop.property,weighted_word] at e
  exact e
#print axioms residue140

set_option maxRecDepth 16000 in
theorem residue204:indexMoment 204=4696702639108356:=by
  have enough (offset:ℕ):43 < (terminal [(guard 43 162130720,0)] (build 43 162130720)).length ∧
      162130720+offset≤base 43+offset+(slot (terminal [(guard 43 162130720,0)] (build 43 162130720)) 43).1:=
    ⟨PrimeFourthUniversal.Compact.Row43.fits.1,by have z:=PrimeFourthUniversal.Compact.Row43.fits.2;omega⟩
  have e:=pure_index_moment (r:=204) (b:=162130720) (k:=43) (h:=2) (K:=75) (E:=27)
    base (by decide) (build 43 162130720) (guard 43 162130720) PrimeFourthUniversal.Compact.Row43.al PrimeFourthUniversal.Compact.Row43.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper43
  rw [PrimeFourthUniversal.Compact.Row43.pop.property,weighted_word] at e
  exact e
#print axioms residue204
end FourthKernel.Moments.Row43
