import MomentKernel42
import CompactRow42
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row42.al PrimeFourthUniversal.Compact.Row42.valid PrimeFourthUniversal.Compact.Row42.fits from CompactRow42
namespace FourthKernel.Moments.Row42
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue58:indexMoment 58=3714784187025853:=by
  have enough (offset:ℕ):42 < (terminal [(guard 42 143953760,0)] (build 42 143953760)).length ∧
      143953760+offset≤base 42+offset+(slot (terminal [(guard 42 143953760,0)] (build 42 143953760)) 42).1:=
    ⟨PrimeFourthUniversal.Compact.Row42.fits.1,by have z:=PrimeFourthUniversal.Compact.Row42.fits.2;omega⟩
  have e:=pure_index_moment (r:=58) (b:=143953760) (k:=42) (h:=0) (K:=75) (E:=27)
    base (by decide) (build 42 143953760) (guard 42 143953760) PrimeFourthUniversal.Compact.Row42.al PrimeFourthUniversal.Compact.Row42.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper42
  rw [PrimeFourthUniversal.Compact.Row42.pop.property,weighted_word] at e
  exact e
#print axioms residue58

set_option maxRecDepth 16000 in
theorem residue139:indexMoment 139=3714784187025853:=by
  have enough (offset:ℕ):42 < (terminal [(guard 42 143953760,0)] (build 42 143953760)).length ∧
      143953760+offset≤base 42+offset+(slot (terminal [(guard 42 143953760,0)] (build 42 143953760)) 42).1:=
    ⟨PrimeFourthUniversal.Compact.Row42.fits.1,by have z:=PrimeFourthUniversal.Compact.Row42.fits.2;omega⟩
  have e:=pure_index_moment (r:=139) (b:=143953760) (k:=42) (h:=0) (K:=75) (E:=27)
    base (by decide) (build 42 143953760) (guard 42 143953760) PrimeFourthUniversal.Compact.Row42.al PrimeFourthUniversal.Compact.Row42.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper42
  rw [PrimeFourthUniversal.Compact.Row42.pop.property,weighted_word] at e
  exact e
#print axioms residue139

set_option maxRecDepth 16000 in
theorem residue203:indexMoment 203=3714784359123584:=by
  have enough (offset:ℕ):42 < (terminal [(guard 42 143953760,0)] (build 42 143953760)).length ∧
      143953760+offset≤base 42+offset+(slot (terminal [(guard 42 143953760,0)] (build 42 143953760)) 42).1:=
    ⟨PrimeFourthUniversal.Compact.Row42.fits.1,by have z:=PrimeFourthUniversal.Compact.Row42.fits.2;omega⟩
  have e:=pure_index_moment (r:=203) (b:=143953760) (k:=42) (h:=2) (K:=75) (E:=27)
    base (by decide) (build 42 143953760) (guard 42 143953760) PrimeFourthUniversal.Compact.Row42.al PrimeFourthUniversal.Compact.Row42.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper42
  rw [PrimeFourthUniversal.Compact.Row42.pop.property,weighted_word] at e
  exact e
#print axioms residue203
end FourthKernel.Moments.Row42
