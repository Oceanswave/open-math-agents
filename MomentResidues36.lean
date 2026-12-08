import MomentKernel36
import CompactRow36
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row36.al PrimeFourthUniversal.Compact.Row36.valid PrimeFourthUniversal.Compact.Row36.fits from CompactRow36
namespace FourthKernel.Moments.Row36
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue52:indexMoment 52=806557524752307:=by
  have enough (offset:ℕ):36 < (terminal [(guard 36 64962389,0)] (build 36 64962389)).length ∧
      64962389+offset≤base 36+offset+(slot (terminal [(guard 36 64962389,0)] (build 36 64962389)) 36).1:=
    ⟨PrimeFourthUniversal.Compact.Row36.fits.1,by have z:=PrimeFourthUniversal.Compact.Row36.fits.2;omega⟩
  have e:=pure_index_moment (r:=52) (b:=64962389) (k:=36) (h:=0) (K:=75) (E:=26)
    base (by decide) (build 36 64962389) (guard 36 64962389) PrimeFourthUniversal.Compact.Row36.al PrimeFourthUniversal.Compact.Row36.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper36
  rw [PrimeFourthUniversal.Compact.Row36.pop.property,weighted_word] at e
  exact e
#print axioms residue52

set_option maxRecDepth 16000 in
theorem residue133:indexMoment 133=806557524752307:=by
  have enough (offset:ℕ):36 < (terminal [(guard 36 64962389,0)] (build 36 64962389)).length ∧
      64962389+offset≤base 36+offset+(slot (terminal [(guard 36 64962389,0)] (build 36 64962389)) 36).1:=
    ⟨PrimeFourthUniversal.Compact.Row36.fits.1,by have z:=PrimeFourthUniversal.Compact.Row36.fits.2;omega⟩
  have e:=pure_index_moment (r:=133) (b:=64962389) (k:=36) (h:=0) (K:=75) (E:=26)
    base (by decide) (build 36 64962389) (guard 36 64962389) PrimeFourthUniversal.Compact.Row36.al PrimeFourthUniversal.Compact.Row36.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper36
  rw [PrimeFourthUniversal.Compact.Row36.pop.property,weighted_word] at e
  exact e
#print axioms residue133

set_option maxRecDepth 16000 in
theorem residue197:indexMoment 197=806557604862802:=by
  have enough (offset:ℕ):36 < (terminal [(guard 36 64962389,0)] (build 36 64962389)).length ∧
      64962389+offset≤base 36+offset+(slot (terminal [(guard 36 64962389,0)] (build 36 64962389)) 36).1:=
    ⟨PrimeFourthUniversal.Compact.Row36.fits.1,by have z:=PrimeFourthUniversal.Compact.Row36.fits.2;omega⟩
  have e:=pure_index_moment (r:=197) (b:=64962389) (k:=36) (h:=2) (K:=75) (E:=26)
    base (by decide) (build 36 64962389) (guard 36 64962389) PrimeFourthUniversal.Compact.Row36.al PrimeFourthUniversal.Compact.Row36.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper36
  rw [PrimeFourthUniversal.Compact.Row36.pop.property,weighted_word] at e
  exact e
#print axioms residue197
end FourthKernel.Moments.Row36
