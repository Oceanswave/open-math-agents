import MomentKernel26
import CompactRow26
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row26.al PrimeFourthUniversal.Compact.Row26.valid PrimeFourthUniversal.Compact.Row26.fits from CompactRow26
namespace FourthKernel.Moments.Row26
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue42:indexMoment 42=38789263579722:=by
  have enough (offset:ℕ):26 < (terminal [(guard 26 11975044,0)] (build 26 11975044)).length ∧
      11975044+offset≤base 26+offset+(slot (terminal [(guard 26 11975044,0)] (build 26 11975044)) 26).1:=
    ⟨PrimeFourthUniversal.Compact.Row26.fits.1,by have z:=PrimeFourthUniversal.Compact.Row26.fits.2;omega⟩
  have e:=pure_index_moment (r:=42) (b:=11975044) (k:=26) (h:=0) (K:=75) (E:=24)
    base (by decide) (build 26 11975044) (guard 26 11975044) PrimeFourthUniversal.Compact.Row26.al PrimeFourthUniversal.Compact.Row26.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper26
  rw [PrimeFourthUniversal.Compact.Row26.pop.property,weighted_word] at e
  exact e
#print axioms residue42

set_option maxRecDepth 16000 in
theorem residue123:indexMoment 123=38789263579722:=by
  have enough (offset:ℕ):26 < (terminal [(guard 26 11975044,0)] (build 26 11975044)).length ∧
      11975044+offset≤base 26+offset+(slot (terminal [(guard 26 11975044,0)] (build 26 11975044)) 26).1:=
    ⟨PrimeFourthUniversal.Compact.Row26.fits.1,by have z:=PrimeFourthUniversal.Compact.Row26.fits.2;omega⟩
  have e:=pure_index_moment (r:=123) (b:=11975044) (k:=26) (h:=0) (K:=75) (E:=24)
    base (by decide) (build 26 11975044) (guard 26 11975044) PrimeFourthUniversal.Compact.Row26.al PrimeFourthUniversal.Compact.Row26.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper26
  rw [PrimeFourthUniversal.Compact.Row26.pop.property,weighted_word] at e
  exact e
#print axioms residue123

set_option maxRecDepth 16000 in
theorem residue187:indexMoment 187=38789281072229:=by
  have enough (offset:ℕ):26 < (terminal [(guard 26 11975044,0)] (build 26 11975044)).length ∧
      11975044+offset≤base 26+offset+(slot (terminal [(guard 26 11975044,0)] (build 26 11975044)) 26).1:=
    ⟨PrimeFourthUniversal.Compact.Row26.fits.1,by have z:=PrimeFourthUniversal.Compact.Row26.fits.2;omega⟩
  have e:=pure_index_moment (r:=187) (b:=11975044) (k:=26) (h:=2) (K:=75) (E:=24)
    base (by decide) (build 26 11975044) (guard 26 11975044) PrimeFourthUniversal.Compact.Row26.al PrimeFourthUniversal.Compact.Row26.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper26
  rw [PrimeFourthUniversal.Compact.Row26.pop.property,weighted_word] at e
  exact e
#print axioms residue187
end FourthKernel.Moments.Row26
