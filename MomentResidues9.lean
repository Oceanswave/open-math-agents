import MomentKernel9
import CompactRow9
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row9.al PrimeFourthUniversal.Compact.Row9.valid PrimeFourthUniversal.Compact.Row9.fits from CompactRow9
namespace FourthKernel.Moments.Row9
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue90:indexMoment 90=178528344644:=by
  have enough (offset:ℕ):9 < (terminal [(guard 9 35911354,0)] (build 9 35911354)).length ∧
      35911354+offset≤base 9+offset+(slot (terminal [(guard 9 35911354,0)] (build 9 35911354)) 9).1:=
    ⟨PrimeFourthUniversal.Compact.Row9.fits.1,by have z:=PrimeFourthUniversal.Compact.Row9.fits.2;omega⟩
  have e:=pure_index_moment (r:=90) (b:=35911354) (k:=9) (h:=0) (K:=75) (E:=26)
    base (by decide) (build 9 35911354) (guard 9 35911354) PrimeFourthUniversal.Compact.Row9.al PrimeFourthUniversal.Compact.Row9.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper9
  rw [PrimeFourthUniversal.Compact.Row9.pop.property,weighted_word] at e
  exact e
#print axioms residue90

set_option maxRecDepth 16000 in
theorem residue154:indexMoment 154=178529334863:=by
  have enough (offset:ℕ):9 < (terminal [(guard 9 35911354,0)] (build 9 35911354)).length ∧
      35911354+offset≤base 9+offset+(slot (terminal [(guard 9 35911354,0)] (build 9 35911354)) 9).1:=
    ⟨PrimeFourthUniversal.Compact.Row9.fits.1,by have z:=PrimeFourthUniversal.Compact.Row9.fits.2;omega⟩
  have e:=pure_index_moment (r:=154) (b:=35911354) (k:=9) (h:=2) (K:=75) (E:=26)
    base (by decide) (build 9 35911354) (guard 9 35911354) PrimeFourthUniversal.Compact.Row9.al PrimeFourthUniversal.Compact.Row9.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper9
  rw [PrimeFourthUniversal.Compact.Row9.pop.property,weighted_word] at e
  exact e
#print axioms residue154

set_option maxRecDepth 16000 in
theorem residue235:indexMoment 235=178529334863:=by
  have enough (offset:ℕ):9 < (terminal [(guard 9 35911354,0)] (build 9 35911354)).length ∧
      35911354+offset≤base 9+offset+(slot (terminal [(guard 9 35911354,0)] (build 9 35911354)) 9).1:=
    ⟨PrimeFourthUniversal.Compact.Row9.fits.1,by have z:=PrimeFourthUniversal.Compact.Row9.fits.2;omega⟩
  have e:=pure_index_moment (r:=235) (b:=35911354) (k:=9) (h:=2) (K:=75) (E:=26)
    base (by decide) (build 9 35911354) (guard 9 35911354) PrimeFourthUniversal.Compact.Row9.al PrimeFourthUniversal.Compact.Row9.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper9
  rw [PrimeFourthUniversal.Compact.Row9.pop.property,weighted_word] at e
  exact e
#print axioms residue235
end FourthKernel.Moments.Row9
