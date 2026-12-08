import MomentKernel16
import CompactRow16
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row16.al PrimeFourthUniversal.Compact.Row16.valid PrimeFourthUniversal.Compact.Row16.fits from CompactRow16
namespace FourthKernel.Moments.Row16
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue32:indexMoment 32=805315942207:=by
  have enough (offset:ℕ):16 < (terminal [(guard 16 2258117,0)] (build 16 2258117)).length ∧
      2258117+offset≤base 16+offset+(slot (terminal [(guard 16 2258117,0)] (build 16 2258117)) 16).1:=
    ⟨PrimeFourthUniversal.Compact.Row16.fits.1,by have z:=PrimeFourthUniversal.Compact.Row16.fits.2;omega⟩
  have e:=pure_index_moment (r:=32) (b:=2258117) (k:=16) (h:=0) (K:=75) (E:=21)
    base (by decide) (build 16 2258117) (guard 16 2258117) PrimeFourthUniversal.Compact.Row16.al PrimeFourthUniversal.Compact.Row16.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper16
  rw [PrimeFourthUniversal.Compact.Row16.pop.property,weighted_word] at e
  exact e
#print axioms residue32

set_option maxRecDepth 16000 in
theorem residue113:indexMoment 113=805315942207:=by
  have enough (offset:ℕ):16 < (terminal [(guard 16 2258117,0)] (build 16 2258117)).length ∧
      2258117+offset≤base 16+offset+(slot (terminal [(guard 16 2258117,0)] (build 16 2258117)) 16).1:=
    ⟨PrimeFourthUniversal.Compact.Row16.fits.1,by have z:=PrimeFourthUniversal.Compact.Row16.fits.2;omega⟩
  have e:=pure_index_moment (r:=113) (b:=2258117) (k:=16) (h:=0) (K:=75) (E:=21)
    base (by decide) (build 16 2258117) (guard 16 2258117) PrimeFourthUniversal.Compact.Row16.al PrimeFourthUniversal.Compact.Row16.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper16
  rw [PrimeFourthUniversal.Compact.Row16.pop.property,weighted_word] at e
  exact e
#print axioms residue113

set_option maxRecDepth 16000 in
theorem residue177:indexMoment 177=805318421700:=by
  have enough (offset:ℕ):16 < (terminal [(guard 16 2258117,0)] (build 16 2258117)).length ∧
      2258117+offset≤base 16+offset+(slot (terminal [(guard 16 2258117,0)] (build 16 2258117)) 16).1:=
    ⟨PrimeFourthUniversal.Compact.Row16.fits.1,by have z:=PrimeFourthUniversal.Compact.Row16.fits.2;omega⟩
  have e:=pure_index_moment (r:=177) (b:=2258117) (k:=16) (h:=2) (K:=75) (E:=21)
    base (by decide) (build 16 2258117) (guard 16 2258117) PrimeFourthUniversal.Compact.Row16.al PrimeFourthUniversal.Compact.Row16.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper16
  rw [PrimeFourthUniversal.Compact.Row16.pop.property,weighted_word] at e
  exact e
#print axioms residue177
end FourthKernel.Moments.Row16
