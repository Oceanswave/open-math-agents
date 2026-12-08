import MomentKernel48
import CompactRow48
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row48.al PrimeFourthUniversal.Compact.Row48.valid PrimeFourthUniversal.Compact.Row48.fits from CompactRow48
namespace FourthKernel.Moments.Row48
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue64:indexMoment 64=14072694810961939:=by
  have enough (offset:ℕ):48 < (terminal [(guard 48 231592050,0)] (build 48 231592050)).length ∧
      231592050+offset≤base 48+offset+(slot (terminal [(guard 48 231592050,0)] (build 48 231592050)) 48).1:=
    ⟨PrimeFourthUniversal.Compact.Row48.fits.1,by have z:=PrimeFourthUniversal.Compact.Row48.fits.2;omega⟩
  have e:=pure_index_moment (r:=64) (b:=231592050) (k:=48) (h:=0) (K:=75) (E:=27)
    base (by decide) (build 48 231592050) (guard 48 231592050) PrimeFourthUniversal.Compact.Row48.al PrimeFourthUniversal.Compact.Row48.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper48
  rw [PrimeFourthUniversal.Compact.Row48.pop.property,weighted_word] at e
  exact e
#print axioms residue64

set_option maxRecDepth 16000 in
theorem residue209:indexMoment 209=14072695146123438:=by
  have enough (offset:ℕ):48 < (terminal [(guard 48 231592050,0)] (build 48 231592050)).length ∧
      231592050+offset≤base 48+offset+(slot (terminal [(guard 48 231592050,0)] (build 48 231592050)) 48).1:=
    ⟨PrimeFourthUniversal.Compact.Row48.fits.1,by have z:=PrimeFourthUniversal.Compact.Row48.fits.2;omega⟩
  have e:=pure_index_moment (r:=209) (b:=231592050) (k:=48) (h:=2) (K:=75) (E:=27)
    base (by decide) (build 48 231592050) (guard 48 231592050) PrimeFourthUniversal.Compact.Row48.al PrimeFourthUniversal.Compact.Row48.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper48
  rw [PrimeFourthUniversal.Compact.Row48.pop.property,weighted_word] at e
  exact e
#print axioms residue209
end FourthKernel.Moments.Row48
