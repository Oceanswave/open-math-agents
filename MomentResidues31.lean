import MomentKernel31
import CompactRow31
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row31.al PrimeFourthUniversal.Compact.Row31.valid PrimeFourthUniversal.Compact.Row31.fits from CompactRow31
namespace FourthKernel.Moments.Row31
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue47:indexMoment 47=195157674475657:=by
  have enough (offset:ℕ):31 < (terminal [(guard 31 27808395,0)] (build 31 27808395)).length ∧
      27808395+offset≤base 31+offset+(slot (terminal [(guard 31 27808395,0)] (build 31 27808395)) 31).1:=
    ⟨PrimeFourthUniversal.Compact.Row31.fits.1,by have z:=PrimeFourthUniversal.Compact.Row31.fits.2;omega⟩
  have e:=pure_index_moment (r:=47) (b:=27808395) (k:=31) (h:=0) (K:=75) (E:=25)
    base (by decide) (build 31 27808395) (guard 31 27808395) PrimeFourthUniversal.Compact.Row31.al PrimeFourthUniversal.Compact.Row31.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper31
  rw [PrimeFourthUniversal.Compact.Row31.pop.property,weighted_word] at e
  exact e
#print axioms residue47

set_option maxRecDepth 16000 in
theorem residue128:indexMoment 128=195157674475657:=by
  have enough (offset:ℕ):31 < (terminal [(guard 31 27808395,0)] (build 31 27808395)).length ∧
      27808395+offset≤base 31+offset+(slot (terminal [(guard 31 27808395,0)] (build 31 27808395)) 31).1:=
    ⟨PrimeFourthUniversal.Compact.Row31.fits.1,by have z:=PrimeFourthUniversal.Compact.Row31.fits.2;omega⟩
  have e:=pure_index_moment (r:=128) (b:=27808395) (k:=31) (h:=0) (K:=75) (E:=25)
    base (by decide) (build 31 27808395) (guard 31 27808395) PrimeFourthUniversal.Compact.Row31.al PrimeFourthUniversal.Compact.Row31.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper31
  rw [PrimeFourthUniversal.Compact.Row31.pop.property,weighted_word] at e
  exact e
#print axioms residue128

set_option maxRecDepth 16000 in
theorem residue192:indexMoment 192=195157713833676:=by
  have enough (offset:ℕ):31 < (terminal [(guard 31 27808395,0)] (build 31 27808395)).length ∧
      27808395+offset≤base 31+offset+(slot (terminal [(guard 31 27808395,0)] (build 31 27808395)) 31).1:=
    ⟨PrimeFourthUniversal.Compact.Row31.fits.1,by have z:=PrimeFourthUniversal.Compact.Row31.fits.2;omega⟩
  have e:=pure_index_moment (r:=192) (b:=27808395) (k:=31) (h:=2) (K:=75) (E:=25)
    base (by decide) (build 31 27808395) (guard 31 27808395) PrimeFourthUniversal.Compact.Row31.al PrimeFourthUniversal.Compact.Row31.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper31
  rw [PrimeFourthUniversal.Compact.Row31.pop.property,weighted_word] at e
  exact e
#print axioms residue192
end FourthKernel.Moments.Row31
