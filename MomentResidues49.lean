import MomentKernel49
import CompactRow49
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row49.al PrimeFourthUniversal.Compact.Row49.valid PrimeFourthUniversal.Compact.Row49.fits from CompactRow49
namespace FourthKernel.Moments.Row49
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue65:indexMoment 65=17298856689530907:=by
  have enough (offset:ℕ):49 < (terminal [(guard 49 257570548,0)] (build 49 257570548)).length ∧
      257570548+offset≤base 49+offset+(slot (terminal [(guard 49 257570548,0)] (build 49 257570548)) 49).1:=
    ⟨PrimeFourthUniversal.Compact.Row49.fits.1,by have z:=PrimeFourthUniversal.Compact.Row49.fits.2;omega⟩
  have e:=pure_index_moment (r:=65) (b:=257570548) (k:=49) (h:=0) (K:=75) (E:=27)
    base (by decide) (build 49 257570548) (guard 49 257570548) PrimeFourthUniversal.Compact.Row49.al PrimeFourthUniversal.Compact.Row49.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper49
  rw [PrimeFourthUniversal.Compact.Row49.pop.property,weighted_word] at e
  exact e
#print axioms residue65

set_option maxRecDepth 16000 in
theorem residue210:indexMoment 210=17298857061151938:=by
  have enough (offset:ℕ):49 < (terminal [(guard 49 257570548,0)] (build 49 257570548)).length ∧
      257570548+offset≤base 49+offset+(slot (terminal [(guard 49 257570548,0)] (build 49 257570548)) 49).1:=
    ⟨PrimeFourthUniversal.Compact.Row49.fits.1,by have z:=PrimeFourthUniversal.Compact.Row49.fits.2;omega⟩
  have e:=pure_index_moment (r:=210) (b:=257570548) (k:=49) (h:=2) (K:=75) (E:=27)
    base (by decide) (build 49 257570548) (guard 49 257570548) PrimeFourthUniversal.Compact.Row49.al PrimeFourthUniversal.Compact.Row49.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper49
  rw [PrimeFourthUniversal.Compact.Row49.pop.property,weighted_word] at e
  exact e
#print axioms residue210
end FourthKernel.Moments.Row49
