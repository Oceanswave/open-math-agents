import MomentKernel44
import CompactRow44
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row44.al PrimeFourthUniversal.Compact.Row44.valid PrimeFourthUniversal.Compact.Row44.fits from CompactRow44
namespace FourthKernel.Moments.Row44
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue60:indexMoment 60=5907385572594472:=by
  have enough (offset:ℕ):44 < (terminal [(guard 44 182065514,0)] (build 44 182065514)).length ∧
      182065514+offset≤base 44+offset+(slot (terminal [(guard 44 182065514,0)] (build 44 182065514)) 44).1:=
    ⟨PrimeFourthUniversal.Compact.Row44.fits.1,by have z:=PrimeFourthUniversal.Compact.Row44.fits.2;omega⟩
  have e:=pure_index_moment (r:=60) (b:=182065514) (k:=44) (h:=0) (K:=75) (E:=27)
    base (by decide) (build 44 182065514) (guard 44 182065514) PrimeFourthUniversal.Compact.Row44.al PrimeFourthUniversal.Compact.Row44.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper44
  rw [PrimeFourthUniversal.Compact.Row44.pop.property,weighted_word] at e
  exact e
#print axioms residue60

set_option maxRecDepth 16000 in
theorem residue141:indexMoment 141=5907385572594472:=by
  have enough (offset:ℕ):44 < (terminal [(guard 44 182065514,0)] (build 44 182065514)).length ∧
      182065514+offset≤base 44+offset+(slot (terminal [(guard 44 182065514,0)] (build 44 182065514)) 44).1:=
    ⟨PrimeFourthUniversal.Compact.Row44.fits.1,by have z:=PrimeFourthUniversal.Compact.Row44.fits.2;omega⟩
  have e:=pure_index_moment (r:=141) (b:=182065514) (k:=44) (h:=0) (K:=75) (E:=27)
    base (by decide) (build 44 182065514) (guard 44 182065514) PrimeFourthUniversal.Compact.Row44.al PrimeFourthUniversal.Compact.Row44.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper44
  rw [PrimeFourthUniversal.Compact.Row44.pop.property,weighted_word] at e
  exact e
#print axioms residue141

set_option maxRecDepth 16000 in
theorem residue205:indexMoment 205=5907385789669285:=by
  have enough (offset:ℕ):44 < (terminal [(guard 44 182065514,0)] (build 44 182065514)).length ∧
      182065514+offset≤base 44+offset+(slot (terminal [(guard 44 182065514,0)] (build 44 182065514)) 44).1:=
    ⟨PrimeFourthUniversal.Compact.Row44.fits.1,by have z:=PrimeFourthUniversal.Compact.Row44.fits.2;omega⟩
  have e:=pure_index_moment (r:=205) (b:=182065514) (k:=44) (h:=2) (K:=75) (E:=27)
    base (by decide) (build 44 182065514) (guard 44 182065514) PrimeFourthUniversal.Compact.Row44.al PrimeFourthUniversal.Compact.Row44.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper44
  rw [PrimeFourthUniversal.Compact.Row44.pop.property,weighted_word] at e
  exact e
#print axioms residue205
end FourthKernel.Moments.Row44
