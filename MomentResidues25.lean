import MomentKernel25
import CompactRow25
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row25.al PrimeFourthUniversal.Compact.Row25.valid PrimeFourthUniversal.Compact.Row25.fits from CompactRow25
namespace FourthKernel.Moments.Row25
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue41:indexMoment 41=27255960543084:=by
  have enough (offset:ℕ):25 < (terminal [(guard 25 10198523,0)] (build 25 10198523)).length ∧
      10198523+offset≤base 25+offset+(slot (terminal [(guard 25 10198523,0)] (build 25 10198523)) 25).1:=
    ⟨PrimeFourthUniversal.Compact.Row25.fits.1,by have z:=PrimeFourthUniversal.Compact.Row25.fits.2;omega⟩
  have e:=pure_index_moment (r:=41) (b:=10198523) (k:=25) (h:=0) (K:=75) (E:=23)
    base (by decide) (build 25 10198523) (guard 25 10198523) PrimeFourthUniversal.Compact.Row25.al PrimeFourthUniversal.Compact.Row25.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper25
  rw [PrimeFourthUniversal.Compact.Row25.pop.property,weighted_word] at e
  exact e
#print axioms residue41

set_option maxRecDepth 16000 in
theorem residue122:indexMoment 122=27255960543084:=by
  have enough (offset:ℕ):25 < (terminal [(guard 25 10198523,0)] (build 25 10198523)).length ∧
      10198523+offset≤base 25+offset+(slot (terminal [(guard 25 10198523,0)] (build 25 10198523)) 25).1:=
    ⟨PrimeFourthUniversal.Compact.Row25.fits.1,by have z:=PrimeFourthUniversal.Compact.Row25.fits.2;omega⟩
  have e:=pure_index_moment (r:=122) (b:=10198523) (k:=25) (h:=0) (K:=75) (E:=23)
    base (by decide) (build 25 10198523) (guard 25 10198523) PrimeFourthUniversal.Compact.Row25.al PrimeFourthUniversal.Compact.Row25.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper25
  rw [PrimeFourthUniversal.Compact.Row25.pop.property,weighted_word] at e
  exact e
#print axioms residue122

set_option maxRecDepth 16000 in
theorem residue186:indexMoment 186=27255975192499:=by
  have enough (offset:ℕ):25 < (terminal [(guard 25 10198523,0)] (build 25 10198523)).length ∧
      10198523+offset≤base 25+offset+(slot (terminal [(guard 25 10198523,0)] (build 25 10198523)) 25).1:=
    ⟨PrimeFourthUniversal.Compact.Row25.fits.1,by have z:=PrimeFourthUniversal.Compact.Row25.fits.2;omega⟩
  have e:=pure_index_moment (r:=186) (b:=10198523) (k:=25) (h:=2) (K:=75) (E:=23)
    base (by decide) (build 25 10198523) (guard 25 10198523) PrimeFourthUniversal.Compact.Row25.al PrimeFourthUniversal.Compact.Row25.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper25
  rw [PrimeFourthUniversal.Compact.Row25.pop.property,weighted_word] at e
  exact e
#print axioms residue186
end FourthKernel.Moments.Row25
