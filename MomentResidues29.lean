import MomentKernel29
import CompactRow29
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row29.al PrimeFourthUniversal.Compact.Row29.valid PrimeFourthUniversal.Compact.Row29.fits from CompactRow29
namespace FourthKernel.Moments.Row29
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue45:indexMoment 45=105244391600234:=by
  have enough (offset:ℕ):29 < (terminal [(guard 29 19087753,0)] (build 29 19087753)).length ∧
      19087753+offset≤base 29+offset+(slot (terminal [(guard 29 19087753,0)] (build 29 19087753)) 29).1:=
    ⟨PrimeFourthUniversal.Compact.Row29.fits.1,by have z:=PrimeFourthUniversal.Compact.Row29.fits.2;omega⟩
  have e:=pure_index_moment (r:=45) (b:=19087753) (k:=29) (h:=0) (K:=75) (E:=24)
    base (by decide) (build 29 19087753) (guard 29 19087753) PrimeFourthUniversal.Compact.Row29.al PrimeFourthUniversal.Compact.Row29.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper29
  rw [PrimeFourthUniversal.Compact.Row29.pop.property,weighted_word] at e
  exact e
#print axioms residue45

set_option maxRecDepth 16000 in
theorem residue126:indexMoment 126=105244391600234:=by
  have enough (offset:ℕ):29 < (terminal [(guard 29 19087753,0)] (build 29 19087753)).length ∧
      19087753+offset≤base 29+offset+(slot (terminal [(guard 29 19087753,0)] (build 29 19087753)) 29).1:=
    ⟨PrimeFourthUniversal.Compact.Row29.fits.1,by have z:=PrimeFourthUniversal.Compact.Row29.fits.2;omega⟩
  have e:=pure_index_moment (r:=126) (b:=19087753) (k:=29) (h:=0) (K:=75) (E:=24)
    base (by decide) (build 29 19087753) (guard 29 19087753) PrimeFourthUniversal.Compact.Row29.al PrimeFourthUniversal.Compact.Row29.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper29
  rw [PrimeFourthUniversal.Compact.Row29.pop.property,weighted_word] at e
  exact e
#print axioms residue126

set_option maxRecDepth 16000 in
theorem residue190:indexMoment 190=105244420475067:=by
  have enough (offset:ℕ):29 < (terminal [(guard 29 19087753,0)] (build 29 19087753)).length ∧
      19087753+offset≤base 29+offset+(slot (terminal [(guard 29 19087753,0)] (build 29 19087753)) 29).1:=
    ⟨PrimeFourthUniversal.Compact.Row29.fits.1,by have z:=PrimeFourthUniversal.Compact.Row29.fits.2;omega⟩
  have e:=pure_index_moment (r:=190) (b:=19087753) (k:=29) (h:=2) (K:=75) (E:=24)
    base (by decide) (build 29 19087753) (guard 29 19087753) PrimeFourthUniversal.Compact.Row29.al PrimeFourthUniversal.Compact.Row29.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper29
  rw [PrimeFourthUniversal.Compact.Row29.pop.property,weighted_word] at e
  exact e
#print axioms residue190
end FourthKernel.Moments.Row29
