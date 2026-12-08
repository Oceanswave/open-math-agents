import MomentKernel34
import CompactRow34
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row34.al PrimeFourthUniversal.Compact.Row34.valid PrimeFourthUniversal.Compact.Row34.fits from CompactRow34
namespace FourthKernel.Moments.Row34
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue50:indexMoment 50=464648705557646:=by
  have enough (offset:ℕ):34 < (terminal [(guard 34 46399502,0)] (build 34 46399502)).length ∧
      46399502+offset≤base 34+offset+(slot (terminal [(guard 34 46399502,0)] (build 34 46399502)) 34).1:=
    ⟨PrimeFourthUniversal.Compact.Row34.fits.1,by have z:=PrimeFourthUniversal.Compact.Row34.fits.2;omega⟩
  have e:=pure_index_moment (r:=50) (b:=46399502) (k:=34) (h:=0) (K:=75) (E:=25)
    base (by decide) (build 34 46399502) (guard 34 46399502) PrimeFourthUniversal.Compact.Row34.al PrimeFourthUniversal.Compact.Row34.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper34
  rw [PrimeFourthUniversal.Compact.Row34.pop.property,weighted_word] at e
  exact e
#print axioms residue50

set_option maxRecDepth 16000 in
theorem residue131:indexMoment 131=464648705557646:=by
  have enough (offset:ℕ):34 < (terminal [(guard 34 46399502,0)] (build 34 46399502)).length ∧
      46399502+offset≤base 34+offset+(slot (terminal [(guard 34 46399502,0)] (build 34 46399502)) 34).1:=
    ⟨PrimeFourthUniversal.Compact.Row34.fits.1,by have z:=PrimeFourthUniversal.Compact.Row34.fits.2;omega⟩
  have e:=pure_index_moment (r:=131) (b:=46399502) (k:=34) (h:=0) (K:=75) (E:=25)
    base (by decide) (build 34 46399502) (guard 34 46399502) PrimeFourthUniversal.Compact.Row34.al PrimeFourthUniversal.Compact.Row34.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper34
  rw [PrimeFourthUniversal.Compact.Row34.pop.property,weighted_word] at e
  exact e
#print axioms residue131

set_option maxRecDepth 16000 in
theorem residue195:indexMoment 195=464648766342117:=by
  have enough (offset:ℕ):34 < (terminal [(guard 34 46399502,0)] (build 34 46399502)).length ∧
      46399502+offset≤base 34+offset+(slot (terminal [(guard 34 46399502,0)] (build 34 46399502)) 34).1:=
    ⟨PrimeFourthUniversal.Compact.Row34.fits.1,by have z:=PrimeFourthUniversal.Compact.Row34.fits.2;omega⟩
  have e:=pure_index_moment (r:=195) (b:=46399502) (k:=34) (h:=2) (K:=75) (E:=25)
    base (by decide) (build 34 46399502) (guard 34 46399502) PrimeFourthUniversal.Compact.Row34.al PrimeFourthUniversal.Compact.Row34.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper34
  rw [PrimeFourthUniversal.Compact.Row34.pop.property,weighted_word] at e
  exact e
#print axioms residue195
end FourthKernel.Moments.Row34
