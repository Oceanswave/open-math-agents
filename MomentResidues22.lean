import MomentKernel22
import CompactRow22
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row22.al PrimeFourthUniversal.Compact.Row22.valid PrimeFourthUniversal.Compact.Row22.fits from CompactRow22
namespace FourthKernel.Moments.Row22
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue38:indexMoment 38=8865731599613:=by
  have enough (offset:ℕ):22 < (terminal [(guard 22 6470462,0)] (build 22 6470462)).length ∧
      6470462+offset≤base 22+offset+(slot (terminal [(guard 22 6470462,0)] (build 22 6470462)) 22).1:=
    ⟨PrimeFourthUniversal.Compact.Row22.fits.1,by have z:=PrimeFourthUniversal.Compact.Row22.fits.2;omega⟩
  have e:=pure_index_moment (r:=38) (b:=6470462) (k:=22) (h:=0) (K:=75) (E:=23)
    base (by decide) (build 22 6470462) (guard 22 6470462) PrimeFourthUniversal.Compact.Row22.al PrimeFourthUniversal.Compact.Row22.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper22
  rw [PrimeFourthUniversal.Compact.Row22.pop.property,weighted_word] at e
  exact e
#print axioms residue38

set_option maxRecDepth 16000 in
theorem residue119:indexMoment 119=8865731599613:=by
  have enough (offset:ℕ):22 < (terminal [(guard 22 6470462,0)] (build 22 6470462)).length ∧
      6470462+offset≤base 22+offset+(slot (terminal [(guard 22 6470462,0)] (build 22 6470462)) 22).1:=
    ⟨PrimeFourthUniversal.Compact.Row22.fits.1,by have z:=PrimeFourthUniversal.Compact.Row22.fits.2;omega⟩
  have e:=pure_index_moment (r:=119) (b:=6470462) (k:=22) (h:=0) (K:=75) (E:=23)
    base (by decide) (build 22 6470462) (guard 22 6470462) PrimeFourthUniversal.Compact.Row22.al PrimeFourthUniversal.Compact.Row22.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper22
  rw [PrimeFourthUniversal.Compact.Row22.pop.property,weighted_word] at e
  exact e
#print axioms residue119

set_option maxRecDepth 16000 in
theorem residue183:indexMoment 183=8865739923262:=by
  have enough (offset:ℕ):22 < (terminal [(guard 22 6470462,0)] (build 22 6470462)).length ∧
      6470462+offset≤base 22+offset+(slot (terminal [(guard 22 6470462,0)] (build 22 6470462)) 22).1:=
    ⟨PrimeFourthUniversal.Compact.Row22.fits.1,by have z:=PrimeFourthUniversal.Compact.Row22.fits.2;omega⟩
  have e:=pure_index_moment (r:=183) (b:=6470462) (k:=22) (h:=2) (K:=75) (E:=23)
    base (by decide) (build 22 6470462) (guard 22 6470462) PrimeFourthUniversal.Compact.Row22.al PrimeFourthUniversal.Compact.Row22.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper22
  rw [PrimeFourthUniversal.Compact.Row22.pop.property,weighted_word] at e
  exact e
#print axioms residue183
end FourthKernel.Moments.Row22
