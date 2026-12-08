import MomentKernel17
import CompactRow17
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row17.al PrimeFourthUniversal.Compact.Row17.valid PrimeFourthUniversal.Compact.Row17.fits from CompactRow17
namespace FourthKernel.Moments.Row17
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue33:indexMoment 33=1192402488298:=by
  have enough (offset:ℕ):17 < (terminal [(guard 17 2625876,0)] (build 17 2625876)).length ∧
      2625876+offset≤base 17+offset+(slot (terminal [(guard 17 2625876,0)] (build 17 2625876)) 17).1:=
    ⟨PrimeFourthUniversal.Compact.Row17.fits.1,by have z:=PrimeFourthUniversal.Compact.Row17.fits.2;omega⟩
  have e:=pure_index_moment (r:=33) (b:=2625876) (k:=17) (h:=0) (K:=75) (E:=22)
    base (by decide) (build 17 2625876) (guard 17 2625876) PrimeFourthUniversal.Compact.Row17.al PrimeFourthUniversal.Compact.Row17.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper17
  rw [PrimeFourthUniversal.Compact.Row17.pop.property,weighted_word] at e
  exact e
#print axioms residue33

set_option maxRecDepth 16000 in
theorem residue114:indexMoment 114=1192402488298:=by
  have enough (offset:ℕ):17 < (terminal [(guard 17 2625876,0)] (build 17 2625876)).length ∧
      2625876+offset≤base 17+offset+(slot (terminal [(guard 17 2625876,0)] (build 17 2625876)) 17).1:=
    ⟨PrimeFourthUniversal.Compact.Row17.fits.1,by have z:=PrimeFourthUniversal.Compact.Row17.fits.2;omega⟩
  have e:=pure_index_moment (r:=114) (b:=2625876) (k:=17) (h:=0) (K:=75) (E:=22)
    base (by decide) (build 17 2625876) (guard 17 2625876) PrimeFourthUniversal.Compact.Row17.al PrimeFourthUniversal.Compact.Row17.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper17
  rw [PrimeFourthUniversal.Compact.Row17.pop.property,weighted_word] at e
  exact e
#print axioms residue114

set_option maxRecDepth 16000 in
theorem residue178:indexMoment 178=1192405516237:=by
  have enough (offset:ℕ):17 < (terminal [(guard 17 2625876,0)] (build 17 2625876)).length ∧
      2625876+offset≤base 17+offset+(slot (terminal [(guard 17 2625876,0)] (build 17 2625876)) 17).1:=
    ⟨PrimeFourthUniversal.Compact.Row17.fits.1,by have z:=PrimeFourthUniversal.Compact.Row17.fits.2;omega⟩
  have e:=pure_index_moment (r:=178) (b:=2625876) (k:=17) (h:=2) (K:=75) (E:=22)
    base (by decide) (build 17 2625876) (guard 17 2625876) PrimeFourthUniversal.Compact.Row17.al PrimeFourthUniversal.Compact.Row17.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper17
  rw [PrimeFourthUniversal.Compact.Row17.pop.property,weighted_word] at e
  exact e
#print axioms residue178
end FourthKernel.Moments.Row17
