import MomentKernel19
import CompactRow19
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row19.al PrimeFourthUniversal.Compact.Row19.valid PrimeFourthUniversal.Compact.Row19.fits from CompactRow19
namespace FourthKernel.Moments.Row19
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue35:indexMoment 35=2659585890191:=by
  have enough (offset:ℕ):19 < (terminal [(guard 19 3819727,0)] (build 19 3819727)).length ∧
      3819727+offset≤base 19+offset+(slot (terminal [(guard 19 3819727,0)] (build 19 3819727)) 19).1:=
    ⟨PrimeFourthUniversal.Compact.Row19.fits.1,by have z:=PrimeFourthUniversal.Compact.Row19.fits.2;omega⟩
  have e:=pure_index_moment (r:=35) (b:=3819727) (k:=19) (h:=0) (K:=75) (E:=22)
    base (by decide) (build 19 3819727) (guard 19 3819727) PrimeFourthUniversal.Compact.Row19.al PrimeFourthUniversal.Compact.Row19.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper19
  rw [PrimeFourthUniversal.Compact.Row19.pop.property,weighted_word] at e
  exact e
#print axioms residue35

set_option maxRecDepth 16000 in
theorem residue116:indexMoment 116=2659585890191:=by
  have enough (offset:ℕ):19 < (terminal [(guard 19 3819727,0)] (build 19 3819727)).length ∧
      3819727+offset≤base 19+offset+(slot (terminal [(guard 19 3819727,0)] (build 19 3819727)) 19).1:=
    ⟨PrimeFourthUniversal.Compact.Row19.fits.1,by have z:=PrimeFourthUniversal.Compact.Row19.fits.2;omega⟩
  have e:=pure_index_moment (r:=116) (b:=3819727) (k:=19) (h:=0) (K:=75) (E:=22)
    base (by decide) (build 19 3819727) (guard 19 3819727) PrimeFourthUniversal.Compact.Row19.al PrimeFourthUniversal.Compact.Row19.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper19
  rw [PrimeFourthUniversal.Compact.Row19.pop.property,weighted_word] at e
  exact e
#print axioms residue116

set_option maxRecDepth 16000 in
theorem residue180:indexMoment 180=2659590427978:=by
  have enough (offset:ℕ):19 < (terminal [(guard 19 3819727,0)] (build 19 3819727)).length ∧
      3819727+offset≤base 19+offset+(slot (terminal [(guard 19 3819727,0)] (build 19 3819727)) 19).1:=
    ⟨PrimeFourthUniversal.Compact.Row19.fits.1,by have z:=PrimeFourthUniversal.Compact.Row19.fits.2;omega⟩
  have e:=pure_index_moment (r:=180) (b:=3819727) (k:=19) (h:=2) (K:=75) (E:=22)
    base (by decide) (build 19 3819727) (guard 19 3819727) PrimeFourthUniversal.Compact.Row19.al PrimeFourthUniversal.Compact.Row19.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper19
  rw [PrimeFourthUniversal.Compact.Row19.pop.property,weighted_word] at e
  exact e
#print axioms residue180
end FourthKernel.Moments.Row19
