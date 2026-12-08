import MomentKernel37
import CompactRow37
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row37.al PrimeFourthUniversal.Compact.Row37.valid PrimeFourthUniversal.Compact.Row37.fits from CompactRow37
namespace FourthKernel.Moments.Row37
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue53:indexMoment 53=1055546116740642:=by
  have enough (offset:ℕ):37 < (terminal [(guard 37 76025880,0)] (build 37 76025880)).length ∧
      76025880+offset≤base 37+offset+(slot (terminal [(guard 37 76025880,0)] (build 37 76025880)) 37).1:=
    ⟨PrimeFourthUniversal.Compact.Row37.fits.1,by have z:=PrimeFourthUniversal.Compact.Row37.fits.2;omega⟩
  have e:=pure_index_moment (r:=53) (b:=76025880) (k:=37) (h:=0) (K:=75) (E:=26)
    base (by decide) (build 37 76025880) (guard 37 76025880) PrimeFourthUniversal.Compact.Row37.al PrimeFourthUniversal.Compact.Row37.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper37
  rw [PrimeFourthUniversal.Compact.Row37.pop.property,weighted_word] at e
  exact e
#print axioms residue53

set_option maxRecDepth 16000 in
theorem residue134:indexMoment 134=1055546116740642:=by
  have enough (offset:ℕ):37 < (terminal [(guard 37 76025880,0)] (build 37 76025880)).length ∧
      76025880+offset≤base 37+offset+(slot (terminal [(guard 37 76025880,0)] (build 37 76025880)) 37).1:=
    ⟨PrimeFourthUniversal.Compact.Row37.fits.1,by have z:=PrimeFourthUniversal.Compact.Row37.fits.2;omega⟩
  have e:=pure_index_moment (r:=134) (b:=76025880) (k:=37) (h:=0) (K:=75) (E:=26)
    base (by decide) (build 37 76025880) (guard 37 76025880) PrimeFourthUniversal.Compact.Row37.al PrimeFourthUniversal.Compact.Row37.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper37
  rw [PrimeFourthUniversal.Compact.Row37.pop.property,weighted_word] at e
  exact e
#print axioms residue134

set_option maxRecDepth 16000 in
theorem residue198:indexMoment 198=1055546208401661:=by
  have enough (offset:ℕ):37 < (terminal [(guard 37 76025880,0)] (build 37 76025880)).length ∧
      76025880+offset≤base 37+offset+(slot (terminal [(guard 37 76025880,0)] (build 37 76025880)) 37).1:=
    ⟨PrimeFourthUniversal.Compact.Row37.fits.1,by have z:=PrimeFourthUniversal.Compact.Row37.fits.2;omega⟩
  have e:=pure_index_moment (r:=198) (b:=76025880) (k:=37) (h:=2) (K:=75) (E:=26)
    base (by decide) (build 37 76025880) (guard 37 76025880) PrimeFourthUniversal.Compact.Row37.al PrimeFourthUniversal.Compact.Row37.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper37
  rw [PrimeFourthUniversal.Compact.Row37.pop.property,weighted_word] at e
  exact e
#print axioms residue198
end FourthKernel.Moments.Row37
