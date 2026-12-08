import MomentKernel51
import CompactRow51
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row51.al PrimeFourthUniversal.Compact.Row51.valid PrimeFourthUniversal.Compact.Row51.fits from CompactRow51
namespace FourthKernel.Moments.Row51
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue67:indexMoment 67=25903469949179872:=by
  have enough (offset:ℕ):51 < (terminal [(guard 51 315005126,0)] (build 51 315005126)).length ∧
      315005126+offset≤base 51+offset+(slot (terminal [(guard 51 315005126,0)] (build 51 315005126)) 51).1:=
    ⟨PrimeFourthUniversal.Compact.Row51.fits.1,by have z:=PrimeFourthUniversal.Compact.Row51.fits.2;omega⟩
  have e:=pure_index_moment (r:=67) (b:=315005126) (k:=51) (h:=0) (K:=75) (E:=28)
    base (by decide) (build 51 315005126) (guard 51 315005126) PrimeFourthUniversal.Compact.Row51.al PrimeFourthUniversal.Compact.Row51.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper51
  rw [PrimeFourthUniversal.Compact.Row51.pop.property,weighted_word] at e
  exact e
#print axioms residue67

set_option maxRecDepth 16000 in
theorem residue212:indexMoment 212=25903470403967979:=by
  have enough (offset:ℕ):51 < (terminal [(guard 51 315005126,0)] (build 51 315005126)).length ∧
      315005126+offset≤base 51+offset+(slot (terminal [(guard 51 315005126,0)] (build 51 315005126)) 51).1:=
    ⟨PrimeFourthUniversal.Compact.Row51.fits.1,by have z:=PrimeFourthUniversal.Compact.Row51.fits.2;omega⟩
  have e:=pure_index_moment (r:=212) (b:=315005126) (k:=51) (h:=2) (K:=75) (E:=28)
    base (by decide) (build 51 315005126) (guard 51 315005126) PrimeFourthUniversal.Compact.Row51.al PrimeFourthUniversal.Compact.Row51.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper51
  rw [PrimeFourthUniversal.Compact.Row51.pop.property,weighted_word] at e
  exact e
#print axioms residue212
end FourthKernel.Moments.Row51
