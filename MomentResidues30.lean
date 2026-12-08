import MomentKernel30
import CompactRow30
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row30.al PrimeFourthUniversal.Compact.Row30.valid PrimeFourthUniversal.Compact.Row30.fits from CompactRow30
namespace FourthKernel.Moments.Row30
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue46:indexMoment 46=143979853569557:=by
  have enough (offset:ℕ):30 < (terminal [(guard 30 22837521,0)] (build 30 22837521)).length ∧
      22837521+offset≤base 30+offset+(slot (terminal [(guard 30 22837521,0)] (build 30 22837521)) 30).1:=
    ⟨PrimeFourthUniversal.Compact.Row30.fits.1,by have z:=PrimeFourthUniversal.Compact.Row30.fits.2;omega⟩
  have e:=pure_index_moment (r:=46) (b:=22837521) (k:=30) (h:=0) (K:=75) (E:=24)
    base (by decide) (build 30 22837521) (guard 30 22837521) PrimeFourthUniversal.Compact.Row30.al PrimeFourthUniversal.Compact.Row30.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper30
  rw [PrimeFourthUniversal.Compact.Row30.pop.property,weighted_word] at e
  exact e
#print axioms residue46

set_option maxRecDepth 16000 in
theorem residue127:indexMoment 127=143979853569557:=by
  have enough (offset:ℕ):30 < (terminal [(guard 30 22837521,0)] (build 30 22837521)).length ∧
      22837521+offset≤base 30+offset+(slot (terminal [(guard 30 22837521,0)] (build 30 22837521)) 30).1:=
    ⟨PrimeFourthUniversal.Compact.Row30.fits.1,by have z:=PrimeFourthUniversal.Compact.Row30.fits.2;omega⟩
  have e:=pure_index_moment (r:=127) (b:=22837521) (k:=30) (h:=0) (K:=75) (E:=24)
    base (by decide) (build 30 22837521) (guard 30 22837521) PrimeFourthUniversal.Compact.Row30.al PrimeFourthUniversal.Compact.Row30.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper30
  rw [PrimeFourthUniversal.Compact.Row30.pop.property,weighted_word] at e
  exact e
#print axioms residue127

set_option maxRecDepth 16000 in
theorem residue191:indexMoment 191=143979887360220:=by
  have enough (offset:ℕ):30 < (terminal [(guard 30 22837521,0)] (build 30 22837521)).length ∧
      22837521+offset≤base 30+offset+(slot (terminal [(guard 30 22837521,0)] (build 30 22837521)) 30).1:=
    ⟨PrimeFourthUniversal.Compact.Row30.fits.1,by have z:=PrimeFourthUniversal.Compact.Row30.fits.2;omega⟩
  have e:=pure_index_moment (r:=191) (b:=22837521) (k:=30) (h:=2) (K:=75) (E:=24)
    base (by decide) (build 30 22837521) (guard 30 22837521) PrimeFourthUniversal.Compact.Row30.al PrimeFourthUniversal.Compact.Row30.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper30
  rw [PrimeFourthUniversal.Compact.Row30.pop.property,weighted_word] at e
  exact e
#print axioms residue191
end FourthKernel.Moments.Row30
