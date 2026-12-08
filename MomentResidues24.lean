import MomentKernel24
import CompactRow24
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row24.al PrimeFourthUniversal.Compact.Row24.valid PrimeFourthUniversal.Compact.Row24.fits from CompactRow24
namespace FourthKernel.Moments.Row24
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue40:indexMoment 40=18960591601115:=by
  have enough (offset:ℕ):24 < (terminal [(guard 24 8837457,0)] (build 24 8837457)).length ∧
      8837457+offset≤base 24+offset+(slot (terminal [(guard 24 8837457,0)] (build 24 8837457)) 24).1:=
    ⟨PrimeFourthUniversal.Compact.Row24.fits.1,by have z:=PrimeFourthUniversal.Compact.Row24.fits.2;omega⟩
  have e:=pure_index_moment (r:=40) (b:=8837457) (k:=24) (h:=0) (K:=75) (E:=23)
    base (by decide) (build 24 8837457) (guard 24 8837457) PrimeFourthUniversal.Compact.Row24.al PrimeFourthUniversal.Compact.Row24.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper24
  rw [PrimeFourthUniversal.Compact.Row24.pop.property,weighted_word] at e
  exact e
#print axioms residue40

set_option maxRecDepth 16000 in
theorem residue121:indexMoment 121=18960591601115:=by
  have enough (offset:ℕ):24 < (terminal [(guard 24 8837457,0)] (build 24 8837457)).length ∧
      8837457+offset≤base 24+offset+(slot (terminal [(guard 24 8837457,0)] (build 24 8837457)) 24).1:=
    ⟨PrimeFourthUniversal.Compact.Row24.fits.1,by have z:=PrimeFourthUniversal.Compact.Row24.fits.2;omega⟩
  have e:=pure_index_moment (r:=121) (b:=8837457) (k:=24) (h:=0) (K:=75) (E:=23)
    base (by decide) (build 24 8837457) (guard 24 8837457) PrimeFourthUniversal.Compact.Row24.al PrimeFourthUniversal.Compact.Row24.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper24
  rw [PrimeFourthUniversal.Compact.Row24.pop.property,weighted_word] at e
  exact e
#print axioms residue121

set_option maxRecDepth 16000 in
theorem residue185:indexMoment 185=18960603805550:=by
  have enough (offset:ℕ):24 < (terminal [(guard 24 8837457,0)] (build 24 8837457)).length ∧
      8837457+offset≤base 24+offset+(slot (terminal [(guard 24 8837457,0)] (build 24 8837457)) 24).1:=
    ⟨PrimeFourthUniversal.Compact.Row24.fits.1,by have z:=PrimeFourthUniversal.Compact.Row24.fits.2;omega⟩
  have e:=pure_index_moment (r:=185) (b:=8837457) (k:=24) (h:=2) (K:=75) (E:=23)
    base (by decide) (build 24 8837457) (guard 24 8837457) PrimeFourthUniversal.Compact.Row24.al PrimeFourthUniversal.Compact.Row24.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper24
  rw [PrimeFourthUniversal.Compact.Row24.pop.property,weighted_word] at e
  exact e
#print axioms residue185
end FourthKernel.Moments.Row24
