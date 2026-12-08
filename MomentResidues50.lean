import MomentKernel50
import CompactRow50
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row50.al PrimeFourthUniversal.Compact.Row50.valid PrimeFourthUniversal.Compact.Row50.fits from CompactRow50
namespace FourthKernel.Moments.Row50
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue66:indexMoment 66=21196501998859584:=by
  have enough (offset:ℕ):50 < (terminal [(guard 50 284296581,0)] (build 50 284296581)).length ∧
      284296581+offset≤base 50+offset+(slot (terminal [(guard 50 284296581,0)] (build 50 284296581)) 50).1:=
    ⟨PrimeFourthUniversal.Compact.Row50.fits.1,by have z:=PrimeFourthUniversal.Compact.Row50.fits.2;omega⟩
  have e:=pure_index_moment (r:=66) (b:=284296581) (k:=50) (h:=0) (K:=75) (E:=28)
    base (by decide) (build 50 284296581) (guard 50 284296581) PrimeFourthUniversal.Compact.Row50.al PrimeFourthUniversal.Compact.Row50.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper50
  rw [PrimeFourthUniversal.Compact.Row50.pop.property,weighted_word] at e
  exact e
#print axioms residue66

set_option maxRecDepth 16000 in
theorem residue211:indexMoment 211=21196502410241401:=by
  have enough (offset:ℕ):50 < (terminal [(guard 50 284296581,0)] (build 50 284296581)).length ∧
      284296581+offset≤base 50+offset+(slot (terminal [(guard 50 284296581,0)] (build 50 284296581)) 50).1:=
    ⟨PrimeFourthUniversal.Compact.Row50.fits.1,by have z:=PrimeFourthUniversal.Compact.Row50.fits.2;omega⟩
  have e:=pure_index_moment (r:=211) (b:=284296581) (k:=50) (h:=2) (K:=75) (E:=28)
    base (by decide) (build 50 284296581) (guard 50 284296581) PrimeFourthUniversal.Compact.Row50.al PrimeFourthUniversal.Compact.Row50.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper50
  rw [PrimeFourthUniversal.Compact.Row50.pop.property,weighted_word] at e
  exact e
#print axioms residue211
end FourthKernel.Moments.Row50
