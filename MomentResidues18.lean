import MomentKernel18
import CompactRow18
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row18.al PrimeFourthUniversal.Compact.Row18.valid PrimeFourthUniversal.Compact.Row18.fits from CompactRow18
namespace FourthKernel.Moments.Row18
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue34:indexMoment 34=1774731068601:=by
  have enough (offset:ℕ):18 < (terminal [(guard 18 3211149,0)] (build 18 3211149)).length ∧
      3211149+offset≤base 18+offset+(slot (terminal [(guard 18 3211149,0)] (build 18 3211149)) 18).1:=
    ⟨PrimeFourthUniversal.Compact.Row18.fits.1,by have z:=PrimeFourthUniversal.Compact.Row18.fits.2;omega⟩
  have e:=pure_index_moment (r:=34) (b:=3211149) (k:=18) (h:=0) (K:=75) (E:=22)
    base (by decide) (build 18 3211149) (guard 18 3211149) PrimeFourthUniversal.Compact.Row18.al PrimeFourthUniversal.Compact.Row18.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper18
  rw [PrimeFourthUniversal.Compact.Row18.pop.property,weighted_word] at e
  exact e
#print axioms residue34

set_option maxRecDepth 16000 in
theorem residue115:indexMoment 115=1774731068601:=by
  have enough (offset:ℕ):18 < (terminal [(guard 18 3211149,0)] (build 18 3211149)).length ∧
      3211149+offset≤base 18+offset+(slot (terminal [(guard 18 3211149,0)] (build 18 3211149)) 18).1:=
    ⟨PrimeFourthUniversal.Compact.Row18.fits.1,by have z:=PrimeFourthUniversal.Compact.Row18.fits.2;omega⟩
  have e:=pure_index_moment (r:=115) (b:=3211149) (k:=18) (h:=0) (K:=75) (E:=22)
    base (by decide) (build 18 3211149) (guard 18 3211149) PrimeFourthUniversal.Compact.Row18.al PrimeFourthUniversal.Compact.Row18.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper18
  rw [PrimeFourthUniversal.Compact.Row18.pop.property,weighted_word] at e
  exact e
#print axioms residue115

set_option maxRecDepth 16000 in
theorem residue179:indexMoment 179=1774734770690:=by
  have enough (offset:ℕ):18 < (terminal [(guard 18 3211149,0)] (build 18 3211149)).length ∧
      3211149+offset≤base 18+offset+(slot (terminal [(guard 18 3211149,0)] (build 18 3211149)) 18).1:=
    ⟨PrimeFourthUniversal.Compact.Row18.fits.1,by have z:=PrimeFourthUniversal.Compact.Row18.fits.2;omega⟩
  have e:=pure_index_moment (r:=179) (b:=3211149) (k:=18) (h:=2) (K:=75) (E:=22)
    base (by decide) (build 18 3211149) (guard 18 3211149) PrimeFourthUniversal.Compact.Row18.al PrimeFourthUniversal.Compact.Row18.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper18
  rw [PrimeFourthUniversal.Compact.Row18.pop.property,weighted_word] at e
  exact e
#print axioms residue179
end FourthKernel.Moments.Row18
