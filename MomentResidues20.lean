import MomentKernel20
import CompactRow20
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row20.al PrimeFourthUniversal.Compact.Row20.valid PrimeFourthUniversal.Compact.Row20.fits from CompactRow20
namespace FourthKernel.Moments.Row20
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue36:indexMoment 36=4005077008066:=by
  have enough (offset:ℕ):20 < (terminal [(guard 20 4550860,0)] (build 20 4550860)).length ∧
      4550860+offset≤base 20+offset+(slot (terminal [(guard 20 4550860,0)] (build 20 4550860)) 20).1:=
    ⟨PrimeFourthUniversal.Compact.Row20.fits.1,by have z:=PrimeFourthUniversal.Compact.Row20.fits.2;omega⟩
  have e:=pure_index_moment (r:=36) (b:=4550860) (k:=20) (h:=0) (K:=75) (E:=22)
    base (by decide) (build 20 4550860) (guard 20 4550860) PrimeFourthUniversal.Compact.Row20.al PrimeFourthUniversal.Compact.Row20.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper20
  rw [PrimeFourthUniversal.Compact.Row20.pop.property,weighted_word] at e
  exact e
#print axioms residue36

set_option maxRecDepth 16000 in
theorem residue117:indexMoment 117=4005077008066:=by
  have enough (offset:ℕ):20 < (terminal [(guard 20 4550860,0)] (build 20 4550860)).length ∧
      4550860+offset≤base 20+offset+(slot (terminal [(guard 20 4550860,0)] (build 20 4550860)) 20).1:=
    ⟨PrimeFourthUniversal.Compact.Row20.fits.1,by have z:=PrimeFourthUniversal.Compact.Row20.fits.2;omega⟩
  have e:=pure_index_moment (r:=117) (b:=4550860) (k:=20) (h:=0) (K:=75) (E:=22)
    base (by decide) (build 20 4550860) (guard 20 4550860) PrimeFourthUniversal.Compact.Row20.al PrimeFourthUniversal.Compact.Row20.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper20
  rw [PrimeFourthUniversal.Compact.Row20.pop.property,weighted_word] at e
  exact e
#print axioms residue117

set_option maxRecDepth 16000 in
theorem residue181:indexMoment 181=4005082583349:=by
  have enough (offset:ℕ):20 < (terminal [(guard 20 4550860,0)] (build 20 4550860)).length ∧
      4550860+offset≤base 20+offset+(slot (terminal [(guard 20 4550860,0)] (build 20 4550860)) 20).1:=
    ⟨PrimeFourthUniversal.Compact.Row20.fits.1,by have z:=PrimeFourthUniversal.Compact.Row20.fits.2;omega⟩
  have e:=pure_index_moment (r:=181) (b:=4550860) (k:=20) (h:=2) (K:=75) (E:=22)
    base (by decide) (build 20 4550860) (guard 20 4550860) PrimeFourthUniversal.Compact.Row20.al PrimeFourthUniversal.Compact.Row20.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper20
  rw [PrimeFourthUniversal.Compact.Row20.pop.property,weighted_word] at e
  exact e
#print axioms residue181
end FourthKernel.Moments.Row20
