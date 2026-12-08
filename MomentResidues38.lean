import MomentKernel38
import CompactRow38
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row38.al PrimeFourthUniversal.Compact.Row38.valid PrimeFourthUniversal.Compact.Row38.fits from CompactRow38
namespace FourthKernel.Moments.Row38
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue54:indexMoment 54=1373649193707370:=by
  have enough (offset:ℕ):38 < (terminal [(guard 38 87484457,0)] (build 38 87484457)).length ∧
      87484457+offset≤base 38+offset+(slot (terminal [(guard 38 87484457,0)] (build 38 87484457)) 38).1:=
    ⟨PrimeFourthUniversal.Compact.Row38.fits.1,by have z:=PrimeFourthUniversal.Compact.Row38.fits.2;omega⟩
  have e:=pure_index_moment (r:=54) (b:=87484457) (k:=38) (h:=0) (K:=75) (E:=26)
    base (by decide) (build 38 87484457) (guard 38 87484457) PrimeFourthUniversal.Compact.Row38.al PrimeFourthUniversal.Compact.Row38.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper38
  rw [PrimeFourthUniversal.Compact.Row38.pop.property,weighted_word] at e
  exact e
#print axioms residue54

set_option maxRecDepth 16000 in
theorem residue135:indexMoment 135=1373649193707370:=by
  have enough (offset:ℕ):38 < (terminal [(guard 38 87484457,0)] (build 38 87484457)).length ∧
      87484457+offset≤base 38+offset+(slot (terminal [(guard 38 87484457,0)] (build 38 87484457)) 38).1:=
    ⟨PrimeFourthUniversal.Compact.Row38.fits.1,by have z:=PrimeFourthUniversal.Compact.Row38.fits.2;omega⟩
  have e:=pure_index_moment (r:=135) (b:=87484457) (k:=38) (h:=0) (K:=75) (E:=26)
    base (by decide) (build 38 87484457) (guard 38 87484457) PrimeFourthUniversal.Compact.Row38.al PrimeFourthUniversal.Compact.Row38.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper38
  rw [PrimeFourthUniversal.Compact.Row38.pop.property,weighted_word] at e
  exact e
#print axioms residue135

set_option maxRecDepth 16000 in
theorem residue199:indexMoment 199=1373649298291695:=by
  have enough (offset:ℕ):38 < (terminal [(guard 38 87484457,0)] (build 38 87484457)).length ∧
      87484457+offset≤base 38+offset+(slot (terminal [(guard 38 87484457,0)] (build 38 87484457)) 38).1:=
    ⟨PrimeFourthUniversal.Compact.Row38.fits.1,by have z:=PrimeFourthUniversal.Compact.Row38.fits.2;omega⟩
  have e:=pure_index_moment (r:=199) (b:=87484457) (k:=38) (h:=2) (K:=75) (E:=26)
    base (by decide) (build 38 87484457) (guard 38 87484457) PrimeFourthUniversal.Compact.Row38.al PrimeFourthUniversal.Compact.Row38.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper38
  rw [PrimeFourthUniversal.Compact.Row38.pop.property,weighted_word] at e
  exact e
#print axioms residue199
end FourthKernel.Moments.Row38
