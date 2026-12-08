import MomentKernel21
import CompactRow21
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row21.al PrimeFourthUniversal.Compact.Row21.valid PrimeFourthUniversal.Compact.Row21.fits from CompactRow21
namespace FourthKernel.Moments.Row21
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue37:indexMoment 37=5986023974115:=by
  have enough (offset:ℕ):21 < (terminal [(guard 21 5247412,0)] (build 21 5247412)).length ∧
      5247412+offset≤base 21+offset+(slot (terminal [(guard 21 5247412,0)] (build 21 5247412)) 21).1:=
    ⟨PrimeFourthUniversal.Compact.Row21.fits.1,by have z:=PrimeFourthUniversal.Compact.Row21.fits.2;omega⟩
  have e:=pure_index_moment (r:=37) (b:=5247412) (k:=21) (h:=0) (K:=75) (E:=22)
    base (by decide) (build 21 5247412) (guard 21 5247412) PrimeFourthUniversal.Compact.Row21.al PrimeFourthUniversal.Compact.Row21.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper21
  rw [PrimeFourthUniversal.Compact.Row21.pop.property,weighted_word] at e
  exact e
#print axioms residue37

set_option maxRecDepth 16000 in
theorem residue118:indexMoment 118=5986023974115:=by
  have enough (offset:ℕ):21 < (terminal [(guard 21 5247412,0)] (build 21 5247412)).length ∧
      5247412+offset≤base 21+offset+(slot (terminal [(guard 21 5247412,0)] (build 21 5247412)) 21).1:=
    ⟨PrimeFourthUniversal.Compact.Row21.fits.1,by have z:=PrimeFourthUniversal.Compact.Row21.fits.2;omega⟩
  have e:=pure_index_moment (r:=118) (b:=5247412) (k:=21) (h:=0) (K:=75) (E:=22)
    base (by decide) (build 21 5247412) (guard 21 5247412) PrimeFourthUniversal.Compact.Row21.al PrimeFourthUniversal.Compact.Row21.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper21
  rw [PrimeFourthUniversal.Compact.Row21.pop.property,weighted_word] at e
  exact e
#print axioms residue118

set_option maxRecDepth 16000 in
theorem residue182:indexMoment 182=5986030803052:=by
  have enough (offset:ℕ):21 < (terminal [(guard 21 5247412,0)] (build 21 5247412)).length ∧
      5247412+offset≤base 21+offset+(slot (terminal [(guard 21 5247412,0)] (build 21 5247412)) 21).1:=
    ⟨PrimeFourthUniversal.Compact.Row21.fits.1,by have z:=PrimeFourthUniversal.Compact.Row21.fits.2;omega⟩
  have e:=pure_index_moment (r:=182) (b:=5247412) (k:=21) (h:=2) (K:=75) (E:=22)
    base (by decide) (build 21 5247412) (guard 21 5247412) PrimeFourthUniversal.Compact.Row21.al PrimeFourthUniversal.Compact.Row21.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper21
  rw [PrimeFourthUniversal.Compact.Row21.pop.property,weighted_word] at e
  exact e
#print axioms residue182
end FourthKernel.Moments.Row21
