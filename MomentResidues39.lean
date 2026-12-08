import MomentKernel39
import CompactRow39
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row39.al PrimeFourthUniversal.Compact.Row39.valid PrimeFourthUniversal.Compact.Row39.fits from CompactRow39
namespace FourthKernel.Moments.Row39
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue55:indexMoment 55=1777180400372529:=by
  have enough (offset:ℕ):39 < (terminal [(guard 39 99764855,0)] (build 39 99764855)).length ∧
      99764855+offset≤base 39+offset+(slot (terminal [(guard 39 99764855,0)] (build 39 99764855)) 39).1:=
    ⟨PrimeFourthUniversal.Compact.Row39.fits.1,by have z:=PrimeFourthUniversal.Compact.Row39.fits.2;omega⟩
  have e:=pure_index_moment (r:=55) (b:=99764855) (k:=39) (h:=0) (K:=75) (E:=26)
    base (by decide) (build 39 99764855) (guard 39 99764855) PrimeFourthUniversal.Compact.Row39.al PrimeFourthUniversal.Compact.Row39.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper39
  rw [PrimeFourthUniversal.Compact.Row39.pop.property,weighted_word] at e
  exact e
#print axioms residue55

set_option maxRecDepth 16000 in
theorem residue136:indexMoment 136=1777180400372529:=by
  have enough (offset:ℕ):39 < (terminal [(guard 39 99764855,0)] (build 39 99764855)).length ∧
      99764855+offset≤base 39+offset+(slot (terminal [(guard 39 99764855,0)] (build 39 99764855)) 39).1:=
    ⟨PrimeFourthUniversal.Compact.Row39.fits.1,by have z:=PrimeFourthUniversal.Compact.Row39.fits.2;omega⟩
  have e:=pure_index_moment (r:=136) (b:=99764855) (k:=39) (h:=0) (K:=75) (E:=26)
    base (by decide) (build 39 99764855) (guard 39 99764855) PrimeFourthUniversal.Compact.Row39.al PrimeFourthUniversal.Compact.Row39.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper39
  rw [PrimeFourthUniversal.Compact.Row39.pop.property,weighted_word] at e
  exact e
#print axioms residue136

set_option maxRecDepth 16000 in
theorem residue200:indexMoment 200=1777180519352414:=by
  have enough (offset:ℕ):39 < (terminal [(guard 39 99764855,0)] (build 39 99764855)).length ∧
      99764855+offset≤base 39+offset+(slot (terminal [(guard 39 99764855,0)] (build 39 99764855)) 39).1:=
    ⟨PrimeFourthUniversal.Compact.Row39.fits.1,by have z:=PrimeFourthUniversal.Compact.Row39.fits.2;omega⟩
  have e:=pure_index_moment (r:=200) (b:=99764855) (k:=39) (h:=2) (K:=75) (E:=26)
    base (by decide) (build 39 99764855) (guard 39 99764855) PrimeFourthUniversal.Compact.Row39.al PrimeFourthUniversal.Compact.Row39.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper39
  rw [PrimeFourthUniversal.Compact.Row39.pop.property,weighted_word] at e
  exact e
#print axioms residue200
end FourthKernel.Moments.Row39
