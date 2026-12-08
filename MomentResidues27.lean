import MomentKernel27
import CompactRow27
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row27.al PrimeFourthUniversal.Compact.Row27.valid PrimeFourthUniversal.Compact.Row27.fits from CompactRow27
namespace FourthKernel.Moments.Row27
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue43:indexMoment 43=54652186650517:=by
  have enough (offset:ℕ):27 < (terminal [(guard 27 14091985,0)] (build 27 14091985)).length ∧
      14091985+offset≤base 27+offset+(slot (terminal [(guard 27 14091985,0)] (build 27 14091985)) 27).1:=
    ⟨PrimeFourthUniversal.Compact.Row27.fits.1,by have z:=PrimeFourthUniversal.Compact.Row27.fits.2;omega⟩
  have e:=pure_index_moment (r:=43) (b:=14091985) (k:=27) (h:=0) (K:=75) (E:=24)
    base (by decide) (build 27 14091985) (guard 27 14091985) PrimeFourthUniversal.Compact.Row27.al PrimeFourthUniversal.Compact.Row27.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper27
  rw [PrimeFourthUniversal.Compact.Row27.pop.property,weighted_word] at e
  exact e
#print axioms residue43

set_option maxRecDepth 16000 in
theorem residue124:indexMoment 124=54652186650517:=by
  have enough (offset:ℕ):27 < (terminal [(guard 27 14091985,0)] (build 27 14091985)).length ∧
      14091985+offset≤base 27+offset+(slot (terminal [(guard 27 14091985,0)] (build 27 14091985)) 27).1:=
    ⟨PrimeFourthUniversal.Compact.Row27.fits.1,by have z:=PrimeFourthUniversal.Compact.Row27.fits.2;omega⟩
  have e:=pure_index_moment (r:=124) (b:=14091985) (k:=27) (h:=0) (K:=75) (E:=24)
    base (by decide) (build 27 14091985) (guard 27 14091985) PrimeFourthUniversal.Compact.Row27.al PrimeFourthUniversal.Compact.Row27.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper27
  rw [PrimeFourthUniversal.Compact.Row27.pop.property,weighted_word] at e
  exact e
#print axioms residue124

set_option maxRecDepth 16000 in
theorem residue188:indexMoment 188=54652207430844:=by
  have enough (offset:ℕ):27 < (terminal [(guard 27 14091985,0)] (build 27 14091985)).length ∧
      14091985+offset≤base 27+offset+(slot (terminal [(guard 27 14091985,0)] (build 27 14091985)) 27).1:=
    ⟨PrimeFourthUniversal.Compact.Row27.fits.1,by have z:=PrimeFourthUniversal.Compact.Row27.fits.2;omega⟩
  have e:=pure_index_moment (r:=188) (b:=14091985) (k:=27) (h:=2) (K:=75) (E:=24)
    base (by decide) (build 27 14091985) (guard 27 14091985) PrimeFourthUniversal.Compact.Row27.al PrimeFourthUniversal.Compact.Row27.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper27
  rw [PrimeFourthUniversal.Compact.Row27.pop.property,weighted_word] at e
  exact e
#print axioms residue188
end FourthKernel.Moments.Row27
