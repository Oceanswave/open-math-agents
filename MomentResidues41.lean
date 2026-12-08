import MomentKernel41
import CompactRow41
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row41.al PrimeFourthUniversal.Compact.Row41.valid PrimeFourthUniversal.Compact.Row41.fits from CompactRow41
namespace FourthKernel.Moments.Row41
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue57:indexMoment 57=2922026983828874:=by
  have enough (offset:ℕ):41 < (terminal [(guard 41 127415735,0)] (build 41 127415735)).length ∧
      127415735+offset≤base 41+offset+(slot (terminal [(guard 41 127415735,0)] (build 41 127415735)) 41).1:=
    ⟨PrimeFourthUniversal.Compact.Row41.fits.1,by have z:=PrimeFourthUniversal.Compact.Row41.fits.2;omega⟩
  have e:=pure_index_moment (r:=57) (b:=127415735) (k:=41) (h:=0) (K:=75) (E:=27)
    base (by decide) (build 41 127415735) (guard 41 127415735) PrimeFourthUniversal.Compact.Row41.al PrimeFourthUniversal.Compact.Row41.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper41
  rw [PrimeFourthUniversal.Compact.Row41.pop.property,weighted_word] at e
  exact e
#print axioms residue57

set_option maxRecDepth 16000 in
theorem residue138:indexMoment 138=2922026983828874:=by
  have enough (offset:ℕ):41 < (terminal [(guard 41 127415735,0)] (build 41 127415735)).length ∧
      127415735+offset≤base 41+offset+(slot (terminal [(guard 41 127415735,0)] (build 41 127415735)) 41).1:=
    ⟨PrimeFourthUniversal.Compact.Row41.fits.1,by have z:=PrimeFourthUniversal.Compact.Row41.fits.2;omega⟩
  have e:=pure_index_moment (r:=138) (b:=127415735) (k:=41) (h:=0) (K:=75) (E:=27)
    base (by decide) (build 41 127415735) (guard 41 127415735) PrimeFourthUniversal.Compact.Row41.al PrimeFourthUniversal.Compact.Row41.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper41
  rw [PrimeFourthUniversal.Compact.Row41.pop.property,weighted_word] at e
  exact e
#print axioms residue138

set_option maxRecDepth 16000 in
theorem residue202:indexMoment 202=2922027136441709:=by
  have enough (offset:ℕ):41 < (terminal [(guard 41 127415735,0)] (build 41 127415735)).length ∧
      127415735+offset≤base 41+offset+(slot (terminal [(guard 41 127415735,0)] (build 41 127415735)) 41).1:=
    ⟨PrimeFourthUniversal.Compact.Row41.fits.1,by have z:=PrimeFourthUniversal.Compact.Row41.fits.2;omega⟩
  have e:=pure_index_moment (r:=202) (b:=127415735) (k:=41) (h:=2) (K:=75) (E:=27)
    base (by decide) (build 41 127415735) (guard 41 127415735) PrimeFourthUniversal.Compact.Row41.al PrimeFourthUniversal.Compact.Row41.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper41
  rw [PrimeFourthUniversal.Compact.Row41.pop.property,weighted_word] at e
  exact e
#print axioms residue202
end FourthKernel.Moments.Row41
