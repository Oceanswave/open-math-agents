import MomentKernel45
import CompactRow45
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row45.al PrimeFourthUniversal.Compact.Row45.valid PrimeFourthUniversal.Compact.Row45.fits from CompactRow45
namespace FourthKernel.Moments.Row45
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue61:indexMoment 61=7392471753256561:=by
  have enough (offset:ℕ):45 < (terminal [(guard 45 162771074,0)] (build 45 162771074)).length ∧
      162771074+offset≤base 45+offset+(slot (terminal [(guard 45 162771074,0)] (build 45 162771074)) 45).1:=
    ⟨PrimeFourthUniversal.Compact.Row45.fits.1,by have z:=PrimeFourthUniversal.Compact.Row45.fits.2;omega⟩
  have e:=pure_index_moment (r:=61) (b:=162771074) (k:=45) (h:=0) (K:=75) (E:=27)
    base (by decide) (build 45 162771074) (guard 45 162771074) PrimeFourthUniversal.Compact.Row45.al PrimeFourthUniversal.Compact.Row45.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper45
  rw [PrimeFourthUniversal.Compact.Row45.pop.property,weighted_word] at e
  exact e
#print axioms residue61

set_option maxRecDepth 16000 in
theorem residue142:indexMoment 142=7392471753256561:=by
  have enough (offset:ℕ):45 < (terminal [(guard 45 162771074,0)] (build 45 162771074)).length ∧
      162771074+offset≤base 45+offset+(slot (terminal [(guard 45 162771074,0)] (build 45 162771074)) 45).1:=
    ⟨PrimeFourthUniversal.Compact.Row45.fits.1,by have z:=PrimeFourthUniversal.Compact.Row45.fits.2;omega⟩
  have e:=pure_index_moment (r:=142) (b:=162771074) (k:=45) (h:=0) (K:=75) (E:=27)
    base (by decide) (build 45 162771074) (guard 45 162771074) PrimeFourthUniversal.Compact.Row45.al PrimeFourthUniversal.Compact.Row45.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper45
  rw [PrimeFourthUniversal.Compact.Row45.pop.property,weighted_word] at e
  exact e
#print axioms residue142

set_option maxRecDepth 16000 in
theorem residue206:indexMoment 206=7392471996113706:=by
  have enough (offset:ℕ):45 < (terminal [(guard 45 162771074,0)] (build 45 162771074)).length ∧
      162771074+offset≤base 45+offset+(slot (terminal [(guard 45 162771074,0)] (build 45 162771074)) 45).1:=
    ⟨PrimeFourthUniversal.Compact.Row45.fits.1,by have z:=PrimeFourthUniversal.Compact.Row45.fits.2;omega⟩
  have e:=pure_index_moment (r:=206) (b:=162771074) (k:=45) (h:=2) (K:=75) (E:=27)
    base (by decide) (build 45 162771074) (guard 45 162771074) PrimeFourthUniversal.Compact.Row45.al PrimeFourthUniversal.Compact.Row45.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper45
  rw [PrimeFourthUniversal.Compact.Row45.pop.property,weighted_word] at e
  exact e
#print axioms residue206
end FourthKernel.Moments.Row45
