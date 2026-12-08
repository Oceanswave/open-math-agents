import MomentKernel46
import CompactRow46
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row46.al PrimeFourthUniversal.Compact.Row46.valid PrimeFourthUniversal.Compact.Row46.fits from CompactRow46
namespace FourthKernel.Moments.Row46
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue62:indexMoment 62=9204400894926072:=by
  have enough (offset:ℕ):46 < (terminal [(guard 46 184588217,0)] (build 46 184588217)).length ∧
      184588217+offset≤base 46+offset+(slot (terminal [(guard 46 184588217,0)] (build 46 184588217)) 46).1:=
    ⟨PrimeFourthUniversal.Compact.Row46.fits.1,by have z:=PrimeFourthUniversal.Compact.Row46.fits.2;omega⟩
  have e:=pure_index_moment (r:=62) (b:=184588217) (k:=46) (h:=0) (K:=75) (E:=27)
    base (by decide) (build 46 184588217) (guard 46 184588217) PrimeFourthUniversal.Compact.Row46.al PrimeFourthUniversal.Compact.Row46.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper46
  rw [PrimeFourthUniversal.Compact.Row46.pop.property,weighted_word] at e
  exact e
#print axioms residue62

set_option maxRecDepth 16000 in
theorem residue143:indexMoment 143=9204400894926072:=by
  have enough (offset:ℕ):46 < (terminal [(guard 46 184588217,0)] (build 46 184588217)).length ∧
      184588217+offset≤base 46+offset+(slot (terminal [(guard 46 184588217,0)] (build 46 184588217)) 46).1:=
    ⟨PrimeFourthUniversal.Compact.Row46.fits.1,by have z:=PrimeFourthUniversal.Compact.Row46.fits.2;omega⟩
  have e:=pure_index_moment (r:=143) (b:=184588217) (k:=46) (h:=0) (K:=75) (E:=27)
    base (by decide) (build 46 184588217) (guard 46 184588217) PrimeFourthUniversal.Compact.Row46.al PrimeFourthUniversal.Compact.Row46.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper46
  rw [PrimeFourthUniversal.Compact.Row46.pop.property,weighted_word] at e
  exact e
#print axioms residue143

set_option maxRecDepth 16000 in
theorem residue207:indexMoment 207=9204401165941765:=by
  have enough (offset:ℕ):46 < (terminal [(guard 46 184588217,0)] (build 46 184588217)).length ∧
      184588217+offset≤base 46+offset+(slot (terminal [(guard 46 184588217,0)] (build 46 184588217)) 46).1:=
    ⟨PrimeFourthUniversal.Compact.Row46.fits.1,by have z:=PrimeFourthUniversal.Compact.Row46.fits.2;omega⟩
  have e:=pure_index_moment (r:=207) (b:=184588217) (k:=46) (h:=2) (K:=75) (E:=27)
    base (by decide) (build 46 184588217) (guard 46 184588217) PrimeFourthUniversal.Compact.Row46.al PrimeFourthUniversal.Compact.Row46.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper46
  rw [PrimeFourthUniversal.Compact.Row46.pop.property,weighted_word] at e
  exact e
#print axioms residue207
end FourthKernel.Moments.Row46
