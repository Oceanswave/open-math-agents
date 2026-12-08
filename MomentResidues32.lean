import MomentKernel32
import CompactRow32
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row32.al PrimeFourthUniversal.Compact.Row32.valid PrimeFourthUniversal.Compact.Row32.fits from CompactRow32
namespace FourthKernel.Moments.Row32
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue48:indexMoment 48=262389275157505:=by
  have enough (offset:ℕ):32 < (terminal [(guard 32 33589595,0)] (build 32 33589595)).length ∧
      33589595+offset≤base 32+offset+(slot (terminal [(guard 32 33589595,0)] (build 32 33589595)) 32).1:=
    ⟨PrimeFourthUniversal.Compact.Row32.fits.1,by have z:=PrimeFourthUniversal.Compact.Row32.fits.2;omega⟩
  have e:=pure_index_moment (r:=48) (b:=33589595) (k:=32) (h:=0) (K:=75) (E:=25)
    base (by decide) (build 32 33589595) (guard 32 33589595) PrimeFourthUniversal.Compact.Row32.al PrimeFourthUniversal.Compact.Row32.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper32
  rw [PrimeFourthUniversal.Compact.Row32.pop.property,weighted_word] at e
  exact e
#print axioms residue48

set_option maxRecDepth 16000 in
theorem residue129:indexMoment 129=262389275157505:=by
  have enough (offset:ℕ):32 < (terminal [(guard 32 33589595,0)] (build 32 33589595)).length ∧
      33589595+offset≤base 32+offset+(slot (terminal [(guard 32 33589595,0)] (build 32 33589595)) 32).1:=
    ⟨PrimeFourthUniversal.Compact.Row32.fits.1,by have z:=PrimeFourthUniversal.Compact.Row32.fits.2;omega⟩
  have e:=pure_index_moment (r:=129) (b:=33589595) (k:=32) (h:=0) (K:=75) (E:=25)
    base (by decide) (build 32 33589595) (guard 32 33589595) PrimeFourthUniversal.Compact.Row32.al PrimeFourthUniversal.Compact.Row32.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper32
  rw [PrimeFourthUniversal.Compact.Row32.pop.property,weighted_word] at e
  exact e
#print axioms residue129

set_option maxRecDepth 16000 in
theorem residue193:indexMoment 193=262389320811022:=by
  have enough (offset:ℕ):32 < (terminal [(guard 32 33589595,0)] (build 32 33589595)).length ∧
      33589595+offset≤base 32+offset+(slot (terminal [(guard 32 33589595,0)] (build 32 33589595)) 32).1:=
    ⟨PrimeFourthUniversal.Compact.Row32.fits.1,by have z:=PrimeFourthUniversal.Compact.Row32.fits.2;omega⟩
  have e:=pure_index_moment (r:=193) (b:=33589595) (k:=32) (h:=2) (K:=75) (E:=25)
    base (by decide) (build 32 33589595) (guard 32 33589595) PrimeFourthUniversal.Compact.Row32.al PrimeFourthUniversal.Compact.Row32.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper32
  rw [PrimeFourthUniversal.Compact.Row32.pop.property,weighted_word] at e
  exact e
#print axioms residue193
end FourthKernel.Moments.Row32
