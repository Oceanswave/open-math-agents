import MomentKernel15
import CompactRow15
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row15.al PrimeFourthUniversal.Compact.Row15.valid PrimeFourthUniversal.Compact.Row15.fits from CompactRow15
namespace FourthKernel.Moments.Row15
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue31:indexMoment 31=546758555039:=by
  have enough (offset:ℕ):15 < (terminal [(guard 15 2020438,0)] (build 15 2020438)).length ∧
      2020438+offset≤base 15+offset+(slot (terminal [(guard 15 2020438,0)] (build 15 2020438)) 15).1:=
    ⟨PrimeFourthUniversal.Compact.Row15.fits.1,by have z:=PrimeFourthUniversal.Compact.Row15.fits.2;omega⟩
  have e:=pure_index_moment (r:=31) (b:=2020438) (k:=15) (h:=0) (K:=75) (E:=21)
    base (by decide) (build 15 2020438) (guard 15 2020438) PrimeFourthUniversal.Compact.Row15.al PrimeFourthUniversal.Compact.Row15.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper15
  rw [PrimeFourthUniversal.Compact.Row15.pop.property,weighted_word] at e
  exact e
#print axioms residue31

set_option maxRecDepth 16000 in
theorem residue96:indexMoment 96=546758555039:=by
  have enough (offset:ℕ):15 < (terminal [(guard 15 2020438,0)] (build 15 2020438)).length ∧
      2020438+offset≤base 15+offset+(slot (terminal [(guard 15 2020438,0)] (build 15 2020438)) 15).1:=
    ⟨PrimeFourthUniversal.Compact.Row15.fits.1,by have z:=PrimeFourthUniversal.Compact.Row15.fits.2;omega⟩
  have e:=pure_index_moment (r:=96) (b:=2020438) (k:=15) (h:=0) (K:=75) (E:=21)
    base (by decide) (build 15 2020438) (guard 15 2020438) PrimeFourthUniversal.Compact.Row15.al PrimeFourthUniversal.Compact.Row15.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper15
  rw [PrimeFourthUniversal.Compact.Row15.pop.property,weighted_word] at e
  exact e
#print axioms residue96

set_option maxRecDepth 16000 in
theorem residue112:indexMoment 112=546758555039:=by
  have enough (offset:ℕ):15 < (terminal [(guard 15 2020438,0)] (build 15 2020438)).length ∧
      2020438+offset≤base 15+offset+(slot (terminal [(guard 15 2020438,0)] (build 15 2020438)) 15).1:=
    ⟨PrimeFourthUniversal.Compact.Row15.fits.1,by have z:=PrimeFourthUniversal.Compact.Row15.fits.2;omega⟩
  have e:=pure_index_moment (r:=112) (b:=2020438) (k:=15) (h:=0) (K:=75) (E:=21)
    base (by decide) (build 15 2020438) (guard 15 2020438) PrimeFourthUniversal.Compact.Row15.al PrimeFourthUniversal.Compact.Row15.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper15
  rw [PrimeFourthUniversal.Compact.Row15.pop.property,weighted_word] at e
  exact e
#print axioms residue112

set_option maxRecDepth 16000 in
theorem residue160:indexMoment 160=546760587348:=by
  have enough (offset:ℕ):15 < (terminal [(guard 15 2020438,0)] (build 15 2020438)).length ∧
      2020438+offset≤base 15+offset+(slot (terminal [(guard 15 2020438,0)] (build 15 2020438)) 15).1:=
    ⟨PrimeFourthUniversal.Compact.Row15.fits.1,by have z:=PrimeFourthUniversal.Compact.Row15.fits.2;omega⟩
  have e:=pure_index_moment (r:=160) (b:=2020438) (k:=15) (h:=2) (K:=75) (E:=21)
    base (by decide) (build 15 2020438) (guard 15 2020438) PrimeFourthUniversal.Compact.Row15.al PrimeFourthUniversal.Compact.Row15.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper15
  rw [PrimeFourthUniversal.Compact.Row15.pop.property,weighted_word] at e
  exact e
#print axioms residue160

set_option maxRecDepth 16000 in
theorem residue176:indexMoment 176=546760587348:=by
  have enough (offset:ℕ):15 < (terminal [(guard 15 2020438,0)] (build 15 2020438)).length ∧
      2020438+offset≤base 15+offset+(slot (terminal [(guard 15 2020438,0)] (build 15 2020438)) 15).1:=
    ⟨PrimeFourthUniversal.Compact.Row15.fits.1,by have z:=PrimeFourthUniversal.Compact.Row15.fits.2;omega⟩
  have e:=pure_index_moment (r:=176) (b:=2020438) (k:=15) (h:=2) (K:=75) (E:=21)
    base (by decide) (build 15 2020438) (guard 15 2020438) PrimeFourthUniversal.Compact.Row15.al PrimeFourthUniversal.Compact.Row15.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper15
  rw [PrimeFourthUniversal.Compact.Row15.pop.property,weighted_word] at e
  exact e
#print axioms residue176
end FourthKernel.Moments.Row15
