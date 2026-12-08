import MomentKernel14
import CompactRow14
import CertifiedIndexMoment
open private PrimeFourthUniversal.Compact.Row14.al PrimeFourthUniversal.Compact.Row14.valid PrimeFourthUniversal.Compact.Row14.fits from CompactRow14
namespace FourthKernel.Moments.Row14
open PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput FourthKernel.Tail

set_option maxRecDepth 16000 in
theorem residue30:indexMoment 30=375267108758:=by
  have enough (offset:ℕ):14 < (terminal [(guard 14 1737921,0)] (build 14 1737921)).length ∧
      1737921+offset≤base 14+offset+(slot (terminal [(guard 14 1737921,0)] (build 14 1737921)) 14).1:=
    ⟨PrimeFourthUniversal.Compact.Row14.fits.1,by have z:=PrimeFourthUniversal.Compact.Row14.fits.2;omega⟩
  have e:=pure_index_moment (r:=30) (b:=1737921) (k:=14) (h:=0) (K:=75) (E:=21)
    base (by decide) (build 14 1737921) (guard 14 1737921) PrimeFourthUniversal.Compact.Row14.al PrimeFourthUniversal.Compact.Row14.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper14
  rw [PrimeFourthUniversal.Compact.Row14.pop.property,weighted_word] at e
  exact e
#print axioms residue30

set_option maxRecDepth 16000 in
theorem residue95:indexMoment 95=375267108758:=by
  have enough (offset:ℕ):14 < (terminal [(guard 14 1737921,0)] (build 14 1737921)).length ∧
      1737921+offset≤base 14+offset+(slot (terminal [(guard 14 1737921,0)] (build 14 1737921)) 14).1:=
    ⟨PrimeFourthUniversal.Compact.Row14.fits.1,by have z:=PrimeFourthUniversal.Compact.Row14.fits.2;omega⟩
  have e:=pure_index_moment (r:=95) (b:=1737921) (k:=14) (h:=0) (K:=75) (E:=21)
    base (by decide) (build 14 1737921) (guard 14 1737921) PrimeFourthUniversal.Compact.Row14.al PrimeFourthUniversal.Compact.Row14.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper14
  rw [PrimeFourthUniversal.Compact.Row14.pop.property,weighted_word] at e
  exact e
#print axioms residue95

set_option maxRecDepth 16000 in
theorem residue111:indexMoment 111=375267108758:=by
  have enough (offset:ℕ):14 < (terminal [(guard 14 1737921,0)] (build 14 1737921)).length ∧
      1737921+offset≤base 14+offset+(slot (terminal [(guard 14 1737921,0)] (build 14 1737921)) 14).1:=
    ⟨PrimeFourthUniversal.Compact.Row14.fits.1,by have z:=PrimeFourthUniversal.Compact.Row14.fits.2;omega⟩
  have e:=pure_index_moment (r:=111) (b:=1737921) (k:=14) (h:=0) (K:=75) (E:=21)
    base (by decide) (build 14 1737921) (guard 14 1737921) PrimeFourthUniversal.Compact.Row14.al PrimeFourthUniversal.Compact.Row14.valid (by decide +kernel)
    (by decide +kernel) (enough 0) (by decide) (by decide) (by decide +kernel) Grow.upper14
  rw [PrimeFourthUniversal.Compact.Row14.pop.property,weighted_word] at e
  exact e
#print axioms residue111

set_option maxRecDepth 16000 in
theorem residue159:indexMoment 159=375268779691:=by
  have enough (offset:ℕ):14 < (terminal [(guard 14 1737921,0)] (build 14 1737921)).length ∧
      1737921+offset≤base 14+offset+(slot (terminal [(guard 14 1737921,0)] (build 14 1737921)) 14).1:=
    ⟨PrimeFourthUniversal.Compact.Row14.fits.1,by have z:=PrimeFourthUniversal.Compact.Row14.fits.2;omega⟩
  have e:=pure_index_moment (r:=159) (b:=1737921) (k:=14) (h:=2) (K:=75) (E:=21)
    base (by decide) (build 14 1737921) (guard 14 1737921) PrimeFourthUniversal.Compact.Row14.al PrimeFourthUniversal.Compact.Row14.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper14
  rw [PrimeFourthUniversal.Compact.Row14.pop.property,weighted_word] at e
  exact e
#print axioms residue159

set_option maxRecDepth 16000 in
theorem residue175:indexMoment 175=375268779691:=by
  have enough (offset:ℕ):14 < (terminal [(guard 14 1737921,0)] (build 14 1737921)).length ∧
      1737921+offset≤base 14+offset+(slot (terminal [(guard 14 1737921,0)] (build 14 1737921)) 14).1:=
    ⟨PrimeFourthUniversal.Compact.Row14.fits.1,by have z:=PrimeFourthUniversal.Compact.Row14.fits.2;omega⟩
  have e:=pure_index_moment (r:=175) (b:=1737921) (k:=14) (h:=2) (K:=75) (E:=21)
    base (by decide) (build 14 1737921) (guard 14 1737921) PrimeFourthUniversal.Compact.Row14.al PrimeFourthUniversal.Compact.Row14.valid (by decide +kernel)
    (by decide +kernel) (enough 2) (by decide) (by decide) (by decide +kernel) Grow.upper14
  rw [PrimeFourthUniversal.Compact.Row14.pop.property,weighted_word] at e
  exact e
#print axioms residue175
end FourthKernel.Moments.Row14
