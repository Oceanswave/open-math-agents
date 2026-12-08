import CompactRow36
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row36.al PrimeFourthUniversal.Compact.Row36.valid PrimeFourthUniversal.Compact.Row36.fits from CompactRow36
namespace FourthKernel.RunStatistics.RunBandRow36
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 36 64962389) 36 42475590
theorem band52:Band 52 22486799 64962389 word:=by
  have E:=pure_band (r:=52) (k:=36) (b:=64962389) (h:=0) (K:=75) base (by decide) (build 36 64962389) (guard 36 64962389) PrimeFourthUniversal.Compact.Row36.al PrimeFourthUniversal.Compact.Row36.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row36.fits.1,by have z:=PrimeFourthUniversal.Compact.Row36.fits.2; omega⟩ (by decide) (by decide) Grow.upper36
  exact E
theorem band133:Band 133 22486799 64962389 word:=by
  have E:=pure_band (r:=133) (k:=36) (b:=64962389) (h:=0) (K:=75) base (by decide) (build 36 64962389) (guard 36 64962389) PrimeFourthUniversal.Compact.Row36.al PrimeFourthUniversal.Compact.Row36.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row36.fits.1,by have z:=PrimeFourthUniversal.Compact.Row36.fits.2; omega⟩ (by decide) (by decide) Grow.upper36
  exact E
theorem band197:Band 197 22486801 64962391 word:=by
  have E:=pure_band (r:=197) (k:=36) (b:=64962389) (h:=2) (K:=75) base (by decide) (build 36 64962389) (guard 36 64962389) PrimeFourthUniversal.Compact.Row36.al PrimeFourthUniversal.Compact.Row36.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row36.fits.1,by have z:=PrimeFourthUniversal.Compact.Row36.fits.2; omega⟩ (by decide) (by decide) Grow.upper36
  exact E
#print axioms band52
end FourthKernel.RunStatistics.RunBandRow36
