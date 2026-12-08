import CompactRow43
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row43.al PrimeFourthUniversal.Compact.Row43.valid PrimeFourthUniversal.Compact.Row43.fits from CompactRow43
namespace FourthKernel.RunStatistics.RunBandRow43
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 43 162130720) 43 103025659
theorem band59:Band 59 59105061 162130720 word:=by
  have E:=pure_band (r:=59) (k:=43) (b:=162130720) (h:=0) (K:=75) base (by decide) (build 43 162130720) (guard 43 162130720) PrimeFourthUniversal.Compact.Row43.al PrimeFourthUniversal.Compact.Row43.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row43.fits.1,by have z:=PrimeFourthUniversal.Compact.Row43.fits.2; omega⟩ (by decide) (by decide) Grow.upper43
  exact E
theorem band140:Band 140 59105061 162130720 word:=by
  have E:=pure_band (r:=140) (k:=43) (b:=162130720) (h:=0) (K:=75) base (by decide) (build 43 162130720) (guard 43 162130720) PrimeFourthUniversal.Compact.Row43.al PrimeFourthUniversal.Compact.Row43.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row43.fits.1,by have z:=PrimeFourthUniversal.Compact.Row43.fits.2; omega⟩ (by decide) (by decide) Grow.upper43
  exact E
theorem band204:Band 204 59105063 162130722 word:=by
  have E:=pure_band (r:=204) (k:=43) (b:=162130720) (h:=2) (K:=75) base (by decide) (build 43 162130720) (guard 43 162130720) PrimeFourthUniversal.Compact.Row43.al PrimeFourthUniversal.Compact.Row43.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row43.fits.1,by have z:=PrimeFourthUniversal.Compact.Row43.fits.2; omega⟩ (by decide) (by decide) Grow.upper43
  exact E
#print axioms band59
end FourthKernel.RunStatistics.RunBandRow43
