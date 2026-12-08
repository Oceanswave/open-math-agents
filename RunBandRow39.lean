import CompactRow39
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row39.al PrimeFourthUniversal.Compact.Row39.valid PrimeFourthUniversal.Compact.Row39.fits from CompactRow39
namespace FourthKernel.RunStatistics.RunBandRow39
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 39 99764855) 39 64796165
theorem band55:Band 55 34968690 99764855 word:=by
  have E:=pure_band (r:=55) (k:=39) (b:=99764855) (h:=0) (K:=75) base (by decide) (build 39 99764855) (guard 39 99764855) PrimeFourthUniversal.Compact.Row39.al PrimeFourthUniversal.Compact.Row39.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row39.fits.1,by have z:=PrimeFourthUniversal.Compact.Row39.fits.2; omega⟩ (by decide) (by decide) Grow.upper39
  exact E
theorem band136:Band 136 34968690 99764855 word:=by
  have E:=pure_band (r:=136) (k:=39) (b:=99764855) (h:=0) (K:=75) base (by decide) (build 39 99764855) (guard 39 99764855) PrimeFourthUniversal.Compact.Row39.al PrimeFourthUniversal.Compact.Row39.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row39.fits.1,by have z:=PrimeFourthUniversal.Compact.Row39.fits.2; omega⟩ (by decide) (by decide) Grow.upper39
  exact E
theorem band200:Band 200 34968692 99764857 word:=by
  have E:=pure_band (r:=200) (k:=39) (b:=99764855) (h:=2) (K:=75) base (by decide) (build 39 99764855) (guard 39 99764855) PrimeFourthUniversal.Compact.Row39.al PrimeFourthUniversal.Compact.Row39.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row39.fits.1,by have z:=PrimeFourthUniversal.Compact.Row39.fits.2; omega⟩ (by decide) (by decide) Grow.upper39
  exact E
#print axioms band55
end FourthKernel.RunStatistics.RunBandRow39
