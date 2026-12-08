import CompactRow48
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row48.al PrimeFourthUniversal.Compact.Row48.valid PrimeFourthUniversal.Compact.Row48.fits from CompactRow48
namespace FourthKernel.RunStatistics.RunBandRow48
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 48 231592050) 48 119121636
theorem band64:Band 64 112470414 231592050 word:=by
  have E:=pure_band (r:=64) (k:=48) (b:=231592050) (h:=0) (K:=75) base (by decide) (build 48 231592050) (guard 48 231592050) PrimeFourthUniversal.Compact.Row48.al PrimeFourthUniversal.Compact.Row48.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row48.fits.1,by have z:=PrimeFourthUniversal.Compact.Row48.fits.2; omega⟩ (by decide) (by decide) Grow.upper48
  exact E
theorem band209:Band 209 112470416 231592052 word:=by
  have E:=pure_band (r:=209) (k:=48) (b:=231592050) (h:=2) (K:=75) base (by decide) (build 48 231592050) (guard 48 231592050) PrimeFourthUniversal.Compact.Row48.al PrimeFourthUniversal.Compact.Row48.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row48.fits.1,by have z:=PrimeFourthUniversal.Compact.Row48.fits.2; omega⟩ (by decide) (by decide) Grow.upper48
  exact E
#print axioms band64
end FourthKernel.RunStatistics.RunBandRow48
