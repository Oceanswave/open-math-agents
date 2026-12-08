import CompactRow37
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row37.al PrimeFourthUniversal.Compact.Row37.valid PrimeFourthUniversal.Compact.Row37.fits from CompactRow37
namespace FourthKernel.RunStatistics.RunBandRow37
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 37 76025880) 37 49806810
theorem band53:Band 53 26219070 76025880 word:=by
  have E:=pure_band (r:=53) (k:=37) (b:=76025880) (h:=0) (K:=75) base (by decide) (build 37 76025880) (guard 37 76025880) PrimeFourthUniversal.Compact.Row37.al PrimeFourthUniversal.Compact.Row37.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row37.fits.1,by have z:=PrimeFourthUniversal.Compact.Row37.fits.2; omega⟩ (by decide) (by decide) Grow.upper37
  exact E
theorem band134:Band 134 26219070 76025880 word:=by
  have E:=pure_band (r:=134) (k:=37) (b:=76025880) (h:=0) (K:=75) base (by decide) (build 37 76025880) (guard 37 76025880) PrimeFourthUniversal.Compact.Row37.al PrimeFourthUniversal.Compact.Row37.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row37.fits.1,by have z:=PrimeFourthUniversal.Compact.Row37.fits.2; omega⟩ (by decide) (by decide) Grow.upper37
  exact E
theorem band198:Band 198 26219072 76025882 word:=by
  have E:=pure_band (r:=198) (k:=37) (b:=76025880) (h:=2) (K:=75) base (by decide) (build 37 76025880) (guard 37 76025880) PrimeFourthUniversal.Compact.Row37.al PrimeFourthUniversal.Compact.Row37.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row37.fits.1,by have z:=PrimeFourthUniversal.Compact.Row37.fits.2; omega⟩ (by decide) (by decide) Grow.upper37
  exact E
#print axioms band53
end FourthKernel.RunStatistics.RunBandRow37
