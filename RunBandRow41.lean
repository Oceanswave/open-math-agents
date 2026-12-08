import CompactRow41
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row41.al PrimeFourthUniversal.Compact.Row41.valid PrimeFourthUniversal.Compact.Row41.fits from CompactRow41
namespace FourthKernel.RunStatistics.RunBandRow41
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 41 127415735) 41 81120581
theorem band57:Band 57 46295154 127415735 word:=by
  have E:=pure_band (r:=57) (k:=41) (b:=127415735) (h:=0) (K:=75) base (by decide) (build 41 127415735) (guard 41 127415735) PrimeFourthUniversal.Compact.Row41.al PrimeFourthUniversal.Compact.Row41.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row41.fits.1,by have z:=PrimeFourthUniversal.Compact.Row41.fits.2; omega⟩ (by decide) (by decide) Grow.upper41
  exact E
theorem band138:Band 138 46295154 127415735 word:=by
  have E:=pure_band (r:=138) (k:=41) (b:=127415735) (h:=0) (K:=75) base (by decide) (build 41 127415735) (guard 41 127415735) PrimeFourthUniversal.Compact.Row41.al PrimeFourthUniversal.Compact.Row41.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row41.fits.1,by have z:=PrimeFourthUniversal.Compact.Row41.fits.2; omega⟩ (by decide) (by decide) Grow.upper41
  exact E
theorem band202:Band 202 46295156 127415737 word:=by
  have E:=pure_band (r:=202) (k:=41) (b:=127415735) (h:=2) (K:=75) base (by decide) (build 41 127415735) (guard 41 127415735) PrimeFourthUniversal.Compact.Row41.al PrimeFourthUniversal.Compact.Row41.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row41.fits.1,by have z:=PrimeFourthUniversal.Compact.Row41.fits.2; omega⟩ (by decide) (by decide) Grow.upper41
  exact E
#print axioms band57
end FourthKernel.RunStatistics.RunBandRow41
