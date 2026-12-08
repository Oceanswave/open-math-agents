import CompactRow51
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row51.al PrimeFourthUniversal.Compact.Row51.valid PrimeFourthUniversal.Compact.Row51.fits from CompactRow51
namespace FourthKernel.RunStatistics.RunBandRow51
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 51 315005126) 51 158345807
theorem band67:Band 67 156659319 315005126 word:=by
  have E:=pure_band (r:=67) (k:=51) (b:=315005126) (h:=0) (K:=75) base (by decide) (build 51 315005126) (guard 51 315005126) PrimeFourthUniversal.Compact.Row51.al PrimeFourthUniversal.Compact.Row51.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row51.fits.1,by have z:=PrimeFourthUniversal.Compact.Row51.fits.2; omega⟩ (by decide) (by decide) Grow.upper51
  exact E
theorem band212:Band 212 156659321 315005128 word:=by
  have E:=pure_band (r:=212) (k:=51) (b:=315005126) (h:=2) (K:=75) base (by decide) (build 51 315005126) (guard 51 315005126) PrimeFourthUniversal.Compact.Row51.al PrimeFourthUniversal.Compact.Row51.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row51.fits.1,by have z:=PrimeFourthUniversal.Compact.Row51.fits.2; omega⟩ (by decide) (by decide) Grow.upper51
  exact E
#print axioms band67
end FourthKernel.RunStatistics.RunBandRow51
