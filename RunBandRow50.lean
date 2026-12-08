import CompactRow50
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row50.al PrimeFourthUniversal.Compact.Row50.valid PrimeFourthUniversal.Compact.Row50.fits from CompactRow50
namespace FourthKernel.RunStatistics.RunBandRow50
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 50 284296581) 50 144175287
theorem band66:Band 66 140121294 284296581 word:=by
  have E:=pure_band (r:=66) (k:=50) (b:=284296581) (h:=0) (K:=75) base (by decide) (build 50 284296581) (guard 50 284296581) PrimeFourthUniversal.Compact.Row50.al PrimeFourthUniversal.Compact.Row50.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row50.fits.1,by have z:=PrimeFourthUniversal.Compact.Row50.fits.2; omega⟩ (by decide) (by decide) Grow.upper50
  exact E
theorem band211:Band 211 140121296 284296583 word:=by
  have E:=pure_band (r:=211) (k:=50) (b:=284296581) (h:=2) (K:=75) base (by decide) (build 50 284296581) (guard 50 284296581) PrimeFourthUniversal.Compact.Row50.al PrimeFourthUniversal.Compact.Row50.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row50.fits.1,by have z:=PrimeFourthUniversal.Compact.Row50.fits.2; omega⟩ (by decide) (by decide) Grow.upper50
  exact E
#print axioms band66
end FourthKernel.RunStatistics.RunBandRow50
