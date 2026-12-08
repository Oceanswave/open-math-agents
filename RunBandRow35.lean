import CompactRow35
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row35.al PrimeFourthUniversal.Compact.Row35.valid PrimeFourthUniversal.Compact.Row35.fits from CompactRow35
namespace FourthKernel.RunStatistics.RunBandRow35
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 35 54658333) 35 35412352
theorem band51:Band 51 19245981 54658333 word:=by
  have E:=pure_band (r:=51) (k:=35) (b:=54658333) (h:=0) (K:=75) base (by decide) (build 35 54658333) (guard 35 54658333) PrimeFourthUniversal.Compact.Row35.al PrimeFourthUniversal.Compact.Row35.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row35.fits.1,by have z:=PrimeFourthUniversal.Compact.Row35.fits.2; omega⟩ (by decide) (by decide) Grow.upper35
  exact E
theorem band132:Band 132 19245981 54658333 word:=by
  have E:=pure_band (r:=132) (k:=35) (b:=54658333) (h:=0) (K:=75) base (by decide) (build 35 54658333) (guard 35 54658333) PrimeFourthUniversal.Compact.Row35.al PrimeFourthUniversal.Compact.Row35.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row35.fits.1,by have z:=PrimeFourthUniversal.Compact.Row35.fits.2; omega⟩ (by decide) (by decide) Grow.upper35
  exact E
theorem band196:Band 196 19245983 54658335 word:=by
  have E:=pure_band (r:=196) (k:=35) (b:=54658333) (h:=2) (K:=75) base (by decide) (build 35 54658333) (guard 35 54658333) PrimeFourthUniversal.Compact.Row35.al PrimeFourthUniversal.Compact.Row35.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row35.fits.1,by have z:=PrimeFourthUniversal.Compact.Row35.fits.2; omega⟩ (by decide) (by decide) Grow.upper35
  exact E
#print axioms band51
end FourthKernel.RunStatistics.RunBandRow35
