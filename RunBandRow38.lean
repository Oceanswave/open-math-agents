import CompactRow38
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row38.al PrimeFourthUniversal.Compact.Row38.valid PrimeFourthUniversal.Compact.Row38.fits from CompactRow38
namespace FourthKernel.RunStatistics.RunBandRow38
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 38 87484457) 38 56987780
theorem band54:Band 54 30496677 87484457 word:=by
  have E:=pure_band (r:=54) (k:=38) (b:=87484457) (h:=0) (K:=75) base (by decide) (build 38 87484457) (guard 38 87484457) PrimeFourthUniversal.Compact.Row38.al PrimeFourthUniversal.Compact.Row38.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row38.fits.1,by have z:=PrimeFourthUniversal.Compact.Row38.fits.2; omega⟩ (by decide) (by decide) Grow.upper38
  exact E
theorem band135:Band 135 30496677 87484457 word:=by
  have E:=pure_band (r:=135) (k:=38) (b:=87484457) (h:=0) (K:=75) base (by decide) (build 38 87484457) (guard 38 87484457) PrimeFourthUniversal.Compact.Row38.al PrimeFourthUniversal.Compact.Row38.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row38.fits.1,by have z:=PrimeFourthUniversal.Compact.Row38.fits.2; omega⟩ (by decide) (by decide) Grow.upper38
  exact E
theorem band199:Band 199 30496679 87484459 word:=by
  have E:=pure_band (r:=199) (k:=38) (b:=87484457) (h:=2) (K:=75) base (by decide) (build 38 87484457) (guard 38 87484457) PrimeFourthUniversal.Compact.Row38.al PrimeFourthUniversal.Compact.Row38.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row38.fits.1,by have z:=PrimeFourthUniversal.Compact.Row38.fits.2; omega⟩ (by decide) (by decide) Grow.upper38
  exact E
#print axioms band54
end FourthKernel.RunStatistics.RunBandRow38
