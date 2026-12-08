import CompactRow28
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row28.al PrimeFourthUniversal.Compact.Row28.valid PrimeFourthUniversal.Compact.Row28.fits from CompactRow28
namespace FourthKernel.RunStatistics.RunBandRow28
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 28 16392152) 28 11089218
theorem band44:Band 44 5302934 16392152 word:=by
  have E:=pure_band (r:=44) (k:=28) (b:=16392152) (h:=0) (K:=75) base (by decide) (build 28 16392152) (guard 28 16392152) PrimeFourthUniversal.Compact.Row28.al PrimeFourthUniversal.Compact.Row28.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row28.fits.1,by have z:=PrimeFourthUniversal.Compact.Row28.fits.2; omega⟩ (by decide) (by decide) Grow.upper28
  exact E
theorem band125:Band 125 5302934 16392152 word:=by
  have E:=pure_band (r:=125) (k:=28) (b:=16392152) (h:=0) (K:=75) base (by decide) (build 28 16392152) (guard 28 16392152) PrimeFourthUniversal.Compact.Row28.al PrimeFourthUniversal.Compact.Row28.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row28.fits.1,by have z:=PrimeFourthUniversal.Compact.Row28.fits.2; omega⟩ (by decide) (by decide) Grow.upper28
  exact E
theorem band189:Band 189 5302936 16392154 word:=by
  have E:=pure_band (r:=189) (k:=28) (b:=16392152) (h:=2) (K:=75) base (by decide) (build 28 16392152) (guard 28 16392152) PrimeFourthUniversal.Compact.Row28.al PrimeFourthUniversal.Compact.Row28.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row28.fits.1,by have z:=PrimeFourthUniversal.Compact.Row28.fits.2; omega⟩ (by decide) (by decide) Grow.upper28
  exact E
#print axioms band44
end FourthKernel.RunStatistics.RunBandRow28
