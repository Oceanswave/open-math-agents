import CompactRow47
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row47.al PrimeFourthUniversal.Compact.Row47.valid PrimeFourthUniversal.Compact.Row47.fits from CompactRow47
namespace FourthKernel.RunStatistics.RunBandRow47
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 47 207061469) 47 106871453
theorem band63:Band 63 100190016 207061469 word:=by
  have E:=pure_band (r:=63) (k:=47) (b:=207061469) (h:=0) (K:=75) base (by decide) (build 47 207061469) (guard 47 207061469) PrimeFourthUniversal.Compact.Row47.al PrimeFourthUniversal.Compact.Row47.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row47.fits.1,by have z:=PrimeFourthUniversal.Compact.Row47.fits.2; omega⟩ (by decide) (by decide) Grow.upper47
  exact E
theorem band144:Band 144 100190016 207061469 word:=by
  have E:=pure_band (r:=144) (k:=47) (b:=207061469) (h:=0) (K:=75) base (by decide) (build 47 207061469) (guard 47 207061469) PrimeFourthUniversal.Compact.Row47.al PrimeFourthUniversal.Compact.Row47.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row47.fits.1,by have z:=PrimeFourthUniversal.Compact.Row47.fits.2; omega⟩ (by decide) (by decide) Grow.upper47
  exact E
theorem band208:Band 208 100190018 207061471 word:=by
  have E:=pure_band (r:=208) (k:=47) (b:=207061469) (h:=2) (K:=75) base (by decide) (build 47 207061469) (guard 47 207061469) PrimeFourthUniversal.Compact.Row47.al PrimeFourthUniversal.Compact.Row47.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row47.fits.1,by have z:=PrimeFourthUniversal.Compact.Row47.fits.2; omega⟩ (by decide) (by decide) Grow.upper47
  exact E
#print axioms band63
end FourthKernel.RunStatistics.RunBandRow47
