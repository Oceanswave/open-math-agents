import CompactRow42
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row42.al PrimeFourthUniversal.Compact.Row42.valid PrimeFourthUniversal.Compact.Row42.fits from CompactRow42
namespace FourthKernel.RunStatistics.RunBandRow42
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 42 143953760) 42 91383029
theorem band58:Band 58 52570731 143953760 word:=by
  have E:=pure_band (r:=58) (k:=42) (b:=143953760) (h:=0) (K:=75) base (by decide) (build 42 143953760) (guard 42 143953760) PrimeFourthUniversal.Compact.Row42.al PrimeFourthUniversal.Compact.Row42.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row42.fits.1,by have z:=PrimeFourthUniversal.Compact.Row42.fits.2; omega⟩ (by decide) (by decide) Grow.upper42
  exact E
theorem band139:Band 139 52570731 143953760 word:=by
  have E:=pure_band (r:=139) (k:=42) (b:=143953760) (h:=0) (K:=75) base (by decide) (build 42 143953760) (guard 42 143953760) PrimeFourthUniversal.Compact.Row42.al PrimeFourthUniversal.Compact.Row42.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row42.fits.1,by have z:=PrimeFourthUniversal.Compact.Row42.fits.2; omega⟩ (by decide) (by decide) Grow.upper42
  exact E
theorem band203:Band 203 52570733 143953762 word:=by
  have E:=pure_band (r:=203) (k:=42) (b:=143953760) (h:=2) (K:=75) base (by decide) (build 42 143953760) (guard 42 143953760) PrimeFourthUniversal.Compact.Row42.al PrimeFourthUniversal.Compact.Row42.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row42.fits.1,by have z:=PrimeFourthUniversal.Compact.Row42.fits.2; omega⟩ (by decide) (by decide) Grow.upper42
  exact E
#print axioms band58
end FourthKernel.RunStatistics.RunBandRow42
