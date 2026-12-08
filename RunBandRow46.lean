import CompactRow46
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row46.al PrimeFourthUniversal.Compact.Row46.valid PrimeFourthUniversal.Compact.Row46.fits from CompactRow46
namespace FourthKernel.RunStatistics.RunBandRow46
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 46 184588217) 46 95856778
theorem band62:Band 62 88731439 184588217 word:=by
  have E:=pure_band (r:=62) (k:=46) (b:=184588217) (h:=0) (K:=75) base (by decide) (build 46 184588217) (guard 46 184588217) PrimeFourthUniversal.Compact.Row46.al PrimeFourthUniversal.Compact.Row46.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row46.fits.1,by have z:=PrimeFourthUniversal.Compact.Row46.fits.2; omega⟩ (by decide) (by decide) Grow.upper46
  exact E
theorem band143:Band 143 88731439 184588217 word:=by
  have E:=pure_band (r:=143) (k:=46) (b:=184588217) (h:=0) (K:=75) base (by decide) (build 46 184588217) (guard 46 184588217) PrimeFourthUniversal.Compact.Row46.al PrimeFourthUniversal.Compact.Row46.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row46.fits.1,by have z:=PrimeFourthUniversal.Compact.Row46.fits.2; omega⟩ (by decide) (by decide) Grow.upper46
  exact E
theorem band207:Band 207 88731441 184588219 word:=by
  have E:=pure_band (r:=207) (k:=46) (b:=184588217) (h:=2) (K:=75) base (by decide) (build 46 184588217) (guard 46 184588217) PrimeFourthUniversal.Compact.Row46.al PrimeFourthUniversal.Compact.Row46.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row46.fits.1,by have z:=PrimeFourthUniversal.Compact.Row46.fits.2; omega⟩ (by decide) (by decide) Grow.upper46
  exact E
#print axioms band62
end FourthKernel.RunStatistics.RunBandRow46
